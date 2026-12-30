/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.MDP.GenerativeModel
public import CSLibExt.Algorithms.Lean.MDP.PerformanceDifference
public import MathlibExt.Analysis.SpecialFunctions.LogSumExp
import CSLibExt.MachineLearning.KLRegularizedRewardError
import MathlibExt.GameTheory.MixedPayoffProductMeasure
import MathlibExt.InformationTheory.FiniteEntropy
import MathlibExt.Probability.Statistics.GoodnessOfFit.Pearson

/-!
# Fast planning with a generative model under entropy regularization

In a finite discounted decision process with entropy regularization at temperature $\lambda > 0$,
the optimal value $V^*$ solves $V^*(s) = \lambda \log \sum_a e^{Q^*(s, a)/\lambda}$ with
$Q^*(s, a) = r(s, a) + \gamma \sum_y P(y \mid s, a) V^*(y)$, the optimal policy is the soft-max
policy of $Q^*$, and a policy $\pi$ is valued with the bonus $-\lambda \log \pi(a \mid s)$ added to
the rewards.

* `soft_planning_loss`: the loss of any policy is
  $\frac{\lambda}{1-\gamma}$ times an average of $\mathrm{KL}(\pi(\cdot \mid s) \,\|\, \pi^*(\cdot
  \mid s))$ over its discounted occupancy, and the soft-max policy of action values within
  $\varepsilon$ of $Q^*$ loses at most $\min(2\varepsilon, \varepsilon^2/(2\lambda))/(1 - \gamma)$.
* `soft_planning_generative`: with $n$ samples of the next state for every state and action, the
  soft-max policy of the empirical process loses more than
  $\gamma^2 B^2 \log(2|S||A|/\delta) / (4\lambda(1 - \gamma)^3 n)$ at some state with outer
  probability at most $\delta$, where $B$ bounds the range of $V^*$: a bound of order $1/n$
  instead of $1/\sqrt n$.

## Implementation notes

The processes are `MDP`s with `StochasticPolicy` policies; the optimal value is the fixed point of
the soft Bellman operator, a $\gamma$-contraction, and the value of a policy is the value of the
Markov reward process it induces with the entropy bonus. The first theorem combines the gap
identity of the soft maximum with the value of the Markov reward process of the gaps; its second
item applies the bound on the cost of a misestimated reward under KL regularization (module
`KLRegularizedRewardError`) with a uniform reference. The second theorem uses the sampling model
of `GenerativeModel` (`empiricalMDP`), in which only the samples of one pair need to be
independent, Hoeffding's inequality for each pair and a union bound; the error of the empirical
action values is at most $\gamma/(1 - \gamma)$ times the largest error of
$\sum_y \hat P(y \mid s, a) V^*(y)$, because the soft maximum is 1-Lipschitz.

## References

* [D. Tiapkin, D. Belomestny, D. Calandriello, É. Moulines, R. Munos, A. Naumov, P. Perrault,
  Y. Tang, M. Valko and P. Ménard, *Fast Rates for Maximum Entropy Exploration*, ICML 2023 (read:
  Appendix E.4, Lemma E.8, in the arXiv version of 6 June 2023)][tiapkin2023fast]
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.Simplex.SoftPlanning

open Finset StochasticPolicy Convexity MeasureTheory ProbabilityTheory
open Cslib.MachineLearning.KLRegularizedReward (optimalPolicy optimalPolicy_toReal
  partitionFunction optimalPolicy_eq_zero_iff promptObjective_optimalPolicy_sub_le)

variable {S A : Type*} [Fintype A] [Nonempty A]

/-! ### Log-sum-exp is 1-Lipschitz -/

-- Shifting all scores up by at most `c` raises log-sum-exp by at most `c`.
private lemma logSumExp_le_add (z w : A → ℝ) (c : ℝ) (h : ∀ a, z a ≤ w a + c) :
    Real.logSumExp z ≤ Real.logSumExp w + c := by
  unfold Real.logSumExp
  have h1 : ∑ a, Real.exp (z a) ≤ (∑ a, Real.exp (w a)) * Real.exp c := by
    rw [sum_mul]
    exact sum_le_sum fun a _ => by rw [← Real.exp_add]; exact Real.exp_le_exp.2 (h a)
  calc Real.log (∑ a, Real.exp (z a)) ≤ Real.log ((∑ a, Real.exp (w a)) * Real.exp c) :=
        Real.log_le_log (Real.sum_exp_pos z) h1
    _ = Real.log (∑ a, Real.exp (w a)) + c := by
        rw [Real.log_mul (Real.sum_exp_pos w).ne' (Real.exp_pos c).ne', Real.log_exp]

-- `|logSumExp z - logSumExp w| ≤ d` when `|z a - w a| ≤ d` for every `a`.
private lemma abs_logSumExp_sub_le (z w : A → ℝ) (d : ℝ) (h : ∀ a, |z a - w a| ≤ d) :
    |Real.logSumExp z - Real.logSumExp w| ≤ d := by
  rw [abs_le]
  constructor
  · have := logSumExp_le_add w z d fun a => by linarith [(abs_le.1 (h a)).1]
    linarith
  · have := logSumExp_le_add z w d fun a => by linarith [(abs_le.1 (h a)).2]
    linarith

/-! ### The entropy-regularized process -/

variable [Fintype S] {M : MDP S A ℝ} {γ τ : ℝ}

-- The soft Bellman operator `(T V)(s) = τ log ∑ a, exp (Q_V(s, a) / τ)`, with
-- `Q_V(s, a) = r(s, a) + γ ∑ y, P(y | s, a) V(y)`.
@[nolint docBlame]
noncomputable def softBellman (M : MDP S A ℝ) (γ τ : ℝ) (V : S → ℝ) (s : S) : ℝ :=
  τ * Real.logSumExp (fun a => qValue M γ V s a / τ)

-- The soft Bellman operator is a `γ`-contraction in the sup metric.
@[nolint docBlame]
theorem softBellman_contracting (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hτ : 0 < τ) : ContractingWith γ.toNNReal (softBellman M γ τ) := by
  refine ⟨Real.toNNReal_lt_one.2 hγ1, LipschitzWith.of_dist_le_mul fun V W => ?_⟩
  rw [Real.coe_toNNReal γ hγ0, dist_pi_le_iff (by positivity)]
  intro s
  rw [Real.dist_eq]
  have hd : ∀ s', |V s' - W s'| ≤ dist V W := fun s' => by
    rw [← Real.dist_eq]; exact dist_le_pi_dist V W s'
  have hq := fun a => abs_qValue_sub_le hM hγ0 hd s a
  have h := abs_logSumExp_sub_le (fun a => qValue M γ V s a / τ)
    (fun a => qValue M γ W s a / τ) (γ * dist V W / τ) fun a => by
      rw [← sub_div, abs_div, abs_of_pos hτ]
      exact div_le_div_of_nonneg_right (hq a) hτ.le
  unfold softBellman
  rw [← mul_sub, abs_mul, abs_of_pos hτ]
  calc τ * |Real.logSumExp (fun a => qValue M γ V s a / τ) -
        Real.logSumExp (fun a => qValue M γ W s a / τ)| ≤ τ * (γ * dist V W / τ) :=
        mul_le_mul_of_nonneg_left h hτ.le
    _ = γ * dist V W := by field_simp

-- The entropy-regularized optimal value, the fixed point of the soft Bellman operator.
@[nolint docBlame]
noncomputable def softValue (M : MDP S A ℝ) (γ τ : ℝ) (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (hτ : 0 < τ) : S → ℝ :=
  ContractingWith.fixedPoint _ (softBellman_contracting hM hγ0 hγ1 hτ)

-- The entropy-regularized optimal action values `Q*(s, a) = r(s, a) + γ ∑ y, P(y | s, a) V*(y)`.
@[nolint docBlame]
noncomputable def softQ (M : MDP S A ℝ) (γ τ : ℝ) (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (hτ : 0 < τ) (s : S) (a : A) : ℝ :=
  qValue M γ (softValue M γ τ hM hγ0 hγ1 hτ) s a

-- The soft-max policy `π(a | s) = exp (Q(s, a) / τ) / ∑ b, exp (Q(s, b) / τ)` of action values.
@[nolint docBlame]
noncomputable def softmaxPolicy (Q : S → A → ℝ) (τ : ℝ) : StochasticPolicy S A :=
  fun s => Real.softmaxDist (fun a => Q s a / τ)

-- The soft Bellman equation for the optimal value.
private lemma softValue_eq (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hτ : 0 < τ) (s : S) :
    softValue M γ τ hM hγ0 hγ1 hτ s =
      τ * Real.logSumExp (fun a => softQ M γ τ hM hγ0 hγ1 hτ s a / τ) := by
  have h := congrFun (ContractingWith.fixedPoint_isFixedPt
    (softBellman_contracting hM hγ0 hγ1 hτ)) s
  unfold softQ softValue
  unfold softBellman at h
  exact h.symm

variable [DecidableEq S]

-- The entropy-regularized value of a policy:
-- `V^π(s) = ∑ a, π(a | s) (r(s, a) - τ log π(a | s) + γ ∑ y, P(y | s, a) V^π(y))`.
@[nolint docBlame]
noncomputable def softPolicyValue (M : MDP S A ℝ) (γ τ : ℝ) (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (π : StochasticPolicy S A) : S → ℝ :=
  mrpValue (policyKernel M π) (policyKernel_mem hM π) hγ0 hγ1
    (fun s => ∑ a, π.prob s a * (M.reward s a - τ * Real.log (π.prob s a)))

-- The probabilities of the soft-max policy.
omit [Fintype S] [DecidableEq S] in
private lemma softmaxPolicy_prob (Q : S → A → ℝ) (τ : ℝ) (s : S) (a : A) :
    (softmaxPolicy Q τ).prob s a = Real.softmax (fun b => Q s b / τ) a :=
  Real.softmaxDist_weights _ a

/-! ### The divergence of two soft-max laws -/

omit [Fintype S] [DecidableEq S] in
-- The divergence of two soft-max laws is nonnegative, and at most `min (2ε, ε² / (2τ)) / τ` when
-- the scores differ by at most `ε`: the bound on the cost of a misestimated reward, with a
-- uniform reference law and a single prompt.
private lemma softmax_kl_le (hτ : 0 < τ) (z w : A → ℝ) {ε : ℝ} (h : ∀ a, |z a - w a| ≤ ε) :
    0 ≤ ∑ a, Real.softmax (fun b => z b / τ) a *
        Real.log (Real.softmax (fun b => z b / τ) a / Real.softmax (fun b => w b / τ) a) ∧
    τ * ∑ a, Real.softmax (fun b => z b / τ) a *
        Real.log (Real.softmax (fun b => z b / τ) a / Real.softmax (fun b => w b / τ) a) ≤
      min (2 * ε) (ε ^ 2 / (2 * τ)) := by
  let _ : MeasurableSpace A := ⊤
  have : MeasurableSingletonClass A := ⟨fun _ => trivial⟩
  set πref : Unit → PMF A := fun _ => (Real.softmaxDist (fun _ : A => (0 : ℝ))).toPMF with hπref
  set c : ℝ := Real.exp 0 / ∑ _j : A, Real.exp 0 with hc
  have hc0 : 0 < c := div_pos (Real.exp_pos 0) (Real.sum_exp_pos fun _ : A => (0 : ℝ))
  have href : ∀ a, (πref () a).toReal = c := fun a => by
    rw [hπref, StdSimplex.toReal_toPMF_apply, Real.softmaxDist_weights]
    rfl
  have hopt : ∀ (f : A → ℝ) (a : A),
      (optimalPolicy (fun p : Unit × A => f p.2) πref τ () a).toReal =
        Real.softmax (fun b => f b / τ) a := by
    intro f a
    rw [optimalPolicy_toReal, partitionFunction]
    simp only [href]
    rw [← mul_sum, mul_div_mul_left _ _ hc0.ne']
    rfl
  have hab : ∀ y, πref () y ≠ 0 →
      (fun p : Unit × A => z p.2) ((), y) - (fun p : Unit × A => w p.2) ((), y) ∈
        Set.Icc (-ε) ε := fun y _ =>
    ⟨by linarith [(abs_le.1 (h y)).1], by linarith [(abs_le.1 (h y)).2]⟩
  have hmain := (promptObjective_optimalPolicy_sub_le
    (fun p : Unit × A => w p.2) (fun p : Unit × A => z p.2) πref hτ () hab).2.2
  have hpq : ∀ a, optimalPolicy (fun p : Unit × A => w p.2) πref τ () a = 0 →
      optimalPolicy (fun p : Unit × A => z p.2) πref τ () a = 0 := by
    intro a ha
    rw [optimalPolicy_eq_zero_iff] at ha ⊢
    exact ha
  rw [InformationTheory.toReal_klDiv_toMeasure hpq] at hmain
  simp only [hopt] at hmain
  refine ⟨?_, ?_⟩
  · have h0 := ENNReal.toReal_nonneg (a := InformationTheory.klDiv
      (optimalPolicy (fun p : Unit × A => z p.2) πref τ ()).toMeasure
      (optimalPolicy (fun p : Unit × A => w p.2) πref τ ()).toMeasure)
    rw [InformationTheory.toReal_klDiv_toMeasure hpq] at h0
    simpa only [hopt] using h0
  · have e1 : ε - -ε = 2 * ε := by ring
    have e2 : (2 * ε) ^ 2 / (8 * τ) = ε ^ 2 / (2 * τ) := by field_simp; ring
    rw [e1, e2] at hmain
    exact hmain

/-! ### The loss of a policy -/

variable (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)

omit [DecidableEq S] in
include hM hγ0 hγ1 in
-- The gap identity: `V*(s) = τ KL(π_s ‖ π*_s) + ∑ a, π(a | s) (r(s, a) - τ log π(a | s)) +
-- γ ∑ s', P^π(s, s') V*(s')`.
private lemma soft_gap (hτ : 0 < τ) (π : StochasticPolicy S A) (s : S) :
    softValue M γ τ hM hγ0 hγ1 hτ s =
      τ * ∑ a, π.prob s a *
          Real.log (π.prob s a / (softmaxPolicy (softQ M γ τ hM hγ0 hγ1 hτ) τ).prob s a) +
        ∑ a, π.prob s a * (M.reward s a - τ * Real.log (π.prob s a)) +
        γ * ∑ s', policyKernel M π s s' * softValue M γ τ hM hγ0 hγ1 hτ s' := by
  set V := softValue M γ τ hM hγ0 hγ1 hτ with hV
  set Q := softQ M γ τ hM hγ0 hγ1 hτ with hQ
  set L := Real.logSumExp (fun a => Q s a / τ) with hL
  have hVs : V s = τ * L := softValue_eq hM hγ0 hγ1 hτ s
  have hsum := sum_prob_mul_qValue (M := M) (γ := γ) π V s
  have hterm : ∀ a, π.prob s a * Real.log (π.prob s a / (softmaxPolicy Q τ).prob s a) =
      π.prob s a * Real.log (π.prob s a) - π.prob s a * (Q s a / τ) + π.prob s a * L := by
    intro a
    rw [softmaxPolicy_prob]
    by_cases h0 : π.prob s a = 0
    · rw [h0]; ring
    · have hpos : 0 < π.prob s a := lt_of_le_of_ne (π.prob_nonneg s a) (Ne.symm h0)
      rw [Real.log_div hpos.ne' (Real.softmax_pos _ a).ne', Real.log_softmax]
      ring
  simp only [hterm, sum_add_distrib, sum_sub_distrib, ← sum_mul, π.sum_prob, one_mul]
  have hr : ∑ a, π.prob s a * (M.reward s a - τ * Real.log (π.prob s a)) =
      policyReward M π s - τ * ∑ a, π.prob s a * Real.log (π.prob s a) := by
    simp only [policyReward, mul_sub, sum_sub_distrib, mul_sum]
    congr 1
    exact sum_congr rfl fun a _ => by ring
  have hq : ∑ a, π.prob s a * (Q s a / τ) = (∑ a, π.prob s a * qValue M γ V s a) / τ := by
    rw [sum_div]
    exact sum_congr rfl fun a _ => by rw [hQ, softQ, mul_div_assoc]
  rw [hr, hq, hsum, hVs]
  field_simp
  ring

/-- **The loss of a policy in an entropy-regularized process.** Let $S$ and $A$ be finite sets of
states and actions, with $A$ nonempty, $r(s, a)$ the rewards, $P(y \mid s, a)$ the transition
probabilities, $0 \le \gamma < 1$ the discount and $\lambda > 0$ the temperature. The
entropy-regularized optimal value $V^*$ is the solution of $V^*(s) = \lambda \log \sum_a e^{Q^*(s,
a)/\lambda}$, where $Q^*(s, a) = r(s, a) + \gamma \sum_y P(y \mid s, a) V^*(y)$. The
entropy-regularized value of a stationary stochastic policy $\pi$ is the solution of $V^\pi(s) =
\sum_a \pi(a \mid s)\bigl(r(s, a) - \lambda \log \pi(a \mid s) + \gamma \sum_y P(y \mid s, a)
V^\pi(y)\bigr)$. The soft-max policy of action values $Q$ is $\pi_Q(a \mid s) = e^{Q(s, a)/\lambda}
/ \sum_b e^{Q(s, b)/\lambda}$, and $\pi^* = \pi_{Q^*}$. For a policy $\pi$ and a state $s_0$, let
$d(s)$ be the discounted state occupancy of $\pi$ from $s_0$: $(1 - \gamma) \sum_t \gamma^t$ times
the probability that $\pi$ is in $s$ at time $t$. For distributions $\mu$ and $\nu$ on $A$, let
$\mathrm{KL}(\mu \,\|\, \nu) = \sum_a \mu(a) \log(\mu(a)/\nu(a))$, with $0 \log(0/x) = 0$.

1. For every policy $\pi$,
   $V^*(s_0) - V^\pi(s_0) = \frac{\lambda}{1-\gamma} \sum_s d(s)\,
   \mathrm{KL}(\pi(\cdot \mid s) \,\|\, \pi^*(\cdot \mid s))$.
2. If $|Q(s, a) - Q^*(s, a)| \le \varepsilon$ for all $s$ and $a$, then
   $0 \le V^*(s_0) - V^{\pi_Q}(s_0) \le \min(2\varepsilon, \varepsilon^2/(2\lambda))/(1 - \gamma)$.

The loss of the soft-max policy is thus quadratic in the error of the action values when
$\varepsilon \le 4\lambda$.

Source: [D. Tiapkin, D. Belomestny, D. Calandriello, É. Moulines, R. Munos, A. Naumov, P. Perrault,
Y. Tang, M. Valko and P. Ménard, *Fast Rates for Maximum Entropy Exploration*, ICML 2023 (read:
Appendix E.4, Lemma E.8, in the arXiv version of 6 June 2023)][tiapkin2023fast], who prove, in
episodic processes with a strongly convex regularizer, that a policy that is greedy for the
regularized objective with estimated action values loses at most $1/(2\lambda)$ times the expected
sum over the episode of the squares of the largest errors of these values, up to a constant of the
norm, and deduce fast rates. Derived here: the discounted statement, the exact loss of any policy
(item 1, the performance difference lemma with entropy) and the bound $2\varepsilon$. -/
theorem soft_planning_loss (hτ : 0 < τ) (s₀ : S) :
    (∀ π : StochasticPolicy S A,
      softValue M γ τ hM hγ0 hγ1 hτ s₀ - softPolicyValue M γ τ hM hγ0 hγ1 π s₀ =
        τ / (1 - γ) * ∑ s, occupancy hM hγ0 hγ1 π s₀ s * ∑ a, π.prob s a *
          Real.log (π.prob s a / (softmaxPolicy (softQ M γ τ hM hγ0 hγ1 hτ) τ).prob s a)) ∧
    ∀ (Q : S → A → ℝ) (ε : ℝ), (∀ s a, |Q s a - softQ M γ τ hM hγ0 hγ1 hτ s a| ≤ ε) →
      0 ≤ softValue M γ τ hM hγ0 hγ1 hτ s₀ -
          softPolicyValue M γ τ hM hγ0 hγ1 (softmaxPolicy Q τ) s₀ ∧
      softValue M γ τ hM hγ0 hγ1 hτ s₀ -
          softPolicyValue M γ τ hM hγ0 hγ1 (softmaxPolicy Q τ) s₀ ≤
        min (2 * ε) (ε ^ 2 / (2 * τ)) / (1 - γ) := by
  have hc : 0 < 1 - γ := by linarith
  have hloss : ∀ π : StochasticPolicy S A,
      softValue M γ τ hM hγ0 hγ1 hτ s₀ - softPolicyValue M γ τ hM hγ0 hγ1 π s₀ =
        τ / (1 - γ) * ∑ s, occupancy hM hγ0 hγ1 π s₀ s * ∑ a, π.prob s a *
          Real.log (π.prob s a / (softmaxPolicy (softQ M γ τ hM hγ0 hγ1 hτ) τ).prob s a) := by
    intro π
    set g : S → ℝ := fun s => τ * ∑ a, π.prob s a *
      Real.log (π.prob s a / (softmaxPolicy (softQ M γ τ hM hγ0 hγ1 hτ) τ).prob s a) with hg
    have hD : (fun s => softValue M γ τ hM hγ0 hγ1 hτ s - softPolicyValue M γ τ hM hγ0 hγ1 π s) =
        mrpValue (policyKernel M π) (policyKernel_mem hM π) hγ0 hγ1 g := by
      refine eq_mrpValue _ hγ0 hγ1 fun s => ?_
      have h1 := soft_gap hM hγ0 hγ1 hτ π s
      have h2 := mrpValue_eq (policyKernel_mem hM π) hγ0 hγ1
        (fun s => ∑ a, π.prob s a * (M.reward s a - τ * Real.log (π.prob s a))) s
      change softPolicyValue M γ τ hM hγ0 hγ1 π s = _ + γ * ∑ s', policyKernel M π s s' *
        softPolicyValue M γ τ hM hγ0 hγ1 π s' at h2
      simp only [mul_sub, sum_sub_distrib]
      rw [h1, h2, hg]
      ring
    have h3 := congrFun hD s₀
    have h4 := sum_visitation_mul (policyKernel_mem hM π) hγ0 hγ1 g s₀
    rw [h3]
    unfold occupancy
    rw [div_eq_mul_inv, mul_comm τ, mul_assoc, mul_sum]
    have e : ∑ s, visitation (policyKernel_mem hM π) hγ0 hγ1 s₀ s * (τ * ∑ a, π.prob s a *
        Real.log (π.prob s a / (softmaxPolicy (softQ M γ τ hM hγ0 hγ1 hτ) τ).prob s a)) =
        (1 - γ) * mrpValue (policyKernel M π) (policyKernel_mem hM π) hγ0 hγ1 g s₀ := h4
    simp only [mul_left_comm τ] at e ⊢
    rw [e]
    field_simp
  refine ⟨hloss, fun Q ε hε => ?_⟩
  rw [hloss]
  set d := occupancy hM hγ0 hγ1 (softmaxPolicy Q τ) s₀ with hd
  have hd0 : ∀ s, 0 ≤ d s := fun s => occupancy_nonneg hM hγ0 hγ1 _ s₀ s
  have hd1 : ∑ s, d s = 1 := sum_occupancy hM hγ0 hγ1 _ s₀
  have hK := fun s => softmax_kl_le hτ (Q s) (softQ M γ τ hM hγ0 hγ1 hτ s) (hε s)
  simp only [softmaxPolicy_prob]
  set K : S → ℝ := fun s => ∑ a, Real.softmax (fun b => Q s b / τ) a *
    Real.log (Real.softmax (fun b => Q s b / τ) a /
      Real.softmax (fun b => softQ M γ τ hM hγ0 hγ1 hτ s b / τ) a) with hKdef
  change 0 ≤ τ / (1 - γ) * ∑ s, d s * K s ∧ τ / (1 - γ) * ∑ s, d s * K s ≤ _
  set m := min (2 * ε) (ε ^ 2 / (2 * τ)) with hm
  have hsum : ∑ s, d s * (τ * K s) ≤ m := by
    calc ∑ s, d s * (τ * K s) ≤ ∑ s, d s * m :=
          sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hK s).2 (hd0 s)
      _ = m := by rw [← sum_mul, hd1, one_mul]
  have hnn : 0 ≤ ∑ s, d s * K s := sum_nonneg fun s _ => mul_nonneg (hd0 s) (hK s).1
  have e : τ / (1 - γ) * ∑ s, d s * K s = (∑ s, d s * (τ * K s)) / (1 - γ) := by
    rw [mul_sum, sum_div]
    exact sum_congr rfl fun s _ => by field_simp
  rw [e]
  exact ⟨div_nonneg (sum_nonneg fun s _ => mul_nonneg (hd0 s)
    (mul_nonneg hτ.le (hK s).1)) hc.le, div_le_div_of_nonneg_right hsum hc.le⟩

/-! ### A perturbed model -/

omit [DecidableEq S] in
include hM hγ0 hγ1 in
-- For a second model with the same rewards, the soft optimal action values differ by at most
-- `γ e / (1 - γ)`, where `e` bounds the error of the transitions applied to `V*`.
private lemma abs_softQ_sub_le (hτ : 0 < τ) {M' : MDP S A ℝ} (hM' : M'.Stochastic)
    (hr : M'.reward = M.reward) {e : ℝ}
    (he : ∀ s a, |∑ y, (M'.prob s a y - M.prob s a y) * softValue M γ τ hM hγ0 hγ1 hτ y| ≤ e)
    (s : S) (a : A) :
    |softQ M' γ τ hM' hγ0 hγ1 hτ s a - softQ M γ τ hM hγ0 hγ1 hτ s a| ≤ γ * e / (1 - γ) := by
  set V := softValue M γ τ hM hγ0 hγ1 hτ with hV
  set V' := softValue M' γ τ hM' hγ0 hγ1 hτ with hV'
  set Q := softQ M γ τ hM hγ0 hγ1 hτ with hQ
  set Q' := softQ M' γ τ hM' hγ0 hγ1 hτ with hQ'
  have : Nonempty (S × A) := ⟨(s, a)⟩
  obtain ⟨p, hp⟩ := Finite.exists_max (fun p : S × A => |Q' p.1 p.2 - Q p.1 p.2|)
  set D := |Q' p.1 p.2 - Q p.1 p.2| with hD
  have hVb : ∀ y, |V' y - V y| ≤ D := fun y => by
    rw [hV', hV, softValue_eq hM' hγ0 hγ1 hτ y, softValue_eq hM hγ0 hγ1 hτ y, ← mul_sub,
      abs_mul, abs_of_pos hτ]
    have h := abs_logSumExp_sub_le (fun b => Q' y b / τ) (fun b => Q y b / τ) (D / τ) fun b => by
      rw [← sub_div, abs_div, abs_of_pos hτ]
      exact div_le_div_of_nonneg_right (hp (y, b)) hτ.le
    calc τ * |Real.logSumExp (fun b => Q' y b / τ) - Real.logSumExp (fun b => Q y b / τ)|
        ≤ τ * (D / τ) := mul_le_mul_of_nonneg_left h hτ.le
      _ = D := by field_simp
  have hQb : ∀ s a, |Q' s a - Q s a| ≤ γ * D + γ * e := fun s a => by
    have h1 := abs_qValue_sub_le hM' hγ0 hVb s a
    have h2 : qValue M' γ V s a - qValue M γ V s a =
        γ * ∑ y, (M'.prob s a y - M.prob s a y) * V y := by
      simp only [qValue, hr, sub_mul, sum_sub_distrib]
      ring
    have h3 : |qValue M' γ V s a - qValue M γ V s a| ≤ γ * e := by
      rw [h2, abs_mul, abs_of_nonneg hγ0]
      exact mul_le_mul_of_nonneg_left (he s a) hγ0
    have e1 : Q' s a - Q s a =
        (qValue M' γ V' s a - qValue M' γ V s a) + (qValue M' γ V s a - qValue M γ V s a) := by
      rw [hQ', hQ, softQ, softQ]
      ring
    rw [e1]
    exact (abs_add_le _ _).trans (add_le_add h1 h3)
  have hDle : D ≤ γ * e / (1 - γ) := by
    have h := hQb p.1 p.2
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  exact (hp (s, a)).trans hDle

/-! ### Samples -/

-- An average over empirical frequencies is the average over the samples.
private lemma sum_empFreq_mul {n : ℕ} (x : Fin n → S) (f : S → ℝ) :
    ∑ y, empFreq x y * f y = (1 / (n : ℝ)) * ∑ i, f (x i) := by
  rw [← sum_fiberwise univ x (fun i => f (x i)), mul_sum]
  refine sum_congr rfl fun y _ => ?_
  have h : ∑ i ∈ univ.filter (fun i => x i = y), f (x i) =
      ∑ _i ∈ univ.filter (fun i => x i = y), f y :=
    sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2]
  rw [h, sum_const, nsmul_eq_mul, empFreq]
  ring

/-- **Planning with a generative model in an entropy-regularized process.** Let $S$ and $A$ be
finite sets of states and actions, with $A$ nonempty, $r(s, a)$ the rewards, $P(y \mid s, a)$ the
transition probabilities, $0 \le \gamma < 1$ the discount and $\lambda > 0$ the temperature. The
entropy-regularized optimal value $V^*$ is the solution of $V^*(s) = \lambda \log \sum_a e^{Q^*(s,
a)/\lambda}$, where $Q^*(s, a) = r(s, a) + \gamma \sum_y P(y \mid s, a) V^*(y)$. The
entropy-regularized value of a stationary stochastic policy $\pi$ is the solution of $V^\pi(s) =
\sum_a \pi(a \mid s)\bigl(r(s, a) - \lambda \log \pi(a \mid s) + \gamma \sum_y P(y \mid s, a)
V^\pi(y)\bigr)$. The soft-max policy of action values $Q$ is $\pi_Q(a \mid s) = e^{Q(s, a)/\lambda}
/ \sum_b e^{Q(s, b)/\lambda}$, and $\pi^* = \pi_{Q^*}$.

For every pair $(s, a)$, let $y_{s,a,1}, \dots, y_{s,a,n}$, with $n \ge 1$, be independent
samples of $P(\cdot \mid s, a)$; nothing is assumed on the samples of different pairs. Let
$\hat P(y \mid s, a)$ be the fraction of them equal to $y$, let $\hat Q$ be the
entropy-regularized optimal action values of the process with transitions $\hat P$ and the same
rewards, and let $\hat\pi = \pi_{\hat Q}$ be its soft-max policy, with value $V^{\hat\pi}$ in the
true process. Let $c_1 \le V^*(s) \le c_2$ for every $s$, and $\delta > 0$. Then the outer
probability of the event that, for some state $s_0$,
$$V^*(s_0) - V^{\hat\pi}(s_0) >
\frac{\gamma^2 (c_2 - c_1)^2 \log(2|S||A|/\delta)}{4\lambda(1 - \gamma)^3 n}$$
is at most $\delta$; the measurability of this event is not used. For $\delta \ge 1$, or when there
is no state, the statement is trivial. For a fixed temperature, confidence level and process, the
upper bound is of order $1/n$, while the bound $2\varepsilon/(1 - \gamma)$ for the greedy policy of
action values with error $\varepsilon$, the one available without regularization, gives order
$1/\sqrt n$.

Source: derived here. Background: [D. Tiapkin, D. Belomestny, D. Calandriello, É. Moulines,
R. Munos, A. Naumov, P. Perrault, Y. Tang, M. Valko and P. Ménard, *Fast Rates for Maximum Entropy
Exploration*, ICML 2023 (read: Appendix E.4, Lemma E.8, in the arXiv version of 6 June
2023)][tiapkin2023fast], who obtain fast rates for exploration from a bound of the loss that is
quadratic in the errors, in episodic processes. -/
theorem soft_planning_generative (hτ : 0 < τ) {n : ℕ} (hn : 0 < n)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [MeasurableSpace S]
    [MeasurableSingletonClass S] (X : S → A → Fin n → Ω → S) (hX : ∀ s a j, Measurable (X s a j))
    (hI : ∀ s a, iIndepFun (X s a) μ) (hp : ∀ s a j y, μ.real (X s a j ⁻¹' {y}) = M.prob s a y)
    {c₁ c₂ δ : ℝ} (hV : ∀ s, softValue M γ τ hM hγ0 hγ1 hτ s ∈ Set.Icc c₁ c₂) (hδ : 0 < δ) :
    μ.real {ω | ∃ s₀, γ ^ 2 * (c₂ - c₁) ^ 2 * Real.log (2 * Fintype.card S * Fintype.card A / δ) /
        (4 * τ * (1 - γ) ^ 3 * n) <
      softValue M γ τ hM hγ0 hγ1 hτ s₀ - softPolicyValue M γ τ hM hγ0 hγ1
        (softmaxPolicy (softQ (empiricalMDP M fun s a j => X s a j ω) γ τ
          (empiricalMDP_stochastic M _ hn) hγ0 hγ1 hτ) τ) s₀} ≤ δ := by
  rcases isEmpty_or_nonempty S with hS | hS
  · -- No state: the event is empty.
    have h : {ω | ∃ s₀ : S, γ ^ 2 * (c₂ - c₁) ^ 2 *
        Real.log (2 * Fintype.card S * Fintype.card A / δ) / (4 * τ * (1 - γ) ^ 3 * n) <
        softValue M γ τ hM hγ0 hγ1 hτ s₀ - softPolicyValue M γ τ hM hγ0 hγ1
          (softmaxPolicy (softQ (empiricalMDP M fun s a i => X s a i ω) γ τ
            (empiricalMDP_stochastic M _ hn) hγ0 hγ1 hτ) τ) s₀} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun ⟨s₀, _⟩ => isEmptyElim s₀
    rw [h, measureReal_empty]
    exact hδ.le
  obtain ⟨s₁⟩ := id hS
  obtain ⟨a₁⟩ := (inferInstance : Nonempty A)
  have : IsProbabilityMeasure μ := (hI s₁ a₁).isProbabilityMeasure
  set V := softValue M γ τ hM hγ0 hγ1 hτ with hVdef
  have hc' : c₁ ≤ c₂ := (hV s₁).1.trans (hV s₁).2
  -- The loss is at most the bound whenever the transitions applied to `V*` have error at most
  -- `t` at every pair.
  have hgood : ∀ ω (t : ℝ), 0 ≤ t → (∀ s a, |∑ y, ((empiricalMDP M fun s a i => X s a i ω).prob
      s a y - M.prob s a y) * V y| ≤ t) → ∀ s₀, softValue M γ τ hM hγ0 hγ1 hτ s₀ -
        softPolicyValue M γ τ hM hγ0 hγ1 (softmaxPolicy (softQ (empiricalMDP M fun s a i =>
          X s a i ω) γ τ (empiricalMDP_stochastic M _ hn) hγ0 hγ1 hτ) τ) s₀ ≤
        (γ * t / (1 - γ)) ^ 2 / (2 * τ) / (1 - γ) := by
    intro ω t _ he s₀
    have hQ := abs_softQ_sub_le hM hγ0 hγ1 hτ (empiricalMDP_stochastic M _ hn) rfl he
    have hloss := ((soft_planning_loss hM hγ0 hγ1 hτ s₀).2 _ (γ * t / (1 - γ))
      (fun s a => hQ s a)).2
    exact hloss.trans (div_le_div_of_nonneg_right (min_le_right _ _) (by linarith))
  rcases hc'.lt_or_eq with hc | hc
  swap
  · -- A constant optimal value: the empirical action values are exact and the loss is `0`.
    have h : {ω | ∃ s₀ : S, γ ^ 2 * (c₂ - c₁) ^ 2 *
        Real.log (2 * Fintype.card S * Fintype.card A / δ) / (4 * τ * (1 - γ) ^ 3 * n) <
        softValue M γ τ hM hγ0 hγ1 hτ s₀ - softPolicyValue M γ τ hM hγ0 hγ1
          (softmaxPolicy (softQ (empiricalMDP M fun s a i => X s a i ω) γ τ
            (empiricalMDP_stochastic M _ hn) hγ0 hγ1 hτ) τ) s₀} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_lt]
      intro s₀
      have hVc : ∀ y, V y = c₁ := fun y => le_antisymm (hc ▸ (hV y).2) (hV y).1
      have he : ∀ s a, |∑ y, ((empiricalMDP M fun s a i => X s a i ω).prob s a y -
          M.prob s a y) * V y| ≤ 0 := fun s a => by
        have h1 : ∑ y, (empiricalMDP M fun s a i => X s a i ω).prob s a y = 1 :=
          (empiricalMDP_stochastic M _ hn).2 s a
        simp only [hVc, ← sum_mul, sum_sub_distrib, h1, hM.2 s a, sub_self, zero_mul, abs_zero,
          le_refl]
      have h2 := hgood ω 0 le_rfl he s₀
      rw [hc, sub_self] at *
      simpa using h2
    rw [h, measureReal_empty]
    exact hδ.le
  by_cases hδ1 : 1 ≤ δ
  · exact measureReal_le_one.trans hδ1
  push Not at hδ1
  have hS1 : (1 : ℝ) ≤ Fintype.card S := by exact_mod_cast Fintype.card_pos
  have hA1 : (1 : ℝ) ≤ Fintype.card A := by exact_mod_cast Fintype.card_pos
  set N : ℝ := (Fintype.card S : ℝ) * Fintype.card A with hN
  have hN1 : 1 ≤ N := one_le_mul_of_one_le_of_one_le hS1 hA1
  set K : ℝ := 2 * Fintype.card S * Fintype.card A / δ with hK
  have hK1 : 1 < K := by
    rw [hK, lt_div_iff₀ hδ]
    nlinarith
  have hlog : 0 < Real.log K := Real.log_pos hK1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set t : ℝ := (c₂ - c₁) * Real.sqrt (Real.log K / (2 * n)) with ht
  have ht0 : 0 ≤ t := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  have ht2 : t ^ 2 = (c₂ - c₁) ^ 2 * (Real.log K / (2 * n)) := by
    rw [ht, mul_pow, Real.sq_sqrt (by positivity)]
  have hVm : Measurable V := measurable_of_countable V
  set E : S × A → Set Ω := fun q => {ω | t ≤ |(1 / n : ℝ) * ∑ i, V (X q.1 q.2 i ω) -
    (1 / n : ℝ) * ∑ i, ∫ ω', V (X q.1 q.2 i ω') ∂μ|} with hE
  have hEb : ∀ q, μ.real (E q) ≤ δ / N := by
    intro q
    have h := MathlibExt.Probability.HoeffdingBounded.measureReal_abs_avg_sub_ge_le
      (Z := fun i ω => V (X q.1 q.2 i ω))
      ((hI q.1 q.2).comp (fun _ => V) (fun _ => hVm))
      (fun i => (hVm.comp (hX q.1 q.2 i)).aemeasurable)
      (fun i => ae_of_all _ fun ω => hV _) ht0
    have hexp : -2 * (n : ℝ) * t ^ 2 / (c₂ - c₁) ^ 2 = -Real.log K := by
      rw [ht2]
      field_simp
    rw [hexp, Real.exp_neg, Real.exp_log (by linarith)] at h
    have e : 2 * K⁻¹ = δ / N := by
      rw [hK, hN]
      field_simp
    rw [e] at h
    exact h
  have hunion : μ.real (⋃ q, E q) ≤ δ := by
    refine (measureReal_iUnion_fintype_le E).trans ?_
    calc ∑ q, μ.real (E q) ≤ ∑ _q : S × A, δ / N := sum_le_sum fun q _ => hEb q
      _ = δ := by
        rw [sum_const, card_univ, Fintype.card_prod, nsmul_eq_mul]
        push_cast
        rw [← hN]
        field_simp
  refine (measureReal_mono ?_).trans hunion
  intro ω hω
  by_contra hnot
  simp only [Set.mem_iUnion, not_exists] at hnot
  obtain ⟨s₀, hs₀⟩ := hω
  have he : ∀ s a, |∑ y, ((empiricalMDP M fun s a i => X s a i ω).prob s a y - M.prob s a y) *
      V y| ≤ t := by
    intro s a
    have h := hnot (s, a)
    simp only [hE, Set.mem_ofPred_eq, not_le] at h
    have e1 : ∑ y, ((empiricalMDP M fun s a i => X s a i ω).prob s a y - M.prob s a y) * V y =
        (1 / n : ℝ) * ∑ i, V (X s a i ω) - (1 / n : ℝ) * ∑ i, ∫ ω', V (X s a i ω') ∂μ := by
      have hmean : ∀ i, ∫ ω', V (X s a i ω') ∂μ = ∑ y, M.prob s a y * V y := fun i =>
        ProbabilityTheory.integral_comp_eq_sum_of_measureReal_preimage (hX s a i).aemeasurable
          (hp s a i) V
      simp only [hmean, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sub_mul,
        sum_sub_distrib]
      change ∑ y, empFreq (fun i => X s a i ω) y * V y - _ = _
      rw [sum_empFreq_mul]
      field_simp
    rw [e1]
    exact h.le
  have hloss := hgood ω t ht0 he s₀
  have hmin : (γ * t / (1 - γ)) ^ 2 / (2 * τ) / (1 - γ) =
      γ ^ 2 * (c₂ - c₁) ^ 2 * Real.log K / (4 * τ * (1 - γ) ^ 3 * n) := by
    have h1 : 0 < 1 - γ := by linarith
    rw [div_pow, mul_pow, ht2]
    field_simp
    ring
  exact absurd (hloss.trans hmin.le) (not_le.2 hs₀)

end Cslib.Algorithms.Lean.MarkovDecision.Simplex.SoftPlanning
