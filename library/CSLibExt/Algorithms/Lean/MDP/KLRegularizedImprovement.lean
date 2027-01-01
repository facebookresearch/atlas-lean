/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.MDP.PerformanceDifference
public import MathlibExt.Analysis.Convex.StdSimplexWeights
public import MathlibExt.GameTheory.ImplicitMultiplicativeWeights
import CSLibExt.MachineLearning.KLRegularizedOptimalPolicy
import MathlibExt.GameTheory.MixedPayoffProductMeasure
import MathlibExt.InformationTheory.FiniteEntropy
import MathlibExt.InformationTheory.Pinsker

/-!
# The gain of a KL-regularized policy improvement step

A KL-regularized policy improvement step starts from a policy $\pi$ of a finite discounted MDP,
estimates its action values $Q^\pi$ by some $\hat Q$, and then, in every state $s$, chooses a
distribution of actions $\pi'_s$ that maximizes
$$L_s(\mu) = \sum_a \mu(a)\hat Q(s, a) - \beta\,\mathrm{KL}(\mu \,\|\, \pi_s),$$
exactly or up to $\delta_s$, where $\pi_s = \pi(\cdot \mid s)$ and $\beta \ge 0$. For
$\beta > 0$ the maximizer is the tilted policy $\hat\pi_s(a) \propto \pi_s(a)
e^{\hat Q(s, a)/\beta}$ (`tilted`). With $d$ the discounted state occupancy of $\pi'$ from a state
$s_0$:

* `kl_improvement_exact`: the gain $V^{\pi'}(s_0) - V^\pi(s_0)$ is, exactly,
  $\frac{1}{1-\gamma}\sum_s d(s)$ times the sum of
  $\beta\,\mathrm{KL}(\pi'_s \,\|\, \pi_s) + \beta\,\mathrm{KL}(\pi_s \,\|\, \hat\pi_s) -
  \beta\,\mathrm{KL}(\pi'_s \,\|\, \hat\pi_s)$ and of an error term
  $\sum_a (\pi'_s(a) - \pi_s(a))(Q^\pi(s, a) - \hat Q(s, a))$. With exact action values the step
  gains $\frac{\beta}{1-\gamma}\sum_s d(s)$ times the symmetrized divergence of $\pi'_s$ and
  $\pi_s$; with errors at most $\varepsilon$, the tilted step loses at most
  $\frac{1}{1-\gamma}\min(2\varepsilon, \varepsilon^2/(4\beta))$.
* `kl_improvement_approx`: if $|\hat Q - Q^\pi| \le \varepsilon$, the gain is at least
  $\frac{1}{1-\gamma}\sum_s d(s)(\beta\,\mathrm{KL}(\pi'_s \,\|\, \pi_s) - \delta_s -
  2\varepsilon)$, and, for $\beta > 0$, at least
  $-\frac{1}{1-\gamma}(\sum_s d(s)\delta_s + \min(2\varepsilon, \varepsilon^2/(2\beta)))$.
  For the tilted step itself the constant $1/2$ of $\varepsilon^2/(2\beta)$ improves to $1/4$.

## Implementation notes

Policies are `StochasticPolicy`, and the values, action values and occupancies are those of the
performance difference lemma (`performance_difference`), which turns the gain into an average
of $\sum_a (\pi'_s(a) - \pi_s(a)) Q^\pi(s, a)$ over $d$. The divergence of two probability
vectors is the real sum `klRow`; it is the Kullback–Leibler divergence of their laws when the
first vanishes where the second does, which every statement assumes where it uses it. The identity
$L_s(\mu) = \beta \log \sum_a \pi_s(a) e^{\hat Q(s, a)/\beta} - \beta\,\mathrm{KL}(\mu \,\|\,
\hat\pi_s)$ comes from the optimal policy of KL-regularized reward maximization (module
`KLRegularizedOptimalPolicy`), and the quadratic bound from Pinsker's inequality.

## References

* [D. R. Jiang, A. Samanta, Y. Yang, J. Bhandari, R. Munos and T. Lu, *Iterative Policy
  Optimization: Batch-Online Multi-Turn RL via Single-Turn RL*, arXiv:2511.21638, version of 6
  November 2026 (read: Appendix C, Theorem C.1)][jiang2025iterative]
* [R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct Preference
  Optimization: Your Language Model is Secretly a Reward Model*, NeurIPS 2023][rafailov2023direct]
  (not read; unverified)
* M. Gheshlaghi Azar, M. Rowland, B. Piot, D. Guo, D. Calandriello, M. Valko and R. Munos, *A
  General Theoretical Paradigm to Understand Learning from Human Preferences*, AISTATS 2024 (not
  read; unverified)
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.Simplex.KLRegularizedImprovement

open Finset StochasticPolicy Convexity

variable {S A : Type*} [Fintype A]

/-! ### Divergences and the tilted policy -/

-- The Kullback–Leibler divergence `KL(μ ‖ ν) = ∑ a, μ(a) log (μ(a) / ν(a))` of two probability
-- vectors, with `0 log (0 / x) = 0`; it is the divergence of their laws when `ν(a) = 0` implies
-- `μ(a) = 0`.
@[nolint docBlame]
noncomputable abbrev klRow (μ ν : StdSimplex ℝ A) : ℝ :=
  MathlibExt.GameTheory.ImplicitMultiplicativeWeights.kl μ ν

-- The normalization `∑ b, π(b | s) exp (Q(s, b) / β)` of the tilted policy is positive.
theorem sum_prob_mul_exp_pos (π : StochasticPolicy S A) (Q : S → A → ℝ) (β : ℝ) (s : S) :
    0 < ∑ b, π.prob s b * Real.exp (Q s b / β) := by
  simpa only [Cslib.MachineLearning.KLRegularizedReward.partitionFunction,
    StdSimplex.toReal_toPMF_apply, StochasticPolicy.prob] using
    Cslib.MachineLearning.KLRegularizedReward.partitionFunction_pos
      (fun p : S × A => Q p.1 p.2) (fun s => (π s).toPMF) β s

-- The tilted policy `π̂(a | s) = π(a | s) exp (Q(s, a) / β) / ∑ b, π(b | s) exp (Q(s, b) / β)`.
@[nolint docBlame]
noncomputable def tilted (π : StochasticPolicy S A) (Q : S → A → ℝ) (β : ℝ) :
    StochasticPolicy S A := fun s =>
  have hZ := sum_prob_mul_exp_pos π Q β s
  StdSimplex.ofWeights
    (fun a => π.prob s a * Real.exp (Q s a / β) / ∑ b, π.prob s b * Real.exp (Q s b / β))
    (fun a => div_nonneg (mul_nonneg (π.prob_nonneg s a) (Real.exp_pos _).le) hZ.le)
    (by rw [← sum_div]; exact div_self hZ.ne')

-- The probabilities of the tilted policy.
private lemma tilted_prob (π : StochasticPolicy S A) (Q : S → A → ℝ) (β : ℝ) (s : S) (a : A) :
    (tilted π Q β).prob s a =
      π.prob s a * Real.exp (Q s a / β) / ∑ b, π.prob s b * Real.exp (Q s b / β) :=
  by
    unfold tilted StochasticPolicy.prob
    exact StdSimplex.ofWeights_weights _ _ _ a

-- The tilted policy vanishes exactly where the policy does.
private lemma tilted_prob_eq_zero (π : StochasticPolicy S A) (Q : S → A → ℝ) (β : ℝ) (s : S)
    (a : A) : (tilted π Q β).prob s a = 0 ↔ π.prob s a = 0 := by
  rw [tilted_prob, div_eq_zero_iff, mul_eq_zero]
  have h1 := (Real.exp_pos (Q s a / β)).ne'
  have h2 := (sum_prob_mul_exp_pos π Q β s).ne'
  tauto

-- Pinsker's inequality for `klRow`.
private lemma pinsker_row (μ ν : StdSimplex ℝ A) (h : ∀ a, ν.weights a = 0 → μ.weights a = 0) :
    (∑ a, |μ.weights a - ν.weights a|) ^ 2 ≤ 2 * klRow μ ν :=
  MathlibExt.InformationTheory.Pinsker.csiszar_kullback_pinsker_of_support _ _
    (fun a => μ.weights_nonneg a) (fun a => ν.weights_nonneg a) μ.total_of_fintype
    ν.total_of_fintype h

-- `klRow` is nonnegative.
private lemma klRow_nonneg (μ ν : StdSimplex ℝ A) (h : ∀ a, ν.weights a = 0 → μ.weights a = 0) :
    0 ≤ klRow μ ν := by
  have := pinsker_row μ ν h
  nlinarith [sq_nonneg (∑ a, |μ.weights a - ν.weights a|)]

-- `KL(ν ‖ ν) = 0`.
private lemma klRow_self (ν : StdSimplex ℝ A) : klRow ν ν = 0 := by
  refine sum_eq_zero fun a _ => ?_
  by_cases h : ν.weights a = 0
  · rw [h, zero_mul]
  · rw [div_self h, Real.log_one, mul_zero]

-- The gap identity, from the optimal policy of KL-regularized reward maximization: for `μ ≪ π`,
-- `∑ μ Q - β KL(μ ‖ π) = β log Z - β KL(μ ‖ π̂)`.
private lemma gap {β : ℝ} (hβ : β ≠ 0) (π : StochasticPolicy S A) (Q : S → A → ℝ) (s : S)
    (μ : StdSimplex ℝ A) (hμ : ∀ a, π.prob s a = 0 → μ.weights a = 0) :
    ∑ a, μ.weights a * Q s a - β * klRow μ (π s) =
      β * Real.log (∑ b, π.prob s b * Real.exp (Q s b / β)) -
        β * klRow μ (tilted π Q β s) := by
  let _ : MeasurableSpace A := ⊤
  have : MeasurableSingletonClass A := ⟨fun _ => trivial⟩
  have hδ : ∀ a, (π s).toPMF a = 0 → μ.toPMF a = 0 := fun a h => by
    rw [StdSimplex.toPMF_apply, ENNReal.ofReal_eq_zero] at h ⊢
    exact (hμ a (le_antisymm h ((π s).weights_nonneg a))).le
  have h := Cslib.MachineLearning.KLRegularizedReward.sub_eq_log_partitionFunction_sub_klDiv
    (fun p : S × A => Q p.1 p.2) (fun s => (π s).toPMF) hβ s hδ
  have hpq : ∀ a, Cslib.MachineLearning.KLRegularizedReward.optimalPolicy
      (fun p : S × A => Q p.1 p.2) (fun s => (π s).toPMF) β s a = 0 → μ.toPMF a = 0 := by
    intro a ha
    rw [Cslib.MachineLearning.KLRegularizedReward.optimalPolicy_eq_zero_iff] at ha
    exact hδ a ha
  rw [InformationTheory.toReal_klDiv_toMeasure hpq] at h
  simp only [StdSimplex.toReal_toPMF_apply,
    Cslib.MachineLearning.KLRegularizedReward.optimalPolicy_toReal,
    Cslib.MachineLearning.KLRegularizedReward.partitionFunction] at h
  unfold klRow
  exact h

-- The difference of the regularized objectives of two distributions `μ ≪ π` and `π`:
-- `∑ (μ - π) Q = β KL(μ ‖ π) + β KL(π ‖ π̂) - β KL(μ ‖ π̂)`.
private lemma sum_sub_mul_eq {β : ℝ} (hβ : β ≠ 0) (π : StochasticPolicy S A) (Q : S → A → ℝ)
    (s : S) (μ : StdSimplex ℝ A) (hμ : ∀ a, π.prob s a = 0 → μ.weights a = 0) :
    ∑ a, (μ.weights a - π.prob s a) * Q s a =
      β * klRow μ (π s) + β * klRow (π s) (tilted π Q β s) - β * klRow μ (tilted π Q β s) := by
  have h1 := gap hβ π Q s μ hμ
  have h2 := gap hβ π Q s (π s) (fun a h => h)
  rw [klRow_self, mul_zero, sub_zero] at h2
  simp only [sub_mul, sum_sub_distrib]
  change ∑ a, μ.weights a * Q s a - ∑ a, (π s).weights a * Q s a = _
  linarith

/-! ### The gain of a policy change -/

variable [Fintype S] [DecidableEq S] {M : MDP S A ℝ} {γ : ℝ} (hM : M.Stochastic)
  (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)

-- The performance difference lemma with action values:
-- `V^{π'}(s₀) - V^π(s₀) = (1 - γ)⁻¹ ∑ s, d(s) ∑ a, (π'(a | s) - π(a | s)) Q^π(s, a)`.
private lemma gain_eq (π π' : StochasticPolicy S A) (s₀ : S) :
    stochValue M γ hM hγ0 hγ1 π' s₀ - stochValue M γ hM hγ0 hγ1 π s₀ =
      (1 - γ)⁻¹ * ∑ s, occupancy hM hγ0 hγ1 π' s₀ s *
        ∑ a, (π'.prob s a - π.prob s a) * stochQValue hM hγ0 hγ1 π s a := by
  rw [performance_difference hM hγ0 hγ1 π π' s₀]
  congr 1
  refine sum_congr rfl fun s _ => ?_
  congr 1
  have h := sum_prob_mul_advantage hM hγ0 hγ1 π s
  simp only [advantage, mul_sub, sum_sub_distrib, ← sum_mul, π'.sum_prob, π.sum_prob,
    one_mul, sub_mul] at h ⊢
  linarith

include hM hγ0 hγ1 in
/-- **The exact gain of a KL-regularized improvement step.** Let $S$ and $A$ be finite sets of
states and actions, $r(s, a)$ the rewards, $P(s, a, s')$ the transition probabilities and
$0 \le \gamma < 1$ the discount. For a stationary stochastic policy $\pi$ write $\pi_s$ for the
distribution of its action in state $s$, $V^\pi(s)$ for its expected discounted return from $s$,
and $Q^\pi(s, a)$ for the return when action $a$ is taken first in $s$ and $\pi$ is followed
afterwards. For a policy $\pi'$ and a state $s_0$, let $d(s)$ be the discounted state occupancy
of $\pi'$ from $s_0$: $(1 - \gamma) \sum_t \gamma^t$ times the probability that $\pi'$ is in $s$
at time $t$. For distributions $\mu$ and $\nu$ on $A$, let
$\mathrm{KL}(\mu \,\|\, \nu) = \sum_a \mu(a) \log(\mu(a)/\nu(a))$, with $0 \log(0/x) = 0$.

Fix action values $\hat Q(s, a)$ and $\beta > 0$, let
$L_s(\mu) = \sum_a \mu(a) \hat Q(s, a) - \beta\,\mathrm{KL}(\mu \,\|\, \pi_s)$, and let $\hat\pi$
be the tilted policy
$\hat\pi_s(a) = \pi_s(a) e^{\hat Q(s, a)/\beta} / \sum_b \pi_s(b) e^{\hat Q(s, b)/\beta}$. Let
$$G_s = \beta\,\mathrm{KL}(\pi'_s \,\|\, \pi_s) + \beta\,\mathrm{KL}(\pi_s \,\|\, \hat\pi_s) -
\beta\,\mathrm{KL}(\pi'_s \,\|\, \hat\pi_s) +
\sum_a (\pi'_s(a) - \pi_s(a))(Q^\pi(s, a) - \hat Q(s, a)).$$

1. For every state $s$, $\hat\pi_s$ maximizes $L_s$ over the distributions that vanish where
   $\pi_s$ vanishes.
2. If $\pi'$ vanishes where $\pi$ vanishes, then
   $V^{\pi'}(s_0) - V^\pi(s_0) = \frac{1}{1-\gamma} \sum_s d(s) G_s$.
3. With exact action values, $\hat Q = Q^\pi$, the tilted policy $\pi' = \hat\pi$ gains
   $V^{\pi'}(s_0) - V^\pi(s_0) = \frac{\beta}{1-\gamma} \sum_s d(s)
   (\mathrm{KL}(\pi'_s \,\|\, \pi_s) + \mathrm{KL}(\pi_s \,\|\, \pi'_s))$.
4. If $|\hat Q(s, a) - Q^\pi(s, a)| \le \varepsilon$ for all $s$ and $a$, the tilted policy loses
   little: $V^{\hat\pi}(s_0) - V^\pi(s_0) \ge
   -\frac{1}{1-\gamma}\min(2\varepsilon, \varepsilon^2/(4\beta))$.

Source: derived here, except item 1, which is the known solution of KL-regularized reward
maximization, applied in each state to the reward $\hat Q(s, \cdot)$: [R. Rafailov, A. Sharma, E.
Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct Preference Optimization: Your Language Model
is Secretly a Reward Model*, NeurIPS 2023][rafailov2023direct] (not read; unverified); M. Gheshlaghi
Azar, M. Rowland, B. Piot, D. Guo, D. Calandriello, M. Valko and R. Munos, *A General Theoretical
Paradigm to Understand Learning from Human Preferences*, AISTATS 2024 (not read; unverified).
Background: [D. R. Jiang, A. Samanta, Y. Yang, J. Bhandari, R. Munos and T. Lu, *Iterative Policy
Optimization: Batch-Online Multi-Turn RL via Single-Turn RL*, arXiv:2511.21638, version of 6
November 2026 (read: Appendix C, Theorem C.1)][jiang2025iterative], who bound the gain of an
approximate step from below, with the error term $2\varepsilon$. -/
theorem kl_improvement_exact {β : ℝ} (hβ : 0 < β) (π π' : StochasticPolicy S A)
    (Q : S → A → ℝ) (s₀ : S) :
    (∀ s (μ : StdSimplex ℝ A), (∀ a, π.prob s a = 0 → μ.weights a = 0) →
      ∑ a, μ.weights a * Q s a - β * klRow μ (π s) ≤
        ∑ a, (tilted π Q β).prob s a * Q s a - β * klRow (tilted π Q β s) (π s)) ∧
    ((∀ s a, π.prob s a = 0 → π'.prob s a = 0) →
      stochValue M γ hM hγ0 hγ1 π' s₀ - stochValue M γ hM hγ0 hγ1 π s₀ =
        (1 - γ)⁻¹ * ∑ s, occupancy hM hγ0 hγ1 π' s₀ s *
          (β * klRow (π' s) (π s) + β * klRow (π s) (tilted π Q β s) -
            β * klRow (π' s) (tilted π Q β s) +
            ∑ a, (π'.prob s a - π.prob s a) * (stochQValue hM hγ0 hγ1 π s a - Q s a))) ∧
    stochValue M γ hM hγ0 hγ1 (tilted π (stochQValue hM hγ0 hγ1 π) β) s₀ -
        stochValue M γ hM hγ0 hγ1 π s₀ =
      β / (1 - γ) * ∑ s, occupancy hM hγ0 hγ1 (tilted π (stochQValue hM hγ0 hγ1 π) β) s₀ s *
        (klRow (tilted π (stochQValue hM hγ0 hγ1 π) β s) (π s) +
          klRow (π s) (tilted π (stochQValue hM hγ0 hγ1 π) β s)) ∧
    ∀ ε : ℝ, (∀ s a, |Q s a - stochQValue hM hγ0 hγ1 π s a| ≤ ε) →
      -((1 - γ)⁻¹ * min (2 * ε) (ε ^ 2 / (4 * β))) ≤
        stochValue M γ hM hγ0 hγ1 (tilted π Q β) s₀ - stochValue M γ hM hγ0 hγ1 π s₀ := by
  have hβ0 : β ≠ 0 := hβ.ne'
  -- The exact gain, for any action values.
  have hgain : ∀ (Q : S → A → ℝ) (π' : StochasticPolicy S A),
      (∀ s a, π.prob s a = 0 → π'.prob s a = 0) →
      stochValue M γ hM hγ0 hγ1 π' s₀ - stochValue M γ hM hγ0 hγ1 π s₀ =
        (1 - γ)⁻¹ * ∑ s, occupancy hM hγ0 hγ1 π' s₀ s *
          (β * klRow (π' s) (π s) + β * klRow (π s) (tilted π Q β s) -
            β * klRow (π' s) (tilted π Q β s) +
            ∑ a, (π'.prob s a - π.prob s a) * (stochQValue hM hγ0 hγ1 π s a - Q s a)) := by
    intro Q π' hac
    rw [gain_eq hM hγ0 hγ1 π π' s₀]
    congr 1
    refine sum_congr rfl fun s _ => ?_
    congr 1
    have h := sum_sub_mul_eq hβ0 π Q s (π' s) (hac s)
    rw [← h, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    change _ = ((π' s).weights a - π.prob s a) * Q s a +
      ((π' s).weights a - π.prob s a) * (stochQValue hM hγ0 hγ1 π s a - Q s a)
    unfold StochasticPolicy.prob
    ring
  refine ⟨fun s μ hμ => ?_, hgain Q π', ?_, fun ε hε => ?_⟩
  · -- The tilted policy is a maximizer.
    have h1 := gap hβ0 π Q s μ hμ
    have h2 := gap hβ0 π Q s (tilted π Q β s) fun a h => (tilted_prob_eq_zero π Q β s a).2 h
    rw [klRow_self, mul_zero, sub_zero] at h2
    have h3 := klRow_nonneg μ (tilted π Q β s) fun a h =>
      hμ a ((tilted_prob_eq_zero π Q β s a).1 h)
    change ∑ a, (tilted π Q β s).weights a * Q s a - β * klRow (tilted π Q β s) (π s) ≥ _
    nlinarith
  · -- The exact step.
    rw [hgain (stochQValue hM hγ0 hγ1 π) _ fun s a h => (tilted_prob_eq_zero _ _ β s a).2 h]
    simp only [klRow_self, sub_self, mul_zero, sum_const_zero, add_zero, sub_zero, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [div_eq_mul_inv]
    ring
  · -- The loss of the tilted step with errors in the action values.
    have hac : ∀ s a, π.prob s a = 0 → (tilted π Q β).prob s a = 0 := fun s a h =>
      (tilted_prob_eq_zero π Q β s a).2 h
    have hε0 : 0 ≤ ε := by
      obtain ⟨a, -⟩ : ∃ a, 0 < π.prob s₀ a := by
        by_contra h
        have h' : ∑ a, π.prob s₀ a ≤ 0 :=
          sum_nonpos fun a _ => le_of_not_gt fun ha => h ⟨a, ha⟩
        rw [π.sum_prob] at h'
        linarith
      exact (abs_nonneg _).trans (hε s₀ a)
    set m := min (2 * ε) (ε ^ 2 / (4 * β)) with hm
    have hstate : ∀ s, -m ≤ β * klRow (tilted π Q β s) (π s) +
        β * klRow (π s) (tilted π Q β s) - β * klRow (tilted π Q β s) (tilted π Q β s) +
        ∑ a, ((tilted π Q β).prob s a - π.prob s a) * (stochQValue hM hγ0 hγ1 π s a - Q s a) := by
      intro s
      rw [klRow_self, mul_zero, sub_zero]
      set y := ∑ a, |(tilted π Q β).prob s a - π.prob s a| with hy
      have hy2 : y ≤ 2 := by
        calc y ≤ ∑ a, ((tilted π Q β).prob s a + π.prob s a) := sum_le_sum fun a _ => by
              rw [abs_le]
              constructor <;> linarith [(tilted π Q β).prob_nonneg s a, π.prob_nonneg s a]
          _ = 2 := by rw [sum_add_distrib, (tilted π Q β).sum_prob, π.sum_prob]; norm_num
      have herr : -(ε * y) ≤ ∑ a, ((tilted π Q β).prob s a - π.prob s a) *
          (stochQValue hM hγ0 hγ1 π s a - Q s a) := by
        have h : |∑ a, ((tilted π Q β).prob s a - π.prob s a) *
            (stochQValue hM hγ0 hγ1 π s a - Q s a)| ≤ ε * y := by
          refine (abs_sum_le_sum_abs _ _).trans ?_
          rw [hy, mul_sum]
          refine sum_le_sum fun a _ => ?_
          rw [abs_mul, mul_comm ε]
          exact mul_le_mul_of_nonneg_left (by rw [abs_sub_comm]; exact hε s a) (abs_nonneg _)
        exact (abs_le.1 h).1
      have hT : ∀ a, π.prob s a = 0 → (tilted π Q β s).weights a = 0 := hac s
      have hT' : ∀ a, (tilted π Q β s).weights a = 0 → (π s).weights a = 0 := fun a h =>
        (tilted_prob_eq_zero π Q β s a).1 h
      have hK1 := klRow_nonneg (tilted π Q β s) (π s) hT
      have hK2 := klRow_nonneg (π s) (tilted π Q β s) hT'
      have hP1 : y ^ 2 ≤ 2 * klRow (tilted π Q β s) (π s) := pinsker_row _ _ hT
      have hP2 : y ^ 2 ≤ 2 * klRow (π s) (tilted π Q β s) := by
        have h := pinsker_row (π s) (tilted π Q β s) hT'
        have e : ∑ a, |(π s).weights a - (tilted π Q β s).weights a| = y := by
          rw [hy]
          exact sum_congr rfl fun a _ => abs_sub_comm _ _
        rwa [e] at h
      rcases min_cases (2 * ε) (ε ^ 2 / (4 * β)) with ⟨hm', -⟩ | ⟨hm', -⟩
      · rw [hm, hm']
        have h4 : ε * y ≤ ε * 2 := mul_le_mul_of_nonneg_left hy2 hε0
        nlinarith [mul_nonneg hβ.le hK1, mul_nonneg hβ.le hK2]
      · rw [hm, hm']
        have key : β * y ^ 2 - ε * y + ε ^ 2 / (4 * β) = β * (y - ε / (2 * β)) ^ 2 := by
          field_simp
          ring
        have h5 : 0 ≤ β * (y - ε / (2 * β)) ^ 2 := by positivity
        have h6 : β * y ^ 2 ≤ β * klRow (tilted π Q β s) (π s) +
            β * klRow (π s) (tilted π Q β s) := by nlinarith
        linarith
    rw [hgain Q _ hac]
    have hd0 : ∀ s, 0 ≤ occupancy hM hγ0 hγ1 (tilted π Q β) s₀ s := fun s =>
      occupancy_nonneg hM hγ0 hγ1 _ s₀ s
    have hd1 : ∑ s, occupancy hM hγ0 hγ1 (tilted π Q β) s₀ s = 1 := sum_occupancy hM hγ0 hγ1 _ s₀
    have hsum := sum_le_sum fun s (_ : s ∈ univ) => mul_le_mul_of_nonneg_left (hstate s) (hd0 s)
    rw [← sum_mul, hd1, one_mul] at hsum
    have hc : 0 ≤ (1 - γ)⁻¹ := inv_nonneg.2 (by linarith)
    have := mul_le_mul_of_nonneg_left hsum hc
    linarith

include hM hγ0 hγ1 in
/-- **An approximate KL-regularized improvement step.** Let $S$ and $A$ be finite sets of
states and actions, $r(s, a)$ the rewards, $P(s, a, s')$ the transition probabilities and
$0 \le \gamma < 1$ the discount. For a stationary stochastic policy $\pi$ write $\pi_s$ for the
distribution of its action in state $s$, $V^\pi(s)$ for its expected discounted return from $s$,
and $Q^\pi(s, a)$ for the return when action $a$ is taken first in $s$ and $\pi$ is followed
afterwards. For a policy $\pi'$ and a state $s_0$, let $d(s)$ be the discounted state occupancy
of $\pi'$ from $s_0$: $(1 - \gamma) \sum_t \gamma^t$ times the probability that $\pi'$ is in $s$
at time $t$. For distributions $\mu$ and $\nu$ on $A$, let
$\mathrm{KL}(\mu \,\|\, \nu) = \sum_a \mu(a) \log(\mu(a)/\nu(a))$, with $0 \log(0/x) = 0$.

Fix action values $\hat Q(s, a)$ with $|\hat Q(s, a) - Q^\pi(s, a)| \le \varepsilon$ for all $s$
and $a$, and a real number $\beta$, nonnegative in the applications. Let
$L_s(\mu) = \sum_a \mu(a) \hat Q(s, a) - \beta\,\mathrm{KL}(\mu \,\|\, \pi_s)$; for $\beta = 0$ the
second term is $0$, whatever the supports. If $\beta > 0$, let $\pi'$ vanish where $\pi$ vanishes,
and let $\hat\pi$ be the tilted policy $\hat\pi_s(a) = \pi_s(a) e^{\hat Q(s, a)/\beta} / \sum_b
\pi_s(b) e^{\hat Q(s, b)/\beta}$. Let $\pi'$ be $\delta_s$-optimal in every state:
$L_s(\mu) \le L_s(\pi'_s) + \delta_s$ for every distribution $\mu$ that vanishes where $\pi_s$
vanishes. Let
$$B_s = \beta\,\mathrm{KL}(\pi'_s \,\|\, \pi_s) + \beta\,\mathrm{KL}(\pi_s \,\|\, \hat\pi_s) -
\delta_s - \varepsilon \sum_a |\pi'_s(a) - \pi_s(a)|.$$

1. $V^{\pi'}(s_0) - V^\pi(s_0) \ge \frac{1}{1-\gamma} \sum_s d(s)
   (\beta\,\mathrm{KL}(\pi'_s \,\|\, \pi_s) - \delta_s - 2\varepsilon)$.
2. If $\beta > 0$, then $V^{\pi'}(s_0) - V^\pi(s_0) \ge \frac{1}{1-\gamma} \sum_s d(s) B_s$
   and $V^{\pi'}(s_0) - V^\pi(s_0) \ge -\frac{1}{1-\gamma}(\sum_s d(s)\delta_s +
   \min(2\varepsilon, \varepsilon^2/(2\beta)))$.

So, with regularization, an error $\varepsilon$ in the action values costs at most
$\varepsilon^2/(2\beta)$ per step instead of $2\varepsilon$.

Source: [D. R. Jiang, A. Samanta, Y. Yang, J. Bhandari, R. Munos and T. Lu, *Iterative Policy
Optimization: Batch-Online Multi-Turn RL via Single-Turn RL*, arXiv:2511.21638, version of 6
November 2026 (read: Appendix C, Theorem C.1)][jiang2025iterative], whose theorem is item 1, for
$\beta \ge 0$. Derived here: item 1 for $\beta < 0$, and item 2, with the second divergence, the
error term $\varepsilon \sum_a |\pi'_s(a) - \pi_s(a)|$ in place of $2\varepsilon$, and the quadratic
bound. -/
theorem kl_improvement_approx {β ε : ℝ} (π π' : StochasticPolicy S A)
    (Q : S → A → ℝ) (δ : S → ℝ) (hε : ∀ s a, |Q s a - stochQValue hM hγ0 hγ1 π s a| ≤ ε)
    (hac : 0 < β → ∀ s a, π.prob s a = 0 → π'.prob s a = 0)
    (hopt : ∀ s (μ : StdSimplex ℝ A), (∀ a, π.prob s a = 0 → μ.weights a = 0) →
      ∑ a, μ.weights a * Q s a - β * klRow μ (π s) ≤
        ∑ a, π'.prob s a * Q s a - β * klRow (π' s) (π s) + δ s) (s₀ : S) :
    (1 - γ)⁻¹ * ∑ s, occupancy hM hγ0 hγ1 π' s₀ s * (β * klRow (π' s) (π s) - δ s - 2 * ε) ≤
      stochValue M γ hM hγ0 hγ1 π' s₀ - stochValue M γ hM hγ0 hγ1 π s₀ ∧
    (0 < β →
      (1 - γ)⁻¹ * ∑ s, occupancy hM hγ0 hγ1 π' s₀ s *
          (β * klRow (π' s) (π s) + β * klRow (π s) (tilted π Q β s) - δ s -
            ε * ∑ a, |π'.prob s a - π.prob s a|) ≤
        stochValue M γ hM hγ0 hγ1 π' s₀ - stochValue M γ hM hγ0 hγ1 π s₀ ∧
      -((1 - γ)⁻¹ * (∑ s, occupancy hM hγ0 hγ1 π' s₀ s * δ s +
          min (2 * ε) (ε ^ 2 / (2 * β)))) ≤
        stochValue M γ hM hγ0 hγ1 π' s₀ - stochValue M γ hM hγ0 hγ1 π s₀) := by
  set d := occupancy hM hγ0 hγ1 π' s₀ with hd
  have hd0 : ∀ s, 0 ≤ d s := fun s => occupancy_nonneg hM hγ0 hγ1 π' s₀ s
  have hd1 : ∑ s, d s = 1 := sum_occupancy hM hγ0 hγ1 π' s₀
  have hc : 0 < (1 - γ)⁻¹ := inv_pos.2 (by linarith)
  set G : S → ℝ := fun s => ∑ a, (π'.prob s a - π.prob s a) * stochQValue hM hγ0 hγ1 π s a
    with hG
  have hgain := gain_eq hM hγ0 hγ1 π π' s₀
  -- Lower bounds per state give lower bounds on the gain.
  have hlift : ∀ f : S → ℝ, (∀ s, f s ≤ G s) →
      (1 - γ)⁻¹ * ∑ s, d s * f s ≤
        stochValue M γ hM hγ0 hγ1 π' s₀ - stochValue M γ hM hγ0 hγ1 π s₀ := fun f hf => by
    rw [hgain]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hf s)
      (hd0 s)) hc.le
  -- The norm of the change, and the error term.
  set y : S → ℝ := fun s => ∑ a, |π'.prob s a - π.prob s a| with hy
  have hy0 : ∀ s, 0 ≤ y s := fun s => sum_nonneg fun a _ => abs_nonneg _
  have hy2 : ∀ s, y s ≤ 2 := fun s => by
    calc y s ≤ ∑ a, (π'.prob s a + π.prob s a) := sum_le_sum fun a _ => by
          rw [abs_le]
          constructor <;> linarith [π'.prob_nonneg s a, π.prob_nonneg s a]
      _ = 2 := by rw [sum_add_distrib, π'.sum_prob, π.sum_prob]; norm_num
  have hε0 : 0 ≤ ε := by
    obtain ⟨a, -⟩ : ∃ a, 0 < π.prob s₀ a := by
      by_contra h
      have h' : ∑ a, π.prob s₀ a ≤ 0 :=
        sum_nonpos fun a _ => le_of_not_gt fun ha => h ⟨a, ha⟩
      rw [π.sum_prob] at h'
      linarith
    exact (abs_nonneg _).trans (hε s₀ a)
  have herr : ∀ s, -(ε * y s) ≤
      ∑ a, (π'.prob s a - π.prob s a) * (stochQValue hM hγ0 hγ1 π s a - Q s a) := fun s => by
    have h : |∑ a, (π'.prob s a - π.prob s a) * (stochQValue hM hγ0 hγ1 π s a - Q s a)| ≤
        ε * y s := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      rw [hy, mul_sum]
      refine sum_le_sum fun a _ => ?_
      rw [abs_mul, mul_comm ε]
      exact mul_le_mul_of_nonneg_left (by rw [abs_sub_comm]; exact hε s a) (abs_nonneg _)
    exact (abs_le.1 h).1
  have hsplit : ∀ s, G s = ∑ a, (π'.prob s a - π.prob s a) * Q s a +
      ∑ a, (π'.prob s a - π.prob s a) * (stochQValue hM hγ0 hγ1 π s a - Q s a) := fun s => by
    rw [hG, ← sum_add_distrib]
    exact sum_congr rfl fun a _ => by ring
  -- The bound with both divergences, state by state.
  have hb : 0 < β → ∀ s, β * klRow (π' s) (π s) + β * klRow (π s) (tilted π Q β s) - δ s -
      ε * y s ≤ G s := fun hβ' s => by
    have h1 := sum_sub_mul_eq hβ'.ne' π Q s (π' s) (hac hβ' s)
    have hT : ∀ a, π.prob s a = 0 → (tilted π Q β s).weights a = 0 := fun a h =>
      (tilted_prob_eq_zero π Q β s a).2 h
    have h2 := hopt s (tilted π Q β s) hT
    have h3 := gap hβ'.ne' π Q s (tilted π Q β s) hT
    rw [klRow_self, mul_zero, sub_zero] at h3
    have h4 := gap hβ'.ne' π Q s (π' s) (hac hβ' s)
    have h5 := herr s
    rw [hsplit s]
    change ∑ a, ((π' s).weights a - π.prob s a) * Q s a + _ ≥ _
    change _ ≤ ∑ a, (π' s).weights a * Q s a - β * klRow (π' s) (π s) + δ s at h2
    linarith
  refine ⟨hlift _ fun s => ?_, fun hβ' => ⟨hlift _ fun s => ?_, ?_⟩⟩
  · -- The first bound, for every `β`.
    have h := hopt s (π s) fun a h => h
    rw [klRow_self, mul_zero, sub_zero] at h
    have h2 : ∑ a, (π'.prob s a - π.prob s a) * Q s a =
        ∑ a, π'.prob s a * Q s a - ∑ a, (π s).weights a * Q s a := by
      simp only [sub_mul, sum_sub_distrib]
      rfl
    have h3 := herr s
    have h4 : ε * y s ≤ ε * 2 := mul_le_mul_of_nonneg_left (hy2 s) hε0
    rw [hsplit s]
    linarith
  · -- The bound with both divergences, for `β > 0`.
    exact hb hβ' s
  · -- The quadratic bound.
    have hle : ∀ s, -δ s - min (2 * ε) (ε ^ 2 / (2 * β)) ≤ G s := fun s => by
      have h1 := hb hβ' s
      have hK1 := klRow_nonneg (π' s) (π s) (hac hβ' s)
      have hK2 := klRow_nonneg (π s) (tilted π Q β s) fun a h =>
        (tilted_prob_eq_zero π Q β s a).1 h
      have hP : y s ^ 2 ≤ 2 * klRow (π' s) (π s) := pinsker_row (π' s) (π s) (hac hβ' s)
      rcases min_cases (2 * ε) (ε ^ 2 / (2 * β)) with ⟨hm, -⟩ | ⟨hm, -⟩
      · rw [hm]
        have h4 : ε * y s ≤ ε * 2 := mul_le_mul_of_nonneg_left (hy2 s) hε0
        nlinarith [mul_nonneg hβ'.le hK1, mul_nonneg hβ'.le hK2]
      · rw [hm]
        have key : β * y s ^ 2 / 2 - ε * y s + ε ^ 2 / (2 * β) = β * (y s - ε / β) ^ 2 / 2 := by
          field_simp
          ring
        have h5 : 0 ≤ β * (y s - ε / β) ^ 2 / 2 := by positivity
        have h6 : β * y s ^ 2 / 2 ≤ β * klRow (π' s) (π s) := by nlinarith
        nlinarith [mul_nonneg hβ'.le hK2]
    have h := hlift _ hle
    have e : (1 - γ)⁻¹ * ∑ s, d s * (-δ s - min (2 * ε) (ε ^ 2 / (2 * β))) =
        -((1 - γ)⁻¹ * (∑ s, d s * δ s + min (2 * ε) (ε ^ 2 / (2 * β)))) := by
      simp only [mul_sub, mul_neg, sum_sub_distrib, sum_neg_distrib, ← sum_mul, hd1, one_mul]
      ring
    rw [← e]
    exact h

end Cslib.Algorithms.Lean.MarkovDecision.Simplex.KLRegularizedImprovement
