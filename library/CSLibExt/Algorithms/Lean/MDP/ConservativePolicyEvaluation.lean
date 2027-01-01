/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.MarkovRewardProcess

/-!
# Conservative policy evaluation with a χ² penalty

Consider a finite stochastic Markov decision process with discount `0 ≤ γ < 1`, real coefficient
`α`, positive state weights and a behaviour policy charging every action at every state.
Conservative Q-learning evaluates a policy `π` from data of a behaviour policy `β` by regressing `Q`
on a Bellman target while pushing down `∑ a, π(a | s) Q(s, a)` and pushing up `∑ a, β(a | s) Q(s,
a)`. With a squared loss weighted by `β`, one regression step has the closed-form minimizer `y(s,
a) - α (π(a | s) / β(a | s) - 1)` (`cqlLoss_le_iff`), and iterating it converges to the evaluation
of `π` for the reward `r - α χ²(π ‖ β)` (`tendsto_cql`), whose pessimism is exactly `α` times the
discounted χ²-divergence along the trajectories of `π`. Hence, for `α ≥ 0`, a policy whose
conservative value beats the value of `β` is better than `β` by at least that penalty
(`conservativeValue_safe`). The closed-form step, the limit of the iterates and its pessimism for
`α > 0` are in Kumar, Zhou, Tucker and Levine (see the references), in the exact tabular case; the
uniqueness, arbitrary positive state weights, the convergence from every start, the case of equality
and the safe improvement are derived here.

## Main results

* `cqlLoss_le_iff`: the unique minimizer of one regression step.
* `tendsto_cql`: convergence of the iterates and the exact value of their limit.
* `conservativeValue_safe`: the conservative value of `β` itself, and safe improvement.

## Implementation notes

Policies, the Markov reward process they induce and its value are `StochasticPolicy`,
`policyKernel`, `policyReward`, `mrpValue` and `stochValue`, and the convergence of the iterates
is the contraction of the evaluation operator of a Markov reward process
(`policyBellman_contracting` for the one-action process `mrpMDP`). The χ²-divergence
`χ²(s) = ∑ a, π(a | s)² / β(a | s) - 1` is a real number here; the library's `chiSquareDiv` is the
extended-nonnegative-real version on functions to `[0, ∞]`.

## References

* A. Kumar, A. Zhou, G. Tucker and S. Levine, *Conservative Q-Learning for Offline Reinforcement
  Learning*, Advances in Neural Information Processing Systems 33, 2020, arXiv:2006.04779v3, Theorem
  3.2, p. 4, Section 3.3 with Theorems 3.5 and 3.6, p. 6, and Appendix C, proof of Theorem 3.2, Eqs.
  (13) and (14), p. 18 (not read; unverified).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.ConservativePolicyEvaluation

open Finset Filter Topology Simplex StochasticPolicy

variable {S A : Type*} [Fintype A]

/-- **Real-valued chi-square expression, equal to the divergence for a full-support behaviour
policy.** Let $S$ be a set of
states and $\mathcal A$ a finite set of actions, and let $\pi$ and $\beta$ be stationary stochastic
policies. At a state $s$ the expression is $$\chi^2(s) = \sum_a \frac{\pi(a \mid s)^2}{\beta(a \mid
s)} - 1,$$ where a term with $\beta(a \mid s) = 0$ is read as $0$. If $\beta(a \mid s) > 0$ for
every $a$, it is $\sum_a (\pi(a \mid s) - \beta(a \mid s))^2 / \beta(a \mid s) \ge 0$.

Source: introduced here as notation; for a full-support behaviour policy, this quantity appears in
A. Kumar, A. Zhou, G. Tucker and S. Levine, *Conservative Q-Learning for Offline Reinforcement
Learning*, Advances in Neural Information Processing Systems 33, 2020, arXiv:2006.04779v3, Appendix
C, proof of Theorem 3.2, Eq. (14), p. 18 (not read; unverified). -/
noncomputable def chiSq (π β : StochasticPolicy S A) (s : S) : ℝ :=
  ∑ a, π.prob s a ^ 2 / β.prob s a - 1

/-- **Loss of one step of conservative Q-learning with exact expectations.** Let $S$ and $\mathcal
A$ be finite sets of states and actions, $\pi$ and $\beta$ stationary stochastic policies, $d : S
\to \mathbb{R}$ state weights, $\alpha$ a real number and $y : S \times \mathcal A \to \mathbb{R}$ a
target. The loss of $Q : S \times \mathcal A \to \mathbb{R}$ is $$\alpha \sum_s d(s) \Bigl( \sum_a
\pi(a \mid s) Q(s, a) - \sum_a \beta(a \mid s) Q(s, a) \Bigr) + \frac12 \sum_s d(s) \sum_a \beta(a
\mid s) (Q(s, a) - y(s, a))^2.$$

Source: A. Kumar, A. Zhou, G. Tucker and S. Levine, *Conservative Q-Learning for Offline
Reinforcement Learning*, Advances in Neural Information Processing Systems 33, 2020,
arXiv:2006.04779v3, Appendix C, proof of Theorem 3.2, Eq. (13), p. 18 (not read; unverified);
adapted: any state weights $d$ and any real $\alpha$. -/
noncomputable def cqlLoss [Fintype S] (π β : StochasticPolicy S A) (d : S → ℝ) (α : ℝ)
    (y Q : S → A → ℝ) : ℝ :=
  α * ∑ s, d s * (∑ a, π.prob s a * Q s a - ∑ a, β.prob s a * Q s a) +
    1 / 2 * ∑ s, d s * ∑ a, β.prob s a * (Q s a - y s a) ^ 2

/-- **Discounted value with a real chi-square adjustment.** Let a Markov decision process have
finite sets $S$ of states and $\mathcal A$ of actions, rewards $r(s, a)$, transition probabilities
$P(s' \mid s, a)$ and a discount $0 \le \gamma < 1$. Let $\pi$ and $\beta$ be stationary stochastic
policies and $\alpha$ a real number. The conservative value is the discounted value of $\pi$ for the
reward $\sum_a \pi(a \mid s) r(s, a) - \alpha \chi^2(s)$ at the state $s$, where $\chi^2(s) = \sum_a
\pi(a \mid s)^2 / \beta(a \mid s) - 1$ and a term with $\beta(a \mid s) = 0$ is read as $0$.

Source: introduced here as notation; for $\alpha > 0$ and a full-support behaviour policy, this
value is the limit in A. Kumar, A. Zhou, G. Tucker and S. Levine, *Conservative Q-Learning for
Offline Reinforcement Learning*, Advances in Neural Information Processing Systems 33, 2020,
arXiv:2006.04779v3, Appendix C, proof of Theorem 3.2, Eq. (14), p. 18 (not read; unverified). -/
noncomputable def conservativeValue [Fintype S] [DecidableEq S] (M : MDP S A ℝ) (γ : ℝ)
    (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (π β : StochasticPolicy S A) (α : ℝ) : S → ℝ :=
  mrpValue (policyKernel M π) (policyKernel_mem hM π) hγ0 hγ1
    fun s => policyReward M π s - α * chiSq π β s

variable {π β : StochasticPolicy S A}

-- The χ²-divergence as a `β`-weighted sum of squares.
private theorem chiSq_eq (hβ : ∀ s a, 0 < β.prob s a) (s : S) :
    chiSq π β s = ∑ a, β.prob s a * (π.prob s a / β.prob s a - 1) ^ 2 := by
  have h : ∀ a, β.prob s a * (π.prob s a / β.prob s a - 1) ^ 2 =
      π.prob s a ^ 2 / β.prob s a - 2 * π.prob s a + β.prob s a := fun a => by
    have := (hβ s a).ne'
    field_simp
    ring
  simp only [chiSq, h, sum_add_distrib, sum_sub_distrib, ← mul_sum, π.sum_prob, β.sum_prob]
  ring

-- The χ²-divergence is nonnegative.
private theorem chiSq_nonneg (hβ : ∀ s a, 0 < β.prob s a) (s : S) : 0 ≤ chiSq π β s := by
  rw [chiSq_eq hβ]
  exact sum_nonneg fun a _ => mul_nonneg (hβ s a).le (sq_nonneg _)

-- The χ²-divergence vanishes exactly where the two policies agree.
private theorem chiSq_eq_zero_iff (hβ : ∀ s a, 0 < β.prob s a) (s : S) :
    chiSq π β s = 0 ↔ ∀ a, π.prob s a = β.prob s a := by
  rw [chiSq_eq hβ, sum_eq_zero_iff_of_nonneg fun a _ => mul_nonneg (hβ s a).le (sq_nonneg _)]
  refine forall_congr' fun a => ?_
  have hb := (hβ s a).ne'
  simp only [mem_univ, true_implies, mul_eq_zero, hb, false_or, pow_eq_zero_iff two_ne_zero,
    ← div_eq_one_iff_eq hb]
  constructor <;> intro h <;> linarith

section Loss

variable [Fintype S]

-- Averaging the minimizer of a regression step under `π` gives the Bellman update of `π` for the
-- reward `r - α χ²`.
private theorem sum_prob_mul_step (M : MDP S A ℝ) (γ α : ℝ) (V : S → ℝ) (s : S) :
    ∑ a, π.prob s a * (qValue M γ V s a - α * (π.prob s a / β.prob s a - 1)) =
      (policyReward M π s - α * chiSq π β s) + γ * ∑ s', policyKernel M π s s' * V s' := by
  have h : ∑ a, π.prob s a * (π.prob s a / β.prob s a - 1) = chiSq π β s := by
    simp only [chiSq, mul_sub, mul_one, sum_sub_distrib, π.sum_prob]
    congr 1
    exact sum_congr rfl fun a _ => by ring
  have e : ∑ a, π.prob s a * (qValue M γ V s a - α * (π.prob s a / β.prob s a - 1)) =
      ∑ a, π.prob s a * qValue M γ V s a -
        α * ∑ a, π.prob s a * (π.prob s a / β.prob s a - 1) := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun a _ => by ring
  rw [e, h, sum_prob_mul_qValue]
  ring

-- Completing the square: the loss exceeds its value at the minimizer by a weighted square.
private theorem cqlLoss_eq (hβ : ∀ s a, 0 < β.prob s a) (d : S → ℝ) (α : ℝ) (y Q : S → A → ℝ) :
    cqlLoss π β d α y Q = cqlLoss π β d α y (fun s a => y s a - α * (π.prob s a / β.prob s a - 1))
      + 1 / 2 * ∑ s, d s * ∑ a, β.prob s a *
        (Q s a - (y s a - α * (π.prob s a / β.prob s a - 1))) ^ 2 := by
  simp only [cqlLoss, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun s _ => sum_congr rfl fun a _ => ?_
  have := (hβ s a).ne'
  field_simp
  ring

/-- **One step of conservative regression.** Let $S$ and $\mathcal A$ be finite sets of states
and actions, $\pi$ and $\beta$ stationary stochastic policies with $\beta(a \mid s) > 0$ for all
$(s, a)$, $d(s) > 0$ weights on the states and $\alpha$ a real number. For a target
$y : S \times \mathcal A \to \mathbb R$, let
$$L(Q) = \alpha \sum_s d(s) \Bigl(\sum_a \pi(a \mid s) Q(s, a)
  {} - \sum_a \beta(a \mid s) Q(s, a)\Bigr)
  {} + \tfrac12 \sum_s d(s) \sum_a \beta(a \mid s) \bigl(Q(s, a) - y(s, a)\bigr)^2 .$$
Then $Q^*(s, a) = y(s, a) - \alpha \bigl(\pi(a \mid s) / \beta(a \mid s) - 1\bigr)$ minimizes $L$,
and it is the only minimizer: $L(Q^*) \le L(Q)$ for every $Q$, with equality only for $Q = Q^*$.

Source: the minimizer $Q^*$ is the update of A. Kumar, A. Zhou, G. Tucker and S. Levine,
*Conservative Q-Learning for Offline Reinforcement Learning*, Advances in Neural Information
Processing Systems 33, 2020, arXiv:2006.04779v3, Appendix C, proof of Theorem 3.2, Eq. (13), p. 18
(not read; unverified). Derived here: the uniqueness of the minimizer, for arbitrary positive state
weights $d$ and a real $\alpha$, with its proof. -/
theorem cqlLoss_le_iff (hβ : ∀ s a, 0 < β.prob s a) {d : S → ℝ} (hd : ∀ s, 0 < d s) (α : ℝ)
    (y Q : S → A → ℝ) :
    cqlLoss π β d α y (fun s a => y s a - α * (π.prob s a / β.prob s a - 1)) ≤
        cqlLoss π β d α y Q ∧
      (cqlLoss π β d α y Q ≤ cqlLoss π β d α y
        (fun s a => y s a - α * (π.prob s a / β.prob s a - 1)) →
        Q = fun s a => y s a - α * (π.prob s a / β.prob s a - 1)) := by
  set Q' : S → A → ℝ := fun s a => y s a - α * (π.prob s a / β.prob s a - 1)
  have hterm : ∀ s a, 0 ≤ β.prob s a * (Q s a - Q' s a) ^ 2 := fun s a =>
    mul_nonneg (hβ s a).le (sq_nonneg _)
  have hsum : ∀ s, 0 ≤ d s * ∑ a, β.prob s a * (Q s a - Q' s a) ^ 2 := fun s =>
    mul_nonneg (hd s).le (sum_nonneg fun a _ => hterm s a)
  rw [cqlLoss_eq hβ d α y Q]
  refine ⟨le_add_of_nonneg_right (mul_nonneg (by norm_num) (sum_nonneg fun s _ => hsum s)),
    fun h => ?_⟩
  have h0 : ∑ s, d s * ∑ a, β.prob s a * (Q s a - Q' s a) ^ 2 = 0 :=
    le_antisymm (by linarith) (sum_nonneg fun s _ => hsum s)
  rw [sum_eq_zero_iff_of_nonneg fun s _ => hsum s] at h0
  funext s a
  have h1 := (mul_eq_zero.1 (h0 s (mem_univ s))).resolve_left (hd s).ne'
  rw [sum_eq_zero_iff_of_nonneg fun a _ => hterm s a] at h1
  have h2 := (mul_eq_zero.1 (h1 a (mem_univ a))).resolve_left (hβ s a).ne'
  exact eq_of_sub_eq_zero (pow_eq_zero_iff two_ne_zero |>.1 h2)

end Loss

variable [Fintype S] [DecidableEq S] {M : MDP S A ℝ} {γ : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
  (hγ1 : γ < 1)
include hM hγ0 hγ1

-- The conservative value is the value of `π` minus `α` times the discounted χ² penalty.
private theorem conservativeValue_eq (α : ℝ) :
    conservativeValue M γ hM hγ0 hγ1 π β α = stochValue M γ hM hγ0 hγ1 π -
      α • mrpValue (policyKernel M π) (policyKernel_mem hM π) hγ0 hγ1 (chiSq π β) := by
  rw [conservativeValue, stochValue, ← mrpValue_smul, ← mrpValue_sub]
  rfl

/-- **Conservative Q-learning evaluates a policy with a χ² penalty.** Let $S$ and $\mathcal A$ be
finite sets of states and actions, $r(s, a)$ rewards, $P(s' \mid s, a)$ transition probabilities,
$0 \le \gamma < 1$, $\pi$ and $\beta$ stationary stochastic policies with $\beta(a \mid s) > 0$
for all $(s, a)$, $d(s) > 0$ weights on the states and $\alpha$ a real number. Let
$\chi^2(s) = \sum_a \pi(a \mid s)^2 / \beta(a \mid s) - 1$, the χ²-divergence of $\pi(\cdot \mid s)$
from $\beta(\cdot \mid s)$. For a target $y$, let $L_y(Q)$ be the loss
$\alpha \sum_s d(s) \bigl(\sum_a \pi(a \mid s) Q(s, a) - \sum_a \beta(a \mid s) Q(s,
a)\bigr) + \frac12 \sum_s d(s) \sum_a \beta(a \mid s) (Q(s, a) - y(s, a))^2$. Let $(Q_k)$ be a
sequence in which each $Q_{k+1}$ minimizes $L_{y_k}$ for the target $y_k(s, a) = r(s, a) + \gamma
\sum_{s'} P(s' \mid s, a) V_k(s')$, with $V_k(s) = \sum_a \pi(a \mid s) Q_k(s, a)$. Write $V^\pi$
for the value of $\pi$, $\hat V$ for the value of $\pi$ for the reward $r(s, a) - \alpha \chi^2(s)$,
and $\Phi(s) = \mathbb E^\pi_s \sum_{t \ge 0} \gamma^t \chi^2(S_t)$ for the discounted penalty along
the trajectories of $\pi$ from $s$. Then:

1. $Q_k$ converges to $\hat Q(s, a) = r(s, a) + \gamma \sum_{s'} P(s' \mid s, a) \hat V(s') -
   \alpha (\pi(a \mid s) / \beta(a \mid s) - 1)$, whatever $Q_0$, and
   $\sum_a \pi(a \mid s) \hat Q(s, a) = \hat V(s)$;
2. $\hat V = V^\pi - \alpha \Phi$;
3. if $\alpha \ge 0$, then $\hat V \le V^\pi$;
4. $\hat V(s) = V^\pi(s)$ exactly when $\alpha = 0$ or $\pi(\cdot \mid s') = \beta(\cdot \mid s')$
   at every state $s'$ of positive discounted visitation
   $(1 - \gamma) \sum_{t \ge 0} \gamma^t \Pr^\pi_s(S_t = s')$ from $s$.

Source: items 1 to 3 are A. Kumar, A. Zhou, G. Tucker and S. Levine, *Conservative Q-Learning for
Offline Reinforcement Learning*, Advances in Neural Information Processing Systems 33, 2020,
arXiv:2006.04779v3, Appendix C, proof of Theorem 3.2, Eqs. (13) and (14), p. 18, and Theorem 3.2, p.
4 (not read; unverified), there in the exact tabular case and, in item 3, for $\alpha > 0$. Derived
here: the uniqueness of each step, arbitrary positive state weights $d$ and a real $\alpha$, the
convergence from every $Q_0$ and item 4, with their proofs. -/
theorem tendsto_cql (hβ : ∀ s a, 0 < β.prob s a) {d : S → ℝ} (hd : ∀ s, 0 < d s) (α : ℝ)
    (Q : ℕ → S → A → ℝ)
    (hQ : ∀ k Q', cqlLoss π β d α (qValue M γ fun s => ∑ a, π.prob s a * Q k s a) (Q (k + 1)) ≤
      cqlLoss π β d α (qValue M γ fun s => ∑ a, π.prob s a * Q k s a) Q') :
    Tendsto Q atTop (𝓝 fun s a => qValue M γ (conservativeValue M γ hM hγ0 hγ1 π β α) s a -
        α * (π.prob s a / β.prob s a - 1)) ∧
      (fun s => ∑ a, π.prob s a * (qValue M γ (conservativeValue M γ hM hγ0 hγ1 π β α) s a -
        α * (π.prob s a / β.prob s a - 1))) = conservativeValue M γ hM hγ0 hγ1 π β α ∧
      conservativeValue M γ hM hγ0 hγ1 π β α = stochValue M γ hM hγ0 hγ1 π -
        α • mrpValue (policyKernel M π) (policyKernel_mem hM π) hγ0 hγ1 (chiSq π β) ∧
      (0 ≤ α → conservativeValue M γ hM hγ0 hγ1 π β α ≤ stochValue M γ hM hγ0 hγ1 π) ∧
      ∀ s, conservativeValue M γ hM hγ0 hγ1 π β α s = stochValue M γ hM hγ0 hγ1 π s ↔
        α = 0 ∨ ∀ s', 0 < visitation (policyKernel_mem hM π) hγ0 hγ1 s s' →
          ∀ a, π.prob s' a = β.prob s' a := by
  set hPπ := policyKernel_mem hM π
  set c : S → ℝ := fun s => policyReward M π s - α * chiSq π β s
  set Vhat := conservativeValue M γ hM hγ0 hγ1 π β α
  set Φ := mrpValue (policyKernel M π) hPπ hγ0 hγ1 (chiSq π β)
  set F : (S → ℝ) → S → A → ℝ := fun V s a => qValue M γ V s a - α * (π.prob s a / β.prob s a - 1)
  set T := policyBellman (mrpMDP (policyKernel M π) c) γ fun _ => ()
  have hT : ∀ V s, ∑ a, π.prob s a * F V s a = T V s := fun V s => sum_prob_mul_step M γ α V s
  -- each step is the minimizer of item 1
  have hstep : ∀ k, Q (k + 1) = F fun s => ∑ a, π.prob s a * Q k s a := fun k =>
    (cqlLoss_le_iff hβ hd α _ (Q (k + 1))).2 (hQ k _)
  set V : ℕ → S → ℝ := fun k s => ∑ a, π.prob s a * Q k s a
  have hV : ∀ k, V k = T^[k] (V 0) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ← ih]
      funext s
      simp only [V]
      rw [hstep k]
      exact hT _ s
  have hlimV : Tendsto V atTop (𝓝 Vhat) :=
    ((policyBellman_contracting (mrpMDP_stochastic hPπ c) hγ0 hγ1 _).tendsto_iterate_fixedPoint
      (V 0)).congr fun k => (hV k).symm
  have hF : Continuous F := by
    refine continuous_pi fun s => continuous_pi fun a => ?_
    simp only [F, qValue]
    fun_prop
  have hfix : (fun s => ∑ a, π.prob s a * F Vhat s a) = Vhat := funext fun s => by
    rw [hT]
    exact (mrpValue_eq hPπ hγ0 hγ1 c s).symm
  have hΦ0 : 0 ≤ Φ := mrpValue_nonneg hPπ hγ0 hγ1 fun s => chiSq_nonneg hβ s
  have heq : Vhat = stochValue M γ hM hγ0 hγ1 π - α • Φ := conservativeValue_eq hM hγ0 hγ1 α
  refine ⟨(tendsto_add_atTop_iff_nat 1).1 ?_, hfix, heq, fun hα s => ?_, fun s => ?_⟩
  · simp_rw [hstep]
    exact (hF.tendsto Vhat).comp hlimV
  · rw [heq]
    simpa using mul_nonneg hα (hΦ0 s)
  · -- the penalty vanishes exactly when `π = β` where the chain started at `s` goes
    have hs : Vhat s = stochValue M γ hM hγ0 hγ1 π s - α * Φ s := congrFun heq s
    rw [hs, show ∀ x y : ℝ, x - y = x ↔ y = 0 from fun x y => by
      constructor <;> intro h <;> linarith, mul_eq_zero]
    refine or_congr Iff.rfl ?_
    have h1 : (1 - γ) ≠ 0 := by linarith
    rw [← mul_eq_zero_iff_left h1, ← sum_visitation_mul hPπ hγ0 hγ1,
      sum_eq_zero_iff_of_nonneg fun s' _ => mul_nonneg (visitation_nonneg hPπ hγ0 hγ1 s s')
        (chiSq_nonneg hβ s')]
    refine forall_congr' fun s' => ?_
    rw [← chiSq_eq_zero_iff hβ, mul_eq_zero]
    have := visitation_nonneg hPπ hγ0 hγ1 s s'
    constructor
    · rintro h hpos
      exact (h (mem_univ s')).resolve_left hpos.ne'
    · intro h _
      rcases this.lt_or_eq with hlt | heq0
      · exact Or.inr (h hlt)
      · exact Or.inl heq0.symm

/-- **Safe policy improvement from a conservative value.** Let $S$ and $\mathcal A$ be finite
sets of states and actions, $r(s, a)$ rewards, $P(s' \mid s, a)$ transition probabilities,
$0 \le \gamma < 1$, $\pi$ and $\beta$ stationary stochastic policies with
$\beta(a \mid s) > 0$ for all $(s, a)$, and $\alpha$ a real number. Let
$\chi^2(s) = \sum_a \pi(a \mid s)^2 / \beta(a \mid s) - 1$, let $\hat V$ be the value of $\pi$ for
the reward $r(s, a) - \alpha \chi^2(s)$, and let
$\Phi(s) = \mathbb E^\pi_s \sum_{t \ge 0} \gamma^t \chi^2(S_t)$. Write $V^\pi$ and $V^\beta$ for the
values of $\pi$ and $\beta$. Then:

1. for $\pi = \beta$, $\hat V = V^\beta$;
2. if $\alpha \ge 0$, then at every state $s$ with $\hat V(s) \ge V^\beta(s)$,
   $V^\pi(s) \ge V^\beta(s) + \alpha \Phi(s) \ge V^\beta(s)$.

Source: derived here. A related result on policy improvement with conservative Q-learning is in A.
Kumar, A. Zhou, G. Tucker and S. Levine, *Conservative Q-Learning for Offline Reinforcement
Learning*, Advances in Neural Information Processing Systems 33, 2020, arXiv:2006.04779v3, Section
3.3, Theorems 3.5 and 3.6, p. 6 (not read; unverified). -/
theorem conservativeValue_safe (hβ : ∀ s a, 0 < β.prob s a) (α : ℝ) :
    conservativeValue M γ hM hγ0 hγ1 β β α = stochValue M γ hM hγ0 hγ1 β ∧
      (0 ≤ α → ∀ s, stochValue M γ hM hγ0 hγ1 β s ≤ conservativeValue M γ hM hγ0 hγ1 π β α s →
        stochValue M γ hM hγ0 hγ1 β s + α *
          mrpValue (policyKernel M π) (policyKernel_mem hM π) hγ0 hγ1 (chiSq π β) s ≤
            stochValue M γ hM hγ0 hγ1 π s ∧
        stochValue M γ hM hγ0 hγ1 β s ≤ stochValue M γ hM hγ0 hγ1 β s + α *
          mrpValue (policyKernel M π) (policyKernel_mem hM π) hγ0 hγ1 (chiSq π β) s) := by
  refine ⟨?_, fun hα s hs => ⟨?_, ?_⟩⟩
  · have h0 : chiSq β β = fun _ => 0 := funext fun s => (chiSq_eq_zero_iff hβ s).2 fun _ => rfl
    have hz : mrpValue (policyKernel M β) (policyKernel_mem hM β) hγ0 hγ1 (fun _ => 0) = 0 := by
      rw [mrpValue_const]
      funext s
      simp
    rw [conservativeValue_eq hM hγ0 hγ1, h0, hz, smul_zero, sub_zero]
  · have : conservativeValue M γ hM hγ0 hγ1 π β α s = stochValue M γ hM hγ0 hγ1 π s - α *
        mrpValue (policyKernel M π) (policyKernel_mem hM π) hγ0 hγ1 (chiSq π β) s :=
      congrFun (conservativeValue_eq hM hγ0 hγ1 α) s
    linarith
  · exact le_add_of_nonneg_right
      (mul_nonneg hα (mrpValue_nonneg (policyKernel_mem hM π) hγ0 hγ1 (chiSq_nonneg hβ) s))

end Cslib.Algorithms.Lean.MarkovDecision.ConservativePolicyEvaluation
