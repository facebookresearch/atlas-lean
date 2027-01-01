/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.QBellman
public import CSLibExt.Algorithms.Lean.MDP.QBellmanFixedPoint
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import MathlibExt.Analysis.SpecialFunctions.SoftmaxLimits

/-!
# Errors in KL-regularized modified policy iteration

KL-regularized modified policy iteration multiplies the probabilities of the current policy by
`exp (q_k / λ)`, where `q_k` estimates the action values, and evaluates the new policy
approximately: `m` steps of a Bellman operator that subtracts the Kullback–Leibler divergence of
the new policy from the previous one, or an exact evaluation, followed by an error `ε_{k+1}`.

* `klRegularizedBellman`: the evaluation operator.
* `kl_modified_policy_iteration_loss_le`: from a positive initial policy, with at least one
  evaluation step or exact evaluation per update, the loss of the `K`-th policy for `K ≥ 1` is at
  most a constant over `K` plus a multiple of the average of the norms of the errors.
* `kl_modified_policy_iteration_average_error_insufficient`: with two or more evaluation steps,
  the loss need not vanish although the norm of the average of the errors tends to `0`.

## References

* [N. Vieillard, T. Kozuno, B. Scherrer, O. Pietquin, R. Munos and M. Geist, *Leverage the Average:
  an Analysis of KL Regularization in Reinforcement Learning*, Advances in Neural Information
  Processing Systems 33, 2020 (read: Sections 2 to 4 and the proof of Theorem
  1)][vieillard2020leverage].
* M. Geist, B. Scherrer and O. Pietquin, *A Theory of Regularized Markov Decision Processes*,
  International Conference on Machine Learning, 2019, Theorem 4 (not read; unverified).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision

open Finset Simplex

variable {S A : Type*}

/-- **KL-regularized Bellman operator of a policy update.** Let $M$ have finitely many states and
actions, rewards $r(s, a)$ and transition weights $P(s, a, s')$, let $\gamma$ and $\lambda$ be real
numbers and let $\pi'$ and $\pi$ be stochastic policies. The operator sends a function $f$ on
state–action pairs to $(s, a) \mapsto r(s, a)+\gamma \sum_{s'} P(s, a, s') \bigl(\sum_{a'} \pi'(a'
\mid s') f(s', a')-\lambda \sum_{a'} \pi'(a' \mid s') \log(\pi'(a' \mid s')/\pi(a' \mid s'))\bigr)$,
with $x/0=0$ and $\log 0=0$. When the transition rows are probability laws and $\pi'$ assigns
positive probability only where $\pi$ does, this is the Bellman operator of $\pi'$ with $\lambda$
times the Kullback–Leibler divergence of $\pi'$ from $\pi$ subtracted at the next state.

Source: [N. Vieillard, T. Kozuno, B. Scherrer, O. Pietquin, R. Munos and M. Geist, *Leverage the
Average: an Analysis of KL Regularization in Reinforcement Learning*, Advances in Neural Information
Processing Systems 33, 2020 (read: Section 3)][vieillard2020leverage], whose evaluation operator it
is, without the entropy term. -/
noncomputable def klRegularizedBellman [Fintype S] [Fintype A] (M : MDP S A ℝ) (γ lam : ℝ)
    (π' π : StochasticPolicy S A) (f : S × A → ℝ) : S × A → ℝ :=
  fun z => M.reward z.1 z.2 + γ * ∑ s', M.prob z.1 z.2 s' *
    (π'.expect f s' - lam * ∑ a', π'.prob s' a' * Real.log (π'.prob s' a' / π.prob s' a'))

/-! ### Averages and bounds -/

-- Averages under a policy lie between the bounds of the averaged function.
private lemma le_expect [Fintype A] (π : StochasticPolicy S A) {f : S × A → ℝ} {m : ℝ} {s : S}
    (h : ∀ a, m ≤ f (s, a)) : m ≤ π.expect f s :=
  (convex_Ici m).sum_mem (fun a _ => π.prob_nonneg s a) (π.sum_prob s) fun a _ => h a

private lemma expect_le [Fintype A] (π : StochasticPolicy S A) {f : S × A → ℝ} {m : ℝ} {s : S}
    (h : ∀ a, f (s, a) ≤ m) : π.expect f s ≤ m :=
  (convex_Iic m).sum_mem (fun a _ => π.prob_nonneg s a) (π.sum_prob s) fun a _ => h a

-- Averages under a stochastic transition row lie between the bounds of the averaged function.
private lemma le_sum_prob [Fintype S] {M : MDP S A ℝ} (hM : M.Stochastic) {g : S → ℝ} {m : ℝ}
    (h : ∀ s', m ≤ g s') (s : S) (a : A) : m ≤ ∑ s', M.prob s a s' * g s' :=
  (convex_Ici m).sum_mem (fun s' _ => hM.1 s a s') (hM.2 s a) fun s' _ => h s'

private lemma sum_prob_le [Fintype S] {M : MDP S A ℝ} (hM : M.Stochastic) {g : S → ℝ} {m : ℝ}
    (h : ∀ s', g s' ≤ m) (s : S) (a : A) : ∑ s', M.prob s a s' * g s' ≤ m :=
  (convex_Iic m).sum_mem (fun s' _ => hM.1 s a s') (hM.2 s a) fun s' _ => h s'

-- Averages under a stochastic transition row are monotone.
private lemma sum_prob_mono [Fintype S] {M : MDP S A ℝ} (hM : M.Stochastic) {g h : S → ℝ}
    (hgh : ∀ s', g s' ≤ h s') (s : S) (a : A) :
    ∑ s', M.prob s a s' * g s' ≤ ∑ s', M.prob s a s' * h s' :=
  Finset.sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left (hgh s') (hM.1 s a s')

-- Averages under a policy are linear.
private lemma expect_sub [Fintype A] (π : StochasticPolicy S A) (f g : S × A → ℝ) (s : S) :
    π.expect (f - g) s = π.expect f s - π.expect g s := by
  simp only [StochasticPolicy.expect, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private lemma expect_add [Fintype A] (π : StochasticPolicy S A) (f g : S × A → ℝ) (s : S) :
    π.expect (f + g) s = π.expect f s + π.expect g s := by
  simp only [StochasticPolicy.expect, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma expect_const_mul [Fintype A] (π : StochasticPolicy S A) (c : ℝ) (f : S × A → ℝ)
    (s : S) : π.expect (fun z => c * f z) s = c * π.expect f s := by
  simp only [StochasticPolicy.expect, Finset.mul_sum, mul_left_comm]

-- Transition averages are linear.
private lemma sum_prob_sub [Fintype S] (M : MDP S A ℝ) (g h : S → ℝ) (s : S) (a : A) :
    ∑ s', M.prob s a s' * (g s' - h s') =
      ∑ s', M.prob s a s' * g s' - ∑ s', M.prob s a s' * h s' := by
  simp only [mul_sub, Finset.sum_sub_distrib]

private lemma sum_prob_const_mul [Fintype S] (M : MDP S A ℝ) (c : ℝ) (g : S → ℝ) (s : S) (a : A) :
    ∑ s', M.prob s a s' * (c * g s') = c * ∑ s', M.prob s a s' * g s' := by
  simp only [Finset.mul_sum, mul_left_comm]

-- The difference of two values of the operator is the discounted average of the difference.
private lemma klRegularizedBellman_sub [Fintype S] [Fintype A] (M : MDP S A ℝ) (γ lam : ℝ)
    (π' π : StochasticPolicy S A) (f g : S × A → ℝ) (z : S × A) :
    klRegularizedBellman M γ lam π' π f z - klRegularizedBellman M γ lam π' π g z =
      γ * ∑ s', M.prob z.1 z.2 s' * π'.expect (f - g) s' := by
  simp only [klRegularizedBellman, expect_sub, sum_prob_sub]
  ring

-- A function bounded below by a discounted average of a function above its minimum, minus `B`,
-- is at least `-B / (1 - γ)`.
private lemma ge_of_ge_avg [Fintype S] [Finite A] {M : MDP S A ℝ} (hM : M.Stochastic) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {f : S × A → ℝ} {g : S → ℝ} {B : ℝ}
    (hg : ∀ m, (∀ z, m ≤ f z) → ∀ s, m ≤ g s)
    (h : ∀ z, γ * ∑ s', M.prob z.1 z.2 s' * g s' - B ≤ f z) : ∀ z, -B / (1 - γ) ≤ f z := by
  intro z
  have := Nonempty.intro z
  obtain ⟨z0, hz0⟩ := Finite.exists_min f
  refine le_trans ?_ (hz0 z)
  rw [div_le_iff₀ (by linarith)]
  nlinarith [le_sum_prob hM (hg _ hz0) z0.1 z0.2, h z0]

-- The same from above.
private lemma le_of_le_avg [Fintype S] [Finite A] {M : MDP S A ℝ} (hM : M.Stochastic) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {f : S × A → ℝ} {g : S → ℝ} {B : ℝ}
    (hg : ∀ m, (∀ z, f z ≤ m) → ∀ s, g s ≤ m)
    (h : ∀ z, f z ≤ γ * ∑ s', M.prob z.1 z.2 s' * g s' + B) : ∀ z, f z ≤ B / (1 - γ) := by
  intro z
  have := Nonempty.intro z
  obtain ⟨z0, hz0⟩ := Finite.exists_max f
  refine (hz0 z).trans ?_
  rw [le_div_iff₀ (by linarith)]
  nlinarith [sum_prob_le hM (hg _ hz0) z0.1 z0.2, h z0]

-- A value of a function is at most its maximum norm in absolute value.
private lemma abs_apply_le_norm [Fintype S] [Fintype A] (f : S × A → ℝ) (z : S × A) :
    |f z| ≤ ‖f‖ :=
  norm_le_pi_norm f z

-- Jensen's inequality for the exponential: for `λ > 0`, the average of `exp (f / λ)` under a
-- policy is positive, and the average of `f` is at most `λ` times its logarithm.
private lemma expect_le_mul_log [Fintype A] (π : StochasticPolicy S A) {lam : ℝ}
    (hlam : 0 < lam) (f : S × A → ℝ) (s : S) :
    0 < ∑ a, π.prob s a * Real.exp (f (s, a) / lam) ∧
      π.expect f s ≤ lam * Real.log (∑ a, π.prob s a * Real.exp (f (s, a) / lam)) := by
  have h : Real.exp (∑ a, π.prob s a * (f (s, a) / lam)) ≤ _ :=
    convexOn_exp.map_sum_le (fun a _ => π.prob_nonneg s a) (π.sum_prob s)
      (p := fun a => f (s, a) / lam) fun _ _ => Set.mem_univ _
  have hpos := (Real.exp_pos _).trans_le h
  refine ⟨hpos, ?_⟩
  rw [← div_le_iff₀' hlam]
  refine le_trans (le_of_eq ?_) ((Real.le_log_iff_exp_le hpos).2 h)
  simp only [StochasticPolicy.expect, Finset.sum_div, mul_div_assoc]

-- Gibbs' inequality: the Kullback–Leibler divergence of a policy from a policy that is positive at
-- the state is nonnegative.
private lemma kl_nonneg [Fintype A] (π' π : StochasticPolicy S A) (s : S)
    (hπ : ∀ a, 0 < π.prob s a) :
    0 ≤ ∑ a, π'.prob s a * Real.log (π'.prob s a / π.prob s a) :=
  (Real.sum_mul_log_div_nonneg_eq_zero_iff _ _ (π'.prob_nonneg s) (π.prob_nonneg s)
    (fun a h => absurd h (hπ a).ne') ((π'.sum_prob s).trans (π.sum_prob s).symm)).1

-- For stochastic transitions, `γ ≥ 0`, `λ > 0` and a positive previous policy, the operator is at
-- most the Bellman operator of the new policy, because the divergences are nonnegative.
private lemma klRegularizedBellman_le [Fintype S] [Fintype A] {M : MDP S A ℝ}
    (hM : M.Stochastic) {γ lam : ℝ} (hγ0 : 0 ≤ γ) (hlam : 0 < lam) (π' : StochasticPolicy S A)
    {π : StochasticPolicy S A} (hπ : ∀ s a, 0 < π.prob s a) (f : S × A → ℝ) (z : S × A) :
    klRegularizedBellman M γ lam π' π f z ≤
      M.reward z.1 z.2 + γ * ∑ s', M.prob z.1 z.2 s' * π'.expect f s' := by
  have := sum_prob_mono hM (fun s' => sub_le_self (π'.expect f s')
    (mul_nonneg hlam.le (kl_nonneg π' π s' (hπ s')))) z.1 z.2
  simp only [klRegularizedBellman]
  gcongr

-- Let `λ > 0`. If `π` is positive at a state and `π' = π exp ((f - c) / λ)` there, then the
-- average of `f` under `π'` minus `λ` times the divergence of `π'` from `π` is `c`.
private lemma expect_sub_kl_eq [Fintype A] {lam : ℝ} (hlam : 0 < lam) {π' π : StochasticPolicy S A}
    {f : S × A → ℝ} {s : S} {c : ℝ} (hπ : ∀ a, 0 < π.prob s a)
    (h : ∀ a, π'.prob s a = π.prob s a * Real.exp ((f (s, a) - c) / lam)) :
    π'.expect f s - lam * ∑ a, π'.prob s a * Real.log (π'.prob s a / π.prob s a) = c := by
  have hlog (a : A) : lam * Real.log (π'.prob s a / π.prob s a) = f (s, a) - c := by
    rw [h, mul_div_cancel_left₀ _ (hπ a).ne', Real.log_exp, mul_div_cancel₀ _ hlam.ne']
  simp only [StochasticPolicy.expect, Finset.mul_sum, mul_left_comm lam, hlog, mul_sub,
    Finset.sum_sub_distrib, ← Finset.sum_mul, π'.sum_prob, one_mul, sub_sub_cancel]

/-! ### The loss bound for every number of evaluation steps -/

-- For `λ > 0`, one update multiplies the policy by `exp ((q_k - l_k) / λ)`, where `l_k` is `λ`
-- times the logarithm of the normalizer.
private lemma policy_succ_eq [Fintype A] {lam : ℝ} (hlam : 0 < lam) (q : ℕ → S × A → ℝ)
    (π : ℕ → StochasticPolicy S A)
    (hπ : ∀ k s a, (π (k + 1)).prob s a = (π k).prob s a * Real.exp (q k (s, a) / lam) /
      ∑ a', (π k).prob s a' * Real.exp (q k (s, a') / lam)) (k : ℕ) (s : S) (a : A) :
    (π (k + 1)).prob s a = (π k).prob s a * Real.exp ((q k (s, a) -
      lam * Real.log (∑ a', (π k).prob s a' * Real.exp (q k (s, a') / lam))) / lam) := by
  rw [hπ, sub_div, mul_div_cancel_left₀ _ hlam.ne', Real.exp_sub,
    Real.exp_log (expect_le_mul_log (π k) hlam (q k) s).1, mul_div_assoc]

-- For `λ > 0`, the policies of a run from a positive policy are positive.
private lemma policy_pos [Fintype A] {lam : ℝ} (hlam : 0 < lam) (q : ℕ → S × A → ℝ)
    (π : ℕ → StochasticPolicy S A) (hπ0 : ∀ s a, 0 < (π 0).prob s a)
    (hπ : ∀ k s a, (π (k + 1)).prob s a = (π k).prob s a * Real.exp (q k (s, a) / lam) /
      ∑ a', (π k).prob s a' * Real.exp (q k (s, a') / lam)) :
    ∀ k s a, 0 < (π k).prob s a := by
  intro k
  induction k with
  | zero => exact hπ0
  | succ k ih =>
    intro s a
    rw [policy_succ_eq hlam q π hπ]
    exact mul_pos (ih s a) (Real.exp_pos _)

-- The estimates of the run are at most `max (‖q₀‖, ‖r‖ / (1 - γ))` plus the sum of the norms of
-- the errors so far: the operators map the functions below such a level into themselves, because
-- the divergences are nonnegative, and their fixed points are at most `‖r‖ / (1 - γ)`.
private lemma estimate_le [Fintype S] [Fintype A] {M : MDP S A ℝ}
    (hM : M.Stochastic) {γ lam : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hlam : 0 < lam)
    (q y ε : ℕ → S × A → ℝ) (π : ℕ → StochasticPolicy S A)
    (hπ0 : ∀ s a, 0 < (π 0).prob s a)
    (hπ : ∀ k s a, (π (k + 1)).prob s a = (π k).prob s a * Real.exp (q k (s, a) / lam) /
      ∑ a', (π k).prob s a' * Real.exp (q k (s, a') / lam))
    (hq : ∀ k, q (k + 1) = y k + ε (k + 1))
    (hy : ∀ k, (∃ m ≥ 1, y k = (klRegularizedBellman M γ lam (π (k + 1)) (π k))^[m] (q k)) ∨
      klRegularizedBellman M γ lam (π (k + 1)) (π k) (y k) = y k) (k : ℕ) (z : S × A) :
    q k z ≤ max ‖q 0‖ (‖Function.uncurry M.reward‖ / (1 - γ)) +
      ∑ j ∈ range k, ‖ε (j + 1)‖ := by
  have hpos := policy_pos hlam q π hπ0 hπ
  have h1γ : 0 < 1 - γ := by linarith
  set R := ‖Function.uncurry M.reward‖
  have hr : ∀ z : S × A, M.reward z.1 z.2 ≤ R := fun z =>
    le_of_abs_le (abs_apply_le_norm (Function.uncurry M.reward) z)
  have hT := fun k => klRegularizedBellman_le hM hγ0 hlam (π (k + 1)) (hpos k)
  induction k generalizing z with
  | zero => simpa using Or.inl (le_of_abs_le (abs_apply_le_norm (q 0) z))
  | succ k ih =>
    set Bk := max ‖q 0‖ (R / (1 - γ)) + ∑ j ∈ range k, ‖ε (j + 1)‖
    have hB : R / (1 - γ) ≤ Bk := (le_max_right _ _).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _))
    have hyk : ∀ z, y k z ≤ Bk := by
      rcases hy k with ⟨m, -, hym⟩ | hfix
      · -- the operator maps the functions below `Bk` into themselves
        rw [hym]
        clear hym
        induction m with
        | zero => exact ih
        | succ m ihm =>
          intro z
          rw [Function.iterate_succ_apply']
          have h1 := sum_prob_le hM (fun s' => expect_le (π (k + 1)) fun a => ihm (s', a)) z.1 z.2
          rw [div_le_iff₀ h1γ] at hB
          nlinarith [hT k ((klRegularizedBellman M γ lam (π (k + 1)) (π k))^[m] (q k)) z, hr z]
      · refine fun z => (le_of_le_avg hM hγ0 hγ1 (g := (π (k + 1)).expect (y k)) (B := R)
          (fun m hm s => expect_le _ fun a => hm (s, a)) (fun z => ?_) z).trans hB
        have := hT k (y k) z
        rw [hfix] at this
        linarith [hr z]
    rw [hq k, Pi.add_apply, Finset.sum_range_succ]
    linarith [hyk z, le_of_abs_le (abs_apply_le_norm (ε (k + 1)) z)]

-- The loss bound, with the optimal action values and the action values of the last policy given
-- by their fixed-point equations, and with any upper bound `QK` on the last estimate.
private theorem loss_le_core [Fintype S] [Fintype A] [Nonempty A] {M : MDP S A ℝ}
    (hM : M.Stochastic) {γ lam C β₀ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hlam : 0 < lam)
    (q y ε : ℕ → S × A → ℝ) (π : ℕ → StochasticPolicy S A)
    (hπ0 : ∀ s a, 0 < (π 0).prob s a)
    (hπ : ∀ k s a, (π (k + 1)).prob s a = (π k).prob s a * Real.exp (q k (s, a) / lam) /
      ∑ a', (π k).prob s a' * Real.exp (q k (s, a') / lam))
    (hq : ∀ k, q (k + 1) = y k + ε (k + 1))
    (hy : ∀ k, (∃ m ≥ 1, y k = (klRegularizedBellman M γ lam (π (k + 1)) (π k))^[m] (q k)) ∨
      klRegularizedBellman M γ lam (π (k + 1)) (π k) (y k) = y k)
    (qstar : S × A → ℝ)
    (hstar : ∀ z, qstar z = M.reward z.1 z.2 + γ * ∑ s', M.prob z.1 z.2 s' *
      Finset.univ.sup' Finset.univ_nonempty (fun b => qstar (s', b)))
    (hC : ∀ s, ∃ a, (∀ a', qstar (s, a') ≤ qstar (s, a)) ∧ Real.exp (-C) ≤ (π 0).prob s a)
    (hβ₀ : 0 ≤ β₀)
    (hβ₀' : ∀ z, q 0 z - klRegularizedBellman M γ lam (π 1) (π 0) (q 0) z ≤ β₀)
    {K : ℕ} (hK : 1 ≤ K) (qK : S × A → ℝ)
    (hqK : ∀ z, qK z = M.reward z.1 z.2 + γ * ∑ s', M.prob z.1 z.2 s' * (π K).expect qK s')
    (QK : ℝ) (hQK : ∀ z, q K z ≤ QK) (z : S × A) :
    0 ≤ qstar z - qK z ∧ qstar z - qK z ≤ (‖q 0‖ + QK + γ * lam * C +
      ‖∑ k ∈ range K, ε (k + 1)‖ + (β₀ + (1 + γ) * ∑ k ∈ range (K - 1), ‖ε (k + 1)‖) /
        (1 - γ)) / ((1 - γ) * K) := by
  have h1γ : 0 < 1 - γ := by linarith
  have hpos := policy_pos hlam q π hπ0 hπ
  -- the partial sums of the estimates and of `λ` times the logarithms of the normalizers; by `hpol`
  -- and as `π k` sums to `1`, `L k s` is `λ log (∑ a, π₀(a | s) exp (Sg k (s, a) / λ))`
  set l : ℕ → S → ℝ := fun k s =>
    lam * Real.log (∑ a, (π k).prob s a * Real.exp (q k (s, a) / lam)) with hl
  set Sg : ℕ → S × A → ℝ := fun k z => ∑ j ∈ range k, q j z with hSg
  set L : ℕ → S → ℝ := fun k s => ∑ j ∈ range k, l j s with hL
  have hsucc : ∀ k s a, (π (k + 1)).prob s a =
      (π k).prob s a * Real.exp ((q k (s, a) - l k s) / lam) := policy_succ_eq hlam q π hπ
  have hpol : ∀ k s a, (π k).prob s a =
      (π 0).prob s a * Real.exp ((Sg k (s, a) - L k s) / lam) := by
    intro k s a
    induction k with
    | zero => simp [hSg, hL]
    | succ k ih =>
      rw [hsucc, ih, mul_assoc, ← Real.exp_add]
      simp only [hSg, hL, Finset.sum_range_succ]
      congr 2
      ring
  -- the operator at the current estimate
  have hTq : ∀ k z, klRegularizedBellman M γ lam (π (k + 1)) (π k) (q k) z =
      M.reward z.1 z.2 + γ * ∑ s', M.prob z.1 z.2 s' * l k s' := by
    intro k z
    simp only [klRegularizedBellman, expect_sub_kl_eq hlam (hpos k _) (hsucc k _)]
  -- the coefficient `θ k` of each iteration: `γ ^ m` for `m` steps, `0` for exact evaluation
  have hθ : ∀ k, ∃ θ, 0 ≤ θ ∧ ∀ β, 0 ≤ β →
      (∀ z, -β ≤ klRegularizedBellman M γ lam (π (k + 1)) (π k) (q k) z - q k z) →
      (∀ z, -(θ * β) ≤ klRegularizedBellman M γ lam (π (k + 1)) (π k) (y k) z - y k z) ∧
        ∀ z, -(β * (γ - θ) / (1 - γ)) ≤
          y k z - klRegularizedBellman M γ lam (π (k + 1)) (π k) (q k) z := by
    intro k
    have hsub := klRegularizedBellman_sub M γ lam (π (k + 1)) (π k)
    set F := klRegularizedBellman M γ lam (π (k + 1)) (π k) with hF
    rcases hy k with ⟨m, hm1, hym⟩ | hfix
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm1
      refine ⟨γ ^ (n + 1), pow_nonneg hγ0 _, fun β hβ hb => ?_⟩
      have hit : ∀ j z, -(γ ^ j * β) ≤ F^[j + 1] (q k) z - F^[j] (q k) z := by
        intro j
        induction j with
        | zero => simpa using hb
        | succ j ih =>
          intro z
          simp only [Function.iterate_succ_apply'] at ih ⊢
          rw [hsub]
          have := le_sum_prob hM (fun s' => le_expect (π (k + 1))
            (f := F (F^[j] (q k)) - F^[j] (q k)) fun a => ih (s', a)) z.1 z.2
          have := mul_le_mul_of_nonneg_left this hγ0
          rw [pow_succ']
          linarith
      rw [hym]
      refine ⟨fun z => ?_, fun z => ?_⟩
      · rw [← Function.iterate_succ_apply' F]
        exact hit (n + 1) z
      · clear hym hm1
        induction n with
        | zero => simp [hF]
        | succ n ih =>
          have h3 : -(β * (γ - γ ^ (n + 1 + 1)) / (1 - γ)) =
              -(β * (γ - γ ^ (n + 1)) / (1 - γ)) - γ ^ (n + 1) * β := by
            field_simp
            ring
          linarith [hit (n + 1) z]
    · refine ⟨0, le_rfl, fun β hβ hb => ⟨fun z => by simp [show F (y k) = y k from hfix], ?_⟩⟩
      -- the error of exact evaluation solves a discounted equation
      have := ge_of_ge_avg hM hγ0 hγ1 (f := y k - F (q k)) (B := γ * β)
        (g := (π (k + 1)).expect (y k - F (q k))) (fun m hm s => le_expect _ fun a => hm (s, a))
        (fun z => ?_)
      · intro z
        rw [sub_zero, mul_comm β, ← neg_div]
        exact this z
      · have h0 := hsub (y k) (q k) z
        rw [show F (y k) = y k from hfix] at h0
        have h2 := sum_prob_mono hM (h := (π (k + 1)).expect (y k - q k))
          (g := fun s' => (π (k + 1)).expect (y k - F (q k)) s' - β) (fun s' => by
            have := le_expect (π (k + 1)) (f := F (q k) - q k) fun a => hb (s', a)
            rw [expect_sub] at this ⊢
            rw [expect_sub]
            linarith) z.1 z.2
        rw [sum_prob_sub, ← Finset.sum_mul, hM.2, one_mul] at h2
        rw [Pi.sub_apply, h0]
        nlinarith
  choose θ hθ0 hθb using hθ
  -- the bounds `β k` on the Bellman residuals
  obtain ⟨β, hβ0, hβs⟩ : ∃ β : ℕ → ℝ, β 0 = β₀ ∧
      ∀ k, β (k + 1) = θ k * β k + (1 + γ) * ‖ε (k + 1)‖ :=
    ⟨fun k => Nat.rec β₀ (fun j b => θ j * b + (1 + γ) * ‖ε (j + 1)‖) k, rfl, fun _ => rfl⟩
  have hβnn : ∀ k, 0 ≤ β k := by
    intro k
    induction k with
    | zero => exact hβ0 ▸ hβ₀
    | succ k ih =>
      have := hθ0 k
      rw [hβs]
      positivity
  have hb : ∀ k z, -β k ≤ klRegularizedBellman M γ lam (π (k + 1)) (π k) (q k) z - q k z := by
    intro k
    induction k with
    | zero => intro z; linarith [hβ₀' z]
    | succ k ih =>
      intro z
      -- Jensen's inequality bounds the average of the new estimate under its policy
      have hP := sum_prob_mono hM (h := l (k + 1))
        (g := fun s' => (π (k + 1)).expect (y k) s' - ‖ε (k + 1)‖) (fun s' => by
          have h1 := (expect_le_mul_log (π (k + 1)) hlam (q (k + 1)) s').2
          have h2 := le_expect (π (k + 1)) (f := ε (k + 1)) (s := s') fun a =>
            neg_le_of_abs_le (abs_apply_le_norm (ε (k + 1)) (s', a))
          rw [hq k, expect_add] at h1
          simp only [hl, hq k]
          linarith) z.1 z.2
      rw [sum_prob_sub, ← Finset.sum_mul, hM.2, one_mul] at hP
      rw [hTq (k + 1) z, hq k, Pi.add_apply, hβs]
      nlinarith [(hθb k (β k) (hβnn k) ih).1 z, mul_le_mul_of_nonneg_left hP hγ0,
        klRegularizedBellman_le hM hγ0 hlam (π (k + 1)) (hpos k) (y k) z,
        le_of_abs_le (abs_apply_le_norm (ε (k + 1)) z)]
  -- the sum of the residual bounds telescopes
  have htel : ∑ k ∈ range K, β k - ∑ k ∈ range K, β k * θ k ≤
      β₀ + (1 + γ) * ∑ k ∈ range (K - 1), ‖ε (k + 1)‖ := by
    obtain ⟨K', rfl⟩ := Nat.exists_eq_add_of_le' hK
    rw [Finset.sum_range_succ', Finset.sum_range_succ (fun k => β k * θ k), Nat.add_sub_cancel]
    simp only [hβs, Finset.sum_add_distrib, ← Finset.mul_sum, hβ0, mul_comm (θ _)]
    linarith [mul_nonneg (hβnn K') (hθ0 K')]
  -- the partial sums of the estimates as discounted averages of `L`
  have hsumS : ∀ n z, Sg n z = n * M.reward z.1 z.2 + γ * ∑ s', M.prob z.1 z.2 s' * L n s' -
      ∑ k ∈ range n, (klRegularizedBellman M γ lam (π (k + 1)) (π k) (q k) z - q k z) := by
    intro n z
    induction n with
    | zero => simp [hSg, hL]
    | succ n ih =>
      simp only [hSg, hL, hTq, Finset.sum_range_succ, mul_add, Finset.sum_add_distrib] at ih ⊢
      push_cast
      linarith
  -- the Bellman residuals in terms of the evaluation errors
  have hsumb : ∀ n z, ∑ k ∈ range n,
      (klRegularizedBellman M γ lam (π (k + 1)) (π k) (q k) z - q k z) =
      q n z - q 0 z - (∑ k ∈ range n, ε (k + 1)) z - ∑ k ∈ range n,
        (y k z - klRegularizedBellman M γ lam (π (k + 1)) (π k) (q k) z) := by
    intro n z
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [Finset.sum_range_succ, ih, hq n, Pi.add_apply]
      ring
  -- bounds on `L K` from both sides
  choose astar hastar hπa using hC
  have hLlow : ∀ s, Sg K (s, astar s) - lam * C ≤ L K s := by
    intro s
    have h : Real.exp (-C + (Sg K (s, astar s) - L K s) / lam) ≤ 1 := by
      rw [Real.exp_add]
      calc _ ≤ (π 0).prob s (astar s) * Real.exp ((Sg K (s, astar s) - L K s) / lam) := by
            gcongr
            exact hπa s
        _ = (π K).prob s (astar s) := (hpol K s _).symm
        _ ≤ ∑ a, (π K).prob s a :=
            Finset.single_le_sum (fun a _ => (hpos K s a).le) (Finset.mem_univ _)
        _ = 1 := (π K).sum_prob s
    have h' : (Sg K (s, astar s) - L K s) / lam ≤ C := by linarith [Real.exp_le_one_iff.1 h]
    rw [div_le_iff₀ hlam] at h'
    linarith
  have hLup : ∀ s, L K s ≤ (π K).expect (Sg K) s := fun s => by
    linarith [expect_sub_kl_eq hlam (hπ0 s) (hpol K s),
      mul_nonneg hlam.le (kl_nonneg (π K) (π 0) s (hπ0 s))]
  -- the optimal action values through the chosen optimal actions
  have hstar' : ∀ z, qstar z = M.reward z.1 z.2 +
      γ * ∑ s', M.prob z.1 z.2 s' * qstar (s', astar s') := fun z => by
    have hsup : ∀ s', Finset.univ.sup' Finset.univ_nonempty (fun b => qstar (s', b)) =
        qstar (s', astar s') := fun s' =>
      le_antisymm (Finset.sup'_le _ _ fun b _ => hastar s' b)
        (Finset.le_sup' (fun b => qstar (s', b)) (Finset.mem_univ _))
    rw [hstar z]
    simp only [hsup]
  -- the last policy is not better than the optimal values
  have hlow0 : 0 ≤ qstar z - qK z := by
    have key := ge_of_ge_avg hM hγ0 hγ1 (f := qstar - qK) (g := (π K).expect (qstar - qK)) (B := 0)
      (fun m hm s => le_expect _ fun a => hm (s, a)) (fun z => by
        have h2 := sum_prob_mono hM (g := (π K).expect (qstar - qK))
          (h := fun s' => qstar (s', astar s') - (π K).expect qK s') (fun s' => by
            rw [expect_sub]
            linarith [expect_le (π K) (f := qstar) fun a => hastar s' a]) z.1 z.2
        rw [sum_prob_sub] at h2
        rw [Pi.sub_apply, hstar' z, hqK z]
        nlinarith) z
    simpa using key
  -- lower bound on the sum of the first `K + 1` estimates
  set Eg : S × A → ℝ := ∑ k ∈ range K, ε (k + 1) with hEg
  set SX : ℝ := ∑ k ∈ range K, β k * (γ - θ k) / (1 - γ) with hSX
  set Sβ : ℝ := ∑ k ∈ range K, β k with hSβ
  have hD1 : -(‖q 0‖ + γ * QK + γ * lam * C + ‖Eg‖ + SX) / (1 - γ) ≤
      Sg K z + q K z - K * qstar z := by
    refine ge_of_ge_avg hM hγ0 hγ1 (f := fun z => Sg K z + q K z - K * qstar z)
      (g := fun s' => Sg K (s', astar s') + q K (s', astar s') - K * qstar (s', astar s'))
      (fun m hm s => hm _) (fun z => ?_) z
    have hX : -SX ≤ ∑ k ∈ range K,
        (y k z - klRegularizedBellman M γ lam (π (k + 1)) (π k) (q k) z) := by
      rw [hSX, ← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun k _ => (hθb k (β k) (hβnn k) (hb k)).2 z
    have hP := sum_prob_mono hM (h := fun s' => L K s' - K * qstar (s', astar s'))
      (g := fun s' => Sg K (s', astar s') + q K (s', astar s') - K * qstar (s', astar s') -
        (QK + lam * C)) (fun s' => by linarith [hLlow s', hQK (s', astar s')]) z.1 z.2
    rw [sum_prob_sub _ _ (fun _ => QK + lam * C), sum_prob_sub _ (L K), sum_prob_const_mul,
      ← Finset.sum_mul, hM.2, one_mul] at hP
    rw [hsumS K z, hsumb K z, hstar' z]
    nlinarith [mul_le_mul_of_nonneg_left hP hγ0, neg_le_of_abs_le (abs_apply_le_norm (q 0) z),
      neg_le_of_abs_le (abs_apply_le_norm Eg z)]
  -- upper bound on the sum of the first `K` estimates
  have hU1 : Sg K z - K * qK z ≤ Sβ / (1 - γ) := by
    refine le_of_le_avg hM hγ0 hγ1 (f := Sg K - fun z => K * qK z)
      (g := (π K).expect (Sg K - fun z => K * qK z))
      (fun m hm s => expect_le _ fun a => hm (s, a)) (fun z => ?_) z
    have hbsum : -Sβ ≤ ∑ k ∈ range K,
        (klRegularizedBellman M γ lam (π (k + 1)) (π k) (q k) z - q k z) := by
      rw [hSβ, ← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun k _ => hb k z
    simp only [expect_sub, expect_const_mul, sum_prob_sub, sum_prob_const_mul, Pi.sub_apply]
    rw [hsumS K z, hqK z]
    nlinarith [mul_le_mul_of_nonneg_left (sum_prob_mono hM hLup z.1 z.2) hγ0]
  -- the final bound
  refine ⟨hlow0, ?_⟩
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have e3 : SX + Sβ = (Sβ - ∑ k ∈ range K, β k * θ k) / (1 - γ) := by
    rw [eq_div_iff h1γ.ne', hSX, ← Finset.sum_div, add_mul, div_mul_cancel₀ _ h1γ.ne']
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring
  rw [div_le_iff₀ h1γ] at hD1
  rw [le_div_iff₀ h1γ] at hU1
  rw [le_div_iff₀ (by positivity)]
  calc (qstar z - qK z) * ((1 - γ) * K) ≤
      ‖q 0‖ + QK + γ * lam * C + ‖Eg‖ + (SX + Sβ) := by nlinarith [hQK z]
    _ ≤ _ := by
      rw [e3]
      gcongr

/-- **Last-policy loss bound for KL-regularized modified policy iteration from a positive policy,
with at least one evaluation step or exact evaluation per update.** Let $M$ be a Markov decision
process with finitely many states, a nonempty finite set of actions, rewards $r(s, a)$ and
transition probabilities $P(s, a, s')$, let $0 \le \gamma < 1$ and $\lambda > 0$. Start from a
function $q_0$ on state–action pairs and a policy $\pi_0$ with positive probabilities. At iteration
$k$, let $\pi_{k+1}(a \mid s) \propto \pi_k(a \mid s) \exp(q_k(s, a)/\lambda)$, let $T_k$ send $f$
to $r + \gamma P\bigl(\sum_{a'} \pi_{k+1}(a' \mid \cdot) f(\cdot, a') - \lambda
\operatorname{KL}(\pi_{k+1} \| \pi_k)\bigr)$, and let $q_{k+1} = y_k + \varepsilon_{k+1}$, where
$y_k$ is either $T_k^m q_k$ for some $m \ge 1$ (which may depend on $k$) or a fixed point of $T_k$.
Let $q^*$ be the optimal action values and $q^{\pi_K}$ the action values of $\pi_K$. Suppose that
every state has an optimal action $a$ with $\pi_0(a \mid s) \ge e^{-C}$, and that $q_0 - T_0 q_0 \le
\beta_0$ with $\beta_0 \ge 0$. With $\|\cdot\|$ the maximum absolute value over the state–action
pairs, for every $K \ge 1$, $$0 \le q^* - q^{\pi_K} \le \frac{\|q_0\| + Q + \gamma\lambda C +
\bigl\|\sum_{j=1}^K \varepsilon_j\bigr\| + \bigl(\beta_0 + (1+\gamma)\sum_{j=1}^{K-1}
\|\varepsilon_j\|\bigr)/(1-\gamma)}{(1-\gamma) K}$$ both for $Q = \|q_K\|$ and for $Q =
\max\bigl(\|q_0\|, \|r\|/(1-\gamma)\bigr) + \sum_{j=1}^K \|\varepsilon_j\|$. As $\|\sum_j
\varepsilon_j\| \le \sum_j \|\varepsilon_j\|$, the bound with the second $Q$ is at most a constant
over $K$ plus $\frac{3 - \gamma}{(1 - \gamma)^2}$ times the average $\frac1K \sum_{j=1}^K
\|\varepsilon_j\|$.

Source: [N. Vieillard, T. Kozuno, B. Scherrer, O. Pietquin, R. Munos and M. Geist, *Leverage the
Average: an Analysis of KL Regularization in Reinforcement Learning*, Advances in Neural Information
Processing Systems 33, 2020 (read: Sections 2 to 4 and the proof of Theorem
1)][vieillard2020leverage], which defines this scheme, proves for one evaluation step a bound that
depends on the errors only through their average, and leaves more evaluation steps open. Two steps
of the proof are those of its proof of Theorem 1: the regularized average of $q_k$ under $\pi_{k+1}$
is a difference of two successive values of $\lambda \log \sum_a \pi_0(a \mid s) \exp(\sum_{j<k}
q_j(s, a)/\lambda)$, and the sum of the estimates telescopes. For any number of evaluation steps, a
bound on the sum of the losses of the iterates through the norms of the errors is M. Geist, B.
Scherrer and O. Pietquin, *A Theory of Regularized Markov Decision Processes*, International
Conference on Machine Learning, 2019, Theorem 4 (not read; unverified). Derived here: the bound on
the loss of the last policy for any number of steps and for exact evaluation, the bounds of the
residuals $T_k q_k - q_k$, the average of the norms of the errors, the bound of $q_K$, and the
proofs. -/
theorem kl_modified_policy_iteration_loss_le [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    {M : MDP S A ℝ} (hM : M.Stochastic) {γ lam C β₀ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hlam : 0 < lam) (q y ε : ℕ → S × A → ℝ) (π : ℕ → StochasticPolicy S A)
    (hπ0 : ∀ s a, 0 < (π 0).prob s a)
    (hπ : ∀ k s a, (π (k + 1)).prob s a = (π k).prob s a * Real.exp (q k (s, a) / lam) /
      ∑ a', (π k).prob s a' * Real.exp (q k (s, a') / lam))
    (hq : ∀ k, q (k + 1) = y k + ε (k + 1))
    (hy : ∀ k, (∃ m ≥ 1, y k = (klRegularizedBellman M γ lam (π (k + 1)) (π k))^[m] (q k)) ∨
      klRegularizedBellman M γ lam (π (k + 1)) (π k) (y k) = y k)
    (hC : ∀ s, ∃ a, (∀ a', optimalQ M γ hM hγ0 hγ1 (s, a') ≤ optimalQ M γ hM hγ0 hγ1 (s, a)) ∧
      Real.exp (-C) ≤ (π 0).prob s a)
    (hβ₀ : 0 ≤ β₀)
    (hβ₀' : ∀ z, q 0 z - klRegularizedBellman M γ lam (π 1) (π 0) (q 0) z ≤ β₀)
    {K : ℕ} (hK : 1 ≤ K) (s : S) (a : A) :
    0 ≤ optimalQ M γ hM hγ0 hγ1 (s, a) - stochQValue hM hγ0 hγ1 (π K) s a ∧
      optimalQ M γ hM hγ0 hγ1 (s, a) - stochQValue hM hγ0 hγ1 (π K) s a ≤
        (‖q 0‖ + ‖q K‖ + γ * lam * C + ‖∑ k ∈ range K, ε (k + 1)‖ +
          (β₀ + (1 + γ) * ∑ k ∈ range (K - 1), ‖ε (k + 1)‖) / (1 - γ)) / ((1 - γ) * K) ∧
      optimalQ M γ hM hγ0 hγ1 (s, a) - stochQValue hM hγ0 hγ1 (π K) s a ≤
        (‖q 0‖ + (max ‖q 0‖ (‖Function.uncurry M.reward‖ / (1 - γ)) +
          ∑ k ∈ range K, ‖ε (k + 1)‖) + γ * lam * C + ‖∑ k ∈ range K, ε (k + 1)‖ +
          (β₀ + (1 + γ) * ∑ k ∈ range (K - 1), ‖ε (k + 1)‖) / (1 - γ)) / ((1 - γ) * K) := by
  have hstar : ∀ z, optimalQ M γ hM hγ0 hγ1 z = M.reward z.1 z.2 + γ * ∑ s', M.prob z.1 z.2 s' *
      Finset.univ.sup' Finset.univ_nonempty (fun b => optimalQ M γ hM hγ0 hγ1 (s', b)) := by
    rintro ⟨s, a⟩
    conv_lhs => rw [← qBellman_optimalQ hM hγ0 hγ1]
    exact qBellman_apply M γ _ s a
  have hqK : ∀ z, Function.uncurry (stochQValue hM hγ0 hγ1 (π K)) z = M.reward z.1 z.2 +
      γ * ∑ s', M.prob z.1 z.2 s' *
        (π K).expect (Function.uncurry (stochQValue hM hγ0 hγ1 (π K))) s' := by
    rintro ⟨s, a⟩
    have hfix := (stochQBellman_eq_self_iff hM hγ0 hγ1 (π K) _).2 rfl
    conv_lhs => rw [← hfix]
    rw [stochQBellman_apply]
    rfl
  have hnormK : ∀ z, q K z ≤ ‖q K‖ := fun z => by
    have h := norm_le_pi_norm (q K) z
    rw [Real.norm_eq_abs] at h
    exact (abs_le.mp h).2
  obtain ⟨h0, h1⟩ :=
    loss_le_core hM hγ0 hγ1 hlam q y ε π hπ0 hπ hq hy _ hstar hC hβ₀ hβ₀' hK _ hqK _ hnormK (s, a)
  obtain ⟨-, h2⟩ := loss_le_core hM hγ0 hγ1 hlam q y ε π hπ0 hπ hq hy _ hstar hC hβ₀ hβ₀' hK _ hqK
    _ (estimate_le hM hγ0 hγ1 hlam q y ε π hπ0 hπ hq hy K) (s, a)
  exact ⟨h0, h1, h2⟩

/-! ### With two or more evaluation steps the average error is not enough -/

-- The successor states of the example: `0 → 1`, then `1 → 2` under action `0` and `1 → 3` under
-- action `1`, then `2 → 3`, and `3` is absorbing.
private def exampleNext (i : Fin 4) (b : Fin 2) : Fin 4 :=
  if i = 0 then 1 else if i = 1 ∧ b = 0 then 2 else 3

-- The rewards of the example: `c - δ` for action `1` at state `1`, `c / γ` at state `2`, and `0`
-- elsewhere.
private noncomputable def exampleReward (c γ δ : ℝ) (i : Fin 4) (b : Fin 2) : ℝ :=
  if i = 1 ∧ b = 1 then c - δ else if i = 2 then c / γ else 0

-- The example process, with deterministic transitions.
private noncomputable def exampleMDP (c γ δ : ℝ) : MDP (Fin 4) (Fin 2) ℝ where
  reward := exampleReward c γ δ
  prob i b j := if j = exampleNext i b then 1 else 0

-- The errors of the example: `c` at odd iterations and `-c` at even ones, at the pair `(2, 0)`.
private noncomputable def exampleError (c : ℝ) (j : ℕ) (z : Fin 4 × Fin 2) : ℝ :=
  if z = (2, 0) then (-1) ^ (j + 1) * c else 0

-- The example process is stochastic.
private lemma exampleMDP_stochastic (c γ δ : ℝ) : (exampleMDP c γ δ).Stochastic :=
  ⟨fun i b j => by simp only [exampleMDP]; split_ifs <;> norm_num,
    fun i b => by simp [exampleMDP]⟩

-- Averages under a transition of the example are values at the successor state.
private lemma sum_exampleMDP (c γ δ : ℝ) (g : Fin 4 → ℝ) (i : Fin 4) (b : Fin 2) :
    ∑ j, (exampleMDP c γ δ).prob i b j * g j = g (exampleNext i b) := by
  simp [exampleMDP]

-- The operator of the example at a pair.
private lemma example_T (c γ δ lam : ℝ) (π' π : StochasticPolicy (Fin 4) (Fin 2))
    (f : Fin 4 × Fin 2 → ℝ) (i : Fin 4) (b : Fin 2) :
    klRegularizedBellman (exampleMDP c γ δ) γ lam π' π f (i, b) = exampleReward c γ δ i b +
      γ * (π'.expect f (exampleNext i b) - lam * ∑ b', π'.prob (exampleNext i b) b' *
        Real.log (π'.prob (exampleNext i b) b' / π.prob (exampleNext i b) b')) := by
  simp only [klRegularizedBellman, sum_exampleMDP]
  rfl

-- The two Kullback–Leibler divergences between the laws `(p, 1 - p)` and `(1/2, 1/2)` add up to
-- `(p - 1/2) c / λ` when `p = 1 / (1 + exp (-c / λ))`.
private lemma kl_two_sum {c lam p : ℝ}
    (hp : p = 1 / (1 + Real.exp (-c / lam))) :
    p * Real.log (p / (1 / 2)) + (1 - p) * Real.log ((1 - p) / (1 / 2)) +
      (1 / 2 * Real.log ((1 / 2) / p) + 1 / 2 * Real.log ((1 / 2) / (1 - p))) =
        (p - 1 / 2) * (c / lam) := by
  set e := Real.exp (-c / lam) with he
  have he0 : 0 < e := Real.exp_pos _
  have hp0 : 0 < p := by rw [hp]; positivity
  have hq : 1 - p = p * e := by rw [hp]; field_simp; ring
  have hq0 : 0 < 1 - p := by rw [hq]; positivity
  have hl : Real.log (1 - p) = Real.log p - c / lam := by
    rw [hq, Real.log_mul hp0.ne' he0.ne', he, Real.log_exp]
    ring
  rw [Real.log_div hp0.ne' (by norm_num), Real.log_div hq0.ne' (by norm_num),
    Real.log_div (by norm_num) hp0.ne', Real.log_div (by norm_num) hq0.ne', hl]
  ring

-- The maximum over two actions.
private lemma sup'_fin_two (f : Fin 2 → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty f = max (f 0) (f 1) :=
  le_antisymm (Finset.sup'_le _ _ fun b _ => by fin_cases b <;> simp)
    (max_le (Finset.le_sup' f (Finset.mem_univ 0)) (Finset.le_sup' f (Finset.mem_univ 1)))

-- For `γ < 1`, numbers that all equal `γ` times their average under a policy at a state vanish.
private lemma eq_zero_of_eq_mul_sum {s : S} [Fintype A] {γ : ℝ} (hγ1 : γ < 1)
    (π : StochasticPolicy S A) {v : A → ℝ} (h : ∀ b, v b = γ * ∑ b', π.prob s b' * v b') :
    ∀ b, v b = 0 := by
  generalize hu : ∑ b', π.prob s b' * v b' = u at h
  simp only [h, ← Finset.sum_mul, π.sum_prob, one_mul] at hu ⊢
  intro b
  nlinarith

-- One iteration of a run on the example with at least two evaluation steps: if the estimate
-- vanishes at the absorbing state and the policy does not move there, the evaluation gives `0`
-- there, `c / γ` at state `2`, `c - δ` for action `1` at state `1`, and `c` minus the discounted
-- divergence at state `2` for action `0` at state `1`.
private lemma example_step {c γ δ lam : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (π' π : StochasticPolicy (Fin 4) (Fin 2)) (qk yk : Fin 4 × Fin 2 → ℝ)
    (hπ3 : ∀ b, π'.prob 3 b = π.prob 3 b) (hq3 : ∀ b, qk (3, b) = 0)
    (hy : (∃ m ≥ 2, yk = (klRegularizedBellman (exampleMDP c γ δ) γ lam π' π)^[m] qk) ∨
      klRegularizedBellman (exampleMDP c γ δ) γ lam π' π yk = yk) :
    (∀ b, yk (3, b) = 0) ∧ (∀ b, yk (2, b) = c / γ) ∧ yk (1, 1) = c - δ ∧
      yk (1, 0) = c - γ * lam * ∑ b, π'.prob 2 b * Real.log (π'.prob 2 b / π.prob 2 b) := by
  have hkl3 : ∑ b, π'.prob 3 b * Real.log (π'.prob 3 b / π.prob 3 b) = 0 := by
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [hπ3 b]
    by_cases h : π.prob 3 b = 0 <;> simp [h]
  set G := klRegularizedBellman (exampleMDP c γ δ) γ lam π' π with hG
  -- one application of the operator
  have hP : ∀ f : Fin 4 × Fin 2 → ℝ, (∀ b, f (3, b) = 0) →
      (∀ b, G f (3, b) = 0) ∧ (∀ b, G f (2, b) = c / γ) ∧ G f (1, 1) = c - δ ∧
        ((∀ b, f (2, b) = c / γ) → G f (1, 0) =
          c - γ * lam * ∑ b, π'.prob 2 b * Real.log (π'.prob 2 b / π.prob 2 b)) := by
    intro f hf
    have e3 : π'.expect f 3 = 0 := by simp [StochasticPolicy.expect, hf]
    refine ⟨fun b => ?_, fun b => ?_, ?_, fun hf2 => ?_⟩
    on_goal 4 =>
      have e2 : π'.expect f 2 = c / γ := by
        simp only [StochasticPolicy.expect, hf2, ← Finset.sum_mul, π'.sum_prob, one_mul]
      rw [hG, example_T, show exampleNext 1 0 = 2 from rfl, e2,
        show exampleReward c γ δ 1 0 = 0 by simp [exampleReward]]
      field_simp
      ring
    all_goals
      rw [hG, example_T]
      simp [exampleNext, exampleReward, e3, hkl3]
  rcases hy with ⟨m, hm, rfl⟩ | hfix
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
    have h3 : ∀ j, ∀ b, (G^[j] qk) (3, b) = 0 := by
      intro j
      induction j with
      | zero => exact hq3
      | succ j ih =>
        rw [Function.iterate_succ_apply']
        exact (hP _ ih).1
    have h1 := hP _ (h3 (n + 1))
    rw [Function.iterate_succ_apply' G (n + 1)]
    exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2 (Function.iterate_succ_apply' G n qk ▸
      (hP _ (h3 n)).2.1)⟩
  · -- the fixed point vanishes at the absorbing state
    have h3 : ∀ b, yk (3, b) = γ * π'.expect yk 3 := fun b => by
      conv_lhs => rw [← hfix]
      rw [hG, example_T]
      simp [exampleNext, exampleReward, hkl3]
    have hy3 := eq_zero_of_eq_mul_sum hγ1 π' h3
    obtain ⟨_, h2, h11, h10⟩ := hP yk hy3
    rw [show G yk = yk from hfix] at h2 h11 h10
    exact ⟨hy3, h2, h11, h10 h2⟩

/-- **With two or more evaluation steps the average of the errors does not control the loss.**
Let $0 < \gamma < 1$, $\lambda > 0$ and $c > 0$, and let $p = 1/(1 + e^{-c/\lambda})$ and
$\delta = \gamma c (p - 1/2)/4 > 0$. There are a Markov decision process with four states and two
actions, deterministic transitions and rewards in $[0, c/\gamma]$, and errors
$\varepsilon_1, \varepsilon_2, \dots$ whose partial sums $\sum_{j \le k} \varepsilon_j$ lie in
$[0, c]$ at every state–action pair and every $k$, with the following property. Run
KL-regularized modified policy iteration from $q_0 = 0$ and the uniform policy $\pi_0$: at
iteration $k$, $\pi_{k+1}(a \mid s) \propto \pi_k(a \mid s) \exp(q_k(s, a)/\lambda)$, $T_k$ sends
$f$ to $r + \gamma P\bigl(\sum_{a'} \pi_{k+1}(a' \mid \cdot) f(\cdot, a') - \lambda
\operatorname{KL}(\pi_{k+1} \| \pi_k)\bigr)$, and $q_{k+1} = y_k + \varepsilon_{k+1}$, where
$y_k$ is either $T_k^m q_k$ for some $m \ge 2$ (which may depend on $k$) or a fixed point of
$T_k$. Then at some state–action pair the loss $q^* - q^{\pi_k}$ of the optimal action values over
the action values of $\pi_k$ tends to $\gamma\delta$.

Source: derived here. For one evaluation step the bound of [N. Vieillard, T. Kozuno, B. Scherrer, O.
Pietquin, R. Munos and M. Geist, *Leverage the Average: an Analysis of KL Regularization in
Reinforcement Learning*, Advances in Neural Information Processing Systems 33, 2020 (read: Sections
2 to 4)][vieillard2020leverage] depends on the errors only through their average; more evaluation
steps are left open there. -/
theorem kl_modified_policy_iteration_average_error_insufficient {γ lam c p δ : ℝ} (hγ0 : 0 < γ)
    (hγ1 : γ < 1) (hlam : 0 < lam) (hc : 0 < c) (hp : p = 1 / (1 + Real.exp (-c / lam)))
    (hδ : δ = γ * c * (p - 1 / 2) / 4) :
    ∃ (M : MDP (Fin 4) (Fin 2) ℝ) (hM : M.Stochastic) (ε : ℕ → Fin 4 × Fin 2 → ℝ),
      (∀ i b j, M.prob i b j = 0 ∨ M.prob i b j = 1) ∧
      (∀ i b, 0 ≤ M.reward i b ∧ M.reward i b ≤ c / γ) ∧
      (∀ k z, 0 ≤ (∑ j ∈ range k, ε (j + 1)) z ∧ (∑ j ∈ range k, ε (j + 1)) z ≤ c) ∧
      ∀ (q y : ℕ → Fin 4 × Fin 2 → ℝ) (π : ℕ → StochasticPolicy (Fin 4) (Fin 2)),
        q 0 = 0 → (∀ i b, (π 0).prob i b = 1 / 2) →
        (∀ k i b, (π (k + 1)).prob i b = (π k).prob i b * Real.exp (q k (i, b) / lam) /
          ∑ b', (π k).prob i b' * Real.exp (q k (i, b') / lam)) →
        (∀ k, q (k + 1) = y k + ε (k + 1)) →
        (∀ k, (∃ m ≥ 2, y k = (klRegularizedBellman M γ lam (π (k + 1)) (π k))^[m] (q k)) ∨
          klRegularizedBellman M γ lam (π (k + 1)) (π k) (y k) = y k) →
        ∃ z : Fin 4 × Fin 2, Filter.Tendsto (fun k => optimalQ M γ hM hγ0.le hγ1 z -
          stochQValue hM hγ0.le hγ1 (π k) z.1 z.2) Filter.atTop (nhds (γ * δ)) := by
  classical
  -- the numbers `p` and `δ`
  set E := Real.exp (c / lam) with hEdef
  have hE1 : 1 < E := by
    have := Real.add_one_lt_exp (div_pos hc hlam).ne'
    linarith [div_pos hc hlam]
  have hpE : p = E / (E + 1) := by
    rw [hp, neg_div, Real.exp_neg, ← hEdef]
    field_simp
  have hp12 : 1 / 2 < p := by
    rw [hpE, lt_div_iff₀ (by linarith)]
    linarith
  have hp1 : p < 1 := by
    rw [hpE, div_lt_one (by linarith)]
    linarith
  have hδpos : 0 < δ := by rw [hδ]; nlinarith [mul_pos hγ0 hc]
  have hδc : δ < c := by rw [hδ]; nlinarith [mul_pos hγ0 hc]
  have hM := exampleMDP_stochastic c γ δ
  refine ⟨exampleMDP c γ δ, hM, exampleError c, fun i b j => ?_, fun i b => ?_,
    fun k z => ?_, ?_⟩
  · simp only [exampleMDP]
    split_ifs <;> simp
  · simp only [exampleMDP, exampleReward]
    have hcγ : c ≤ c / γ := by rw [le_div_iff₀ hγ0]; nlinarith
    split_ifs
    · constructor <;> linarith
    · exact ⟨by positivity, le_rfl⟩
    · exact ⟨le_rfl, by positivity⟩
  · -- the partial sums of the errors are `c` after odd iterations and `0` after even ones
    have hsum : ∀ n : ℕ, ∑ j ∈ range n, ((-1 : ℝ) ^ (j + 1 + 1) * c) =
        (1 - (-1 : ℝ) ^ n) / 2 * c := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        ring
    rw [Finset.sum_apply]
    by_cases hz : z = (2, 0)
    · simp only [exampleError, hz, ite_true]
      rw [hsum k]
      rcases neg_one_pow_eq_or ℝ k with h | h <;> rw [h] <;> constructor <;> nlinarith
    · simp only [exampleError, hz, ↓reduceIte, Finset.sum_const_zero]
      exact ⟨le_rfl, hc.le⟩
  intro q y π h0 hπ0 hπ hq hy
  -- every policy of the run is positive
  have hpos : ∀ k i b, 0 < (π k).prob i b :=
    policy_pos hlam q π (fun i b => by rw [hπ0]; norm_num) hπ
  have h01 : ∀ k i, (π k).prob i 1 = 1 - (π k).prob i 0 := fun k i => by
    have := (π k).sum_prob i
    rw [Fin.sum_univ_two] at this
    linarith
  -- the absorbing state: the estimates vanish and the policy does not move
  have hpi3 : ∀ k, (∀ b, q k (3, b) = 0) → ∀ b, (π (k + 1)).prob 3 b = (π k).prob 3 b := by
    intro k hq3 b
    rw [hπ k 3 b]
    simp [hq3, (π k).sum_prob]
  have hq3 : ∀ k b, q k (3, b) = 0 := by
    intro k
    induction k with
    | zero => intro b; rw [h0]; rfl
    | succ k ih =>
      intro b
      rw [hq k, Pi.add_apply,
        (example_step hγ0 hγ1 (π (k + 1)) (π k) (q k) (y k) (hpi3 k ih) ih (hy k)).1 b]
      simp [exampleError]
  have hstep := fun k => example_step hγ0 hγ1 (π (k + 1)) (π k) (q k) (y k) (hpi3 k (hq3 k))
    (hq3 k) (hy k)
  -- the divergences at state `2`
  set κ : ℕ → ℝ := fun k => ∑ b, (π (k + 1)).prob 2 b *
    Real.log ((π (k + 1)).prob 2 b / (π k).prob 2 b) with hκ
  have hq20 : ∀ k, q (k + 1) (2, 0) = c / γ + (-1) ^ (k + 1 + 1) * c := fun k => by
    rw [hq k, Pi.add_apply, (hstep k).2.1 0]
    simp [exampleError]
  have hq21 : ∀ k, q (k + 1) (2, 1) = c / γ := fun k => by
    rw [hq k, Pi.add_apply, (hstep k).2.1 1]
    simp [exampleError]
  have hq11 : ∀ k, q (k + 1) (1, 1) = c - δ := fun k => by
    rw [hq k, Pi.add_apply, (hstep k).2.2.1]
    simp [exampleError]
  have hq10 : ∀ k, q (k + 1) (1, 0) = c - γ * lam * κ k := fun k => by
    rw [hq k, Pi.add_apply, (hstep k).2.2.2]
    simp [exampleError, hκ]
  -- the update at a state with two actions
  have hupd : ∀ k i, (π (k + 1)).prob i 0 = (π k).prob i 0 * Real.exp (q k (i, 0) / lam) /
      ((π k).prob i 0 * Real.exp (q k (i, 0) / lam) +
        (1 - (π k).prob i 0) * Real.exp (q k (i, 1) / lam)) := fun k i => by
    rw [hπ k i 0, Fin.sum_univ_two, h01 k i]
  -- the policy at state `2` alternates between `1/2` and `p`
  have hpol2 : ∀ n, (π (2 * n + 1)).prob 2 0 = 1 / 2 ∧ (π (2 * n + 2)).prob 2 0 = p := by
    have hB : ∀ n, (π (2 * n + 1)).prob 2 0 = 1 / 2 → (π (2 * n + 2)).prob 2 0 = p := by
      intro n hA
      rw [show 2 * n + 2 = (2 * n + 1) + 1 by ring, hupd, hA, hq20 (2 * n), hq21 (2 * n),
        Even.neg_one_pow ⟨n + 1, by ring⟩, hpE]
      rw [show (c / γ + 1 * c) / lam = c / γ / lam + c / lam by ring, Real.exp_add, ← hEdef]
      have hA0 : 0 < Real.exp (c / γ / lam) := Real.exp_pos _
      field_simp
      ring
    intro n
    induction n with
    | zero =>
      have hA : (π 1).prob 2 0 = 1 / 2 := by
        rw [hupd 0 2, hπ0, h0]
        simp
      exact ⟨hA, hB 0 hA⟩
    | succ n ih =>
      have hA : (π (2 * (n + 1) + 1)).prob 2 0 = 1 / 2 := by
        rw [show 2 * (n + 1) + 1 = (2 * n + 1 + 1) + 1 by ring, hupd, hq20 (2 * n + 1),
          hq21 (2 * n + 1), Odd.neg_one_pow ⟨n + 1, by ring⟩,
          show 2 * n + 1 + 1 = 2 * n + 2 by ring, ih.2, hpE]
        rw [show (c / γ + -1 * c) / lam = c / γ / lam - c / lam by ring, Real.exp_sub, ← hEdef]
        have hA0 : 0 < Real.exp (c / γ / lam) := Real.exp_pos _
        field_simp
        ring
      exact ⟨hA, hB (n + 1) hA⟩
  -- the divergences at state `2`, through the probability of action `0`
  have hκexpr : ∀ k, κ k = (π (k + 1)).prob 2 0 * Real.log ((π (k + 1)).prob 2 0 /
      (π k).prob 2 0) + (1 - (π (k + 1)).prob 2 0) *
        Real.log ((1 - (π (k + 1)).prob 2 0) / (1 - (π k).prob 2 0)) := fun k => by
    simp only [hκ, Fin.sum_univ_two, h01]
  have hA : ∀ n, (π (2 * n + 1)).prob 2 0 = 1 / 2 := fun n => (hpol2 n).1
  have hB : ∀ n, (π (2 * n + 2)).prob 2 0 = p := fun n => (hpol2 n).2
  have hκ0 : κ 0 = 0 := by
    have h1 : (π 1).prob 2 0 = 1 / 2 := hA 0
    rw [hκexpr, h1, hπ0]
    norm_num
  have hκnn : ∀ k, 0 ≤ κ k := fun k =>
    kl_nonneg (π (k + 1)) (π k) 2 (hpos k 2)
  have hsum2 := kl_two_sum (c := c) (lam := lam) hp
  have hκpair : ∀ k, 1 ≤ k → γ * lam * (κ k + κ (k + 1)) = 4 * δ := by
    intro k hk
    have hval : κ k + κ (k + 1) = (p - 1 / 2) * (c / lam) := by
      rcases Nat.even_or_odd k with ⟨n, hn⟩ | ⟨n, hn⟩
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        have e1 : k = 2 * m + 2 := by omega
        subst e1
        rw [hκexpr, hκexpr, show 2 * m + 2 + 1 = 2 * (m + 1) + 1 by ring, hA,
          show 2 * (m + 1) + 1 + 1 = 2 * (m + 1) + 2 by ring, hB, hB]
        rw [← hsum2]
        norm_num
        ring
      · subst hn
        rw [hκexpr, hκexpr, show 2 * n + 1 + 1 = 2 * n + 2 by ring, hA, hB,
          show 2 * n + 2 + 1 = 2 * (n + 1) + 1 by ring, hA]
        rw [← hsum2]
        norm_num
    rw [hval, hδ]
    field_simp
  -- the policy at state `1`: its odds are `exp (D k / λ)`
  set r : ℕ → ℝ := fun k => (π k).prob 1 0 / (π k).prob 1 1 with hr
  have hrat : ∀ k, r (k + 1) = r k * Real.exp ((q k (1, 0) - q k (1, 1)) / lam) := by
    intro k
    simp only [hr]
    rw [hπ k 1 0, hπ k 1 1, sub_div, Real.exp_sub]
    have h0 := hpos k 1 0
    have h1 := hpos k 1 1
    have hZ : 0 < ∑ b', (π k).prob 1 b' * Real.exp (q k (1, b') / lam) :=
      Finset.sum_pos (fun b' _ => mul_pos (hpos k 1 b') (Real.exp_pos _)) Finset.univ_nonempty
    field_simp
  set D : ℕ → ℝ := fun k => ∑ j ∈ range k, (δ - γ * lam * κ j) with hD
  have hrD : ∀ k, r (k + 1) = Real.exp (D k / lam) := by
    intro k
    induction k with
    | zero =>
      rw [hrat, h0]
      simp [hr, hD, hπ0]
    | succ k ih =>
      rw [hrat, ih, hq10, hq11, ← Real.exp_add]
      congr 1
      simp only [hD, Finset.sum_range_succ]
      field_simp
      ring
  have hDb : ∀ n : ℕ, D (n + 1) ≤ (3 - n) * δ ∧ D (n + 2) ≤ (2 - n) * δ := by
    intro n
    induction n with
    | zero =>
      have h1 : D 1 = δ := by simp [hD, hκ0]
      have h2 : D 2 = D 1 + (δ - γ * lam * κ 1) := Finset.sum_range_succ _ 1
      have h3 : 0 ≤ γ * lam * κ 1 := mul_nonneg (mul_nonneg hγ0.le hlam.le) (hκnn 1)
      constructor <;> push_cast <;> linarith
    | succ n ih =>
      have h3 : D (n + 3) = D (n + 1) + (δ - γ * lam * κ (n + 1)) +
          (δ - γ * lam * κ (n + 2)) := by
        simp only [hD, Finset.sum_range_succ]
      have h4 := hκpair (n + 1) (by omega)
      constructor
      · push_cast
        linarith [ih.2]
      · rw [show n + 1 + 2 = n + 3 by ring, h3]
        push_cast
        nlinarith [ih.1]
  have hπ10 : ∀ n : ℕ, (π (n + 2)).prob 1 0 ≤ Real.exp ((3 - n) * δ / lam) := by
    intro n
    have h1 : (π (n + 2)).prob 1 0 = r (n + 2) * (π (n + 2)).prob 1 1 := by
      simp only [hr]
      field_simp [(hpos (n + 2) 1 1).ne']
    have h2 : (π (n + 2)).prob 1 1 ≤ 1 := by rw [h01]; linarith [hpos (n + 2) 1 0]
    have h3 : r (n + 2) = Real.exp (D (n + 1) / lam) := hrD (n + 1)
    have h4 : D (n + 1) / lam ≤ (3 - n) * δ / lam := div_le_div_of_nonneg_right (hDb n).1 hlam.le
    rw [h1, h3]
    calc Real.exp (D (n + 1) / lam) * (π (n + 2)).prob 1 1 ≤ Real.exp (D (n + 1) / lam) * 1 :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ ≤ _ := by rw [mul_one]; exact Real.exp_le_exp.2 h4
  have hlim : Filter.Tendsto (fun k => (π k).prob 1 0) Filter.atTop (nhds 0) := by
    have hg : Filter.Tendsto (fun n : ℕ => Real.exp (3 * δ / lam) * Real.exp (-(δ / lam)) ^ n)
        Filter.atTop (nhds 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (-(δ / lam))).le
        (Real.exp_lt_one_iff.2 (by have := div_pos hδpos hlam; linarith))).const_mul
        (Real.exp (3 * δ / lam))
      simpa using this
    have hshift : Filter.Tendsto (fun n : ℕ => (π (n + 2)).prob 1 0) Filter.atTop (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg
        (fun n => (hpos (n + 2) 1 0).le) (fun n => ?_)
      refine (hπ10 n).trans (le_of_eq ?_)
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      field_simp
      ring
    exact (Filter.tendsto_add_atTop_iff_nat 2).1 hshift
  -- the optimal action values and those of the policies
  set Q := optimalQ (exampleMDP c γ δ) γ hM hγ0.le hγ1 with hQdef
  have hQ : ∀ i b, Q (i, b) = exampleReward c γ δ i b +
      γ * max (Q (exampleNext i b, 0)) (Q (exampleNext i b, 1)) := by
    intro i b
    conv_lhs => rw [hQdef, ← qBellman_optimalQ hM hγ0.le hγ1]
    rw [qBellman_apply, ← hQdef,
      sum_exampleMDP c γ δ (fun s' => Finset.univ.sup' Finset.univ_nonempty fun b => Q (s', b)),
      sup'_fin_two]
    rfl
  -- the transitions and rewards of the example
  have hn3 : ∀ b, exampleNext 3 b = 3 := by decide
  have hn2 : ∀ b, exampleNext 2 b = 3 := by decide
  have hn0 : ∀ b, exampleNext 0 b = 1 := by decide
  have hn10 : exampleNext 1 0 = 2 := by decide
  have hn11 : exampleNext 1 1 = 3 := by decide
  have hr3 : ∀ b, exampleReward c γ δ 3 b = 0 := fun b => by simp [exampleReward]
  have hr2 : ∀ b, exampleReward c γ δ 2 b = c / γ := fun b => by simp [exampleReward]
  have hr0 : ∀ b, exampleReward c γ δ 0 b = 0 := fun b => by simp [exampleReward]
  have hr10 : exampleReward c γ δ 1 0 = 0 := by simp [exampleReward]
  have hr11 : exampleReward c γ δ 1 1 = c - δ := by simp [exampleReward]
  have hQ3 : ∀ b, Q (3, b) = 0 := by
    have h3 : ∀ b, Q (3, b) = γ * max (Q (3, 0)) (Q (3, 1)) := fun b => by
      rw [hQ 3 b, hn3, hr3, zero_add]
    have hm : max (Q (3, 0)) (Q (3, 1)) = 0 := by
      rcases max_choice (Q (3, 0)) (Q (3, 1)) with h | h <;> nlinarith [h3 0, h3 1]
    exact fun b => by rw [h3 b, hm, mul_zero]
  have hQ2 : ∀ b, Q (2, b) = c / γ := fun b => by
    rw [hQ 2 b, hn2, hr2, hQ3, hQ3, max_self, mul_zero, add_zero]
  have hQ00 : Q (0, 0) = γ * c := by
    have h10 : Q (1, 0) = c := by
      rw [hQ 1 0, hn10, hr10, hQ2, hQ2, max_self, zero_add]
      field_simp
    have h11 : Q (1, 1) = c - δ := by
      rw [hQ 1 1, hn11, hr11, hQ3, hQ3, max_self]
      ring
    rw [hQ 0 0, hn0, hr0, h10, h11, max_eq_left (by linarith)]
    ring
  have hV : ∀ k i b, stochQValue hM hγ0.le hγ1 (π k) i b = exampleReward c γ δ i b +
      γ * ∑ b', (π k).prob (exampleNext i b) b' *
        stochQValue hM hγ0.le hγ1 (π k) (exampleNext i b) b' := by
    intro k i b
    have hfix := (stochQBellman_eq_self_iff hM hγ0.le hγ1 (π k) _).2 rfl
    have h := congrFun hfix (i, b)
    rw [stochQBellman_apply] at h
    rw [← Function.uncurry_apply_pair (stochQValue hM hγ0.le hγ1 (π k)) i b, ← h]
    simp only [qValue]
    rw [sum_exampleMDP c γ δ (fun s' => (π k).expect _ s')]
    rfl
  have hloss : ∀ k, Q (0, 0) - stochQValue hM hγ0.le hγ1 (π k) 0 0 =
      γ * δ * (1 - (π k).prob 1 0) := by
    intro k
    have hV3 : ∀ b, stochQValue hM hγ0.le hγ1 (π k) 3 b = 0 :=
      eq_zero_of_eq_mul_sum hγ1 (π k) (s := 3) fun b => by rw [hV k 3 b, hn3, hr3, zero_add]
    have hV2 : ∀ b, stochQValue hM hγ0.le hγ1 (π k) 2 b = c / γ := fun b => by
      rw [hV k 2 b, hn2, hr2]
      simp [hV3]
    have hV10 : stochQValue hM hγ0.le hγ1 (π k) 1 0 = c := by
      rw [hV k 1 0, hn10, hr10]
      simp only [hV2]
      rw [← Finset.sum_mul, (π k).sum_prob, zero_add]
      field_simp
    have hV11 : stochQValue hM hγ0.le hγ1 (π k) 1 1 = c - δ := by
      rw [hV k 1 1, hn11, hr11]
      simp [hV3]
    have hV00 : stochQValue hM hγ0.le hγ1 (π k) 0 0 =
        γ * ((π k).prob 1 0 * c + (1 - (π k).prob 1 0) * (c - δ)) := by
      rw [hV k 0 0, hn0, hr0, Fin.sum_univ_two, hV10, hV11, h01]
      ring
    rw [hQ00, hV00]
    ring
  refine ⟨(0, 0), ?_⟩
  have := ((tendsto_const_nhds (x := (1 : ℝ))).sub hlim).const_mul (γ * δ)
  simp only [sub_zero, mul_one] at this
  refine this.congr fun k => ?_
  exact (hloss k).symm

end Cslib.Algorithms.Lean.MarkovDecision
