/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.QBellman
public import CSLibExt.Algorithms.Lean.MDP.QBellmanFixedPoint
public import CSLibExt.Algorithms.Lean.MDP.NaturalPolicyGradient
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic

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

open Finset Simplex StochasticPolicy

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
    (h : ∀ a, m ≤ f (s, a)) : m ≤ π.expect f s := by
  unfold StochasticPolicy.expect
  calc m = ∑ a, π.prob s a * m := by rw [← Finset.sum_mul, π.sum_prob, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (π.prob_nonneg s a)

private lemma expect_le [Fintype A] (π : StochasticPolicy S A) {f : S × A → ℝ} {m : ℝ} {s : S}
    (h : ∀ a, f (s, a) ≤ m) : π.expect f s ≤ m := by
  unfold StochasticPolicy.expect
  calc ∑ a, π.prob s a * f (s, a) ≤ ∑ a, π.prob s a * m :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (π.prob_nonneg s a)
    _ = m := by rw [← Finset.sum_mul, π.sum_prob, one_mul]

-- Averages under a stochastic transition row lie between the bounds of the averaged function.
private lemma le_sum_prob [Fintype S] {M : MDP S A ℝ} (hM : M.Stochastic) {g : S → ℝ} {m : ℝ}
    (h : ∀ s', m ≤ g s') (s : S) (a : A) : m ≤ ∑ s', M.prob s a s' * g s' := by
  calc m = ∑ s', M.prob s a s' * m := by rw [← Finset.sum_mul, hM.2 s a, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left (h s') (hM.1 s a s')

private lemma sum_prob_le [Fintype S] {M : MDP S A ℝ} (hM : M.Stochastic) {g : S → ℝ} {m : ℝ}
    (h : ∀ s', g s' ≤ m) (s : S) (a : A) : ∑ s', M.prob s a s' * g s' ≤ m := by
  calc ∑ s', M.prob s a s' * g s' ≤ ∑ s', M.prob s a s' * m :=
        Finset.sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left (h s') (hM.1 s a s')
    _ = m := by rw [← Finset.sum_mul, hM.2 s a, one_mul]

-- Averages under a policy are additive.
private lemma expect_sub [Fintype A] (π : StochasticPolicy S A) (f g : S × A → ℝ) (s : S) :
    π.expect (f - g) s = π.expect f s - π.expect g s := by
  simp only [StochasticPolicy.expect, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private lemma expect_add [Fintype A] (π : StochasticPolicy S A) (f g : S × A → ℝ) (s : S) :
    π.expect (f + g) s = π.expect f s + π.expect g s := by
  simp only [StochasticPolicy.expect, Pi.add_apply, mul_add, Finset.sum_add_distrib]

-- Transition averages are additive.
private lemma sum_prob_sub [Fintype S] (M : MDP S A ℝ) (g h : S → ℝ) (s : S) (a : A) :
    ∑ s', M.prob s a s' * (g s' - h s') =
      ∑ s', M.prob s a s' * g s' - ∑ s', M.prob s a s' * h s' := by
  simp only [mul_sub, Finset.sum_sub_distrib]

-- The difference of two values of the operator is the discounted average of the difference.
private lemma klRegularizedBellman_sub [Fintype S] [Fintype A] (M : MDP S A ℝ) (γ lam : ℝ)
    (π' π : StochasticPolicy S A) (f g : S × A → ℝ) (z : S × A) :
    klRegularizedBellman M γ lam π' π f z - klRegularizedBellman M γ lam π' π g z =
      γ * ∑ s', M.prob z.1 z.2 s' * π'.expect (f - g) s' := by
  simp only [klRegularizedBellman, expect_sub]
  rw [add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun s' _ => by ring

-- A function bounded below by a discounted average of a function above its minimum, minus `B`,
-- is at least `-B / (1 - γ)`.
private lemma ge_of_ge_avg [Fintype S] [Finite A] {M : MDP S A ℝ} (hM : M.Stochastic) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {f : S × A → ℝ} {g : S → ℝ} {B : ℝ}
    (hg : ∀ m, (∀ z, m ≤ f z) → ∀ s, m ≤ g s)
    (h : ∀ z, γ * ∑ s', M.prob z.1 z.2 s' * g s' - B ≤ f z) : ∀ z, -B / (1 - γ) ≤ f z := by
  intro z
  have := Fintype.ofFinite A
  have hne : (Finset.univ : Finset (S × A)).Nonempty := ⟨z, Finset.mem_univ _⟩
  set m := Finset.univ.inf' hne f
  have hm : ∀ z, m ≤ f z := fun z => Finset.inf'_le _ (Finset.mem_univ z)
  obtain ⟨z0, -, hz0⟩ := Finset.exists_mem_eq_inf' hne f
  have h1 : m ≤ ∑ s', M.prob z0.1 z0.2 s' * g s' := le_sum_prob hM (hg m hm) z0.1 z0.2
  have h2 := h z0
  rw [← hz0] at h2
  have h3 : γ * m - B ≤ m := le_trans (by nlinarith) h2
  have h4 : -B / (1 - γ) ≤ m := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  exact h4.trans (hm z)

-- The same from above.
private lemma le_of_le_avg [Fintype S] [Finite A] {M : MDP S A ℝ} (hM : M.Stochastic) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {f : S × A → ℝ} {g : S → ℝ} {B : ℝ}
    (hg : ∀ m, (∀ z, f z ≤ m) → ∀ s, g s ≤ m)
    (h : ∀ z, f z ≤ γ * ∑ s', M.prob z.1 z.2 s' * g s' + B) : ∀ z, f z ≤ B / (1 - γ) := by
  have := ge_of_ge_avg hM hγ0 hγ1 (f := fun z => -f z) (g := fun s => -g s) (B := B)
    (fun m hm s => by
      have := hg (-m) (fun z => by linarith [hm z])
      linarith [this s])
    (fun z => by
      have h1 := h z
      have h2 : ∑ s', M.prob z.1 z.2 s' * -g s' = -∑ s', M.prob z.1 z.2 s' * g s' := by
        simp only [mul_neg, Finset.sum_neg_distrib]
      rw [h2]
      linarith)
  intro z
  have h3 := this z
  rw [neg_div] at h3
  linarith

-- A policy that is positive at a state is there the softmax policy of its log-probabilities.
private lemma softmax_log_prob [Fintype A] [Nonempty A] (π : StochasticPolicy S A) (s : S)
    (hπ : ∀ a, 0 < π.prob s a) (a : A) :
    (softmax fun s a => Real.log (π.prob s a)).prob s a = π.prob s a := by
  have h : ∀ b, Real.exp (Real.log (π.prob s b)) = π.prob s b := fun b => Real.exp_log (hπ b)
  rw [softmax_prob]
  simp only [h, π.sum_prob, div_one]

-- Jensen's inequality for the exponential, from the convexity of the log-partition function: an
-- average under a positive policy is at most `λ` times the logarithm of the average of
-- `exp (f / λ)`.
private lemma expect_le_mul_log [Fintype A] [Nonempty A] (π : StochasticPolicy S A) {lam : ℝ}
    (hlam : 0 < lam) (f : S × A → ℝ) (s : S) (hπ : ∀ a, 0 < π.prob s a) :
    π.expect f s ≤ lam * Real.log (∑ a, π.prob s a * Real.exp (f (s, a) / lam)) := by
  have h := sum_softmax_prob_mul_sub_le_lse_sub (fun s a => Real.log (π.prob s a))
    (fun s a => Real.log (π.prob s a) + f (s, a) / lam) s
  have hexp : ∀ b, Real.exp (Real.log (π.prob s b)) = π.prob s b := fun b => Real.exp_log (hπ b)
  simp only [softmax_log_prob π s hπ, add_sub_cancel_left, lse, Real.exp_add, hexp,
    π.sum_prob, Real.log_one, sub_zero] at h
  have hsum : ∑ b, π.prob s b * (f (s, b) / lam) = π.expect f s / lam := by
    simp only [StochasticPolicy.expect, Finset.sum_div, mul_div_assoc]
  rw [hsum, div_le_iff₀ hlam] at h
  linarith

-- Gibbs' inequality: the Kullback–Leibler divergence between two positive policies is
-- nonnegative.
private lemma kl_nonneg [Fintype A] [Nonempty A] (π' π : StochasticPolicy S A) (s : S)
    (hπ' : ∀ a, 0 < π'.prob s a) (hπ : ∀ a, 0 < π.prob s a) :
    0 ≤ ∑ a, π'.prob s a * Real.log (π'.prob s a / π.prob s a) := by
  have h := sum_softmax_mul_log_sub_nonneg (fun s a => Real.log (π.prob s a))
    (fun s a => Real.log (π'.prob s a)) s
  simp only [softmax_log_prob π s hπ, softmax_log_prob π' s hπ'] at h
  refine h.trans_eq (Finset.sum_congr rfl fun a _ => ?_)
  rw [Real.log_div (hπ' a).ne' (hπ a).ne']

/-! ### The loss bound for every number of evaluation steps -/

-- The policies of the run are the exponential weights of the partial sums of the estimates.
private lemma policy_eq [Fintype A] [Nonempty A] {lam : ℝ} (q : ℕ → S × A → ℝ)
    (π : ℕ → StochasticPolicy S A) (hπ0 : ∀ s a, 0 < (π 0).prob s a)
    (hπ : ∀ k s a, (π (k + 1)).prob s a = (π k).prob s a * Real.exp (q k (s, a) / lam) /
      ∑ a', (π k).prob s a' * Real.exp (q k (s, a') / lam)) (k : ℕ) (s : S) (a : A) :
    (π k).prob s a = (π 0).prob s a * Real.exp ((∑ j ∈ range k, q j (s, a)) / lam) /
      ∑ a', (π 0).prob s a' * Real.exp ((∑ j ∈ range k, q j (s, a')) / lam) := by
  induction k generalizing a with
  | zero => simp [(π 0).sum_prob]
  | succ k ih =>
    have hW : 0 < ∑ a', (π 0).prob s a' * Real.exp ((∑ j ∈ range k, q j (s, a')) / lam) :=
      Finset.sum_pos (fun a' _ => mul_pos (hπ0 s a') (Real.exp_pos _)) Finset.univ_nonempty
    have hW' : 0 < ∑ a', (π 0).prob s a' * Real.exp ((∑ j ∈ range (k + 1), q j (s, a')) / lam) :=
      Finset.sum_pos (fun a' _ => mul_pos (hπ0 s a') (Real.exp_pos _)) Finset.univ_nonempty
    have hexp : ∀ a', Real.exp ((∑ j ∈ range (k + 1), q j (s, a')) / lam) =
        Real.exp ((∑ j ∈ range k, q j (s, a')) / lam) * Real.exp (q k (s, a') / lam) := by
      intro a'
      rw [Finset.sum_range_succ, add_div, Real.exp_add]
    rw [hπ k s a]
    simp only [ih]
    rw [hexp a]
    simp only [hexp]
    have hsum : ∑ a', (π 0).prob s a' * Real.exp ((∑ j ∈ range k, q j (s, a')) / lam) /
          (∑ a', (π 0).prob s a' * Real.exp ((∑ j ∈ range k, q j (s, a')) / lam)) *
          Real.exp (q k (s, a') / lam) =
        (∑ a', (π 0).prob s a' * (Real.exp ((∑ j ∈ range k, q j (s, a')) / lam) *
          Real.exp (q k (s, a') / lam))) /
          ∑ a', (π 0).prob s a' * Real.exp ((∑ j ∈ range k, q j (s, a')) / lam) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun a' _ => by ring
    rw [hsum]
    have hW'' : 0 < ∑ a', (π 0).prob s a' * (Real.exp ((∑ j ∈ range k, q j (s, a')) / lam) *
        Real.exp (q k (s, a') / lam)) := by
      simpa only [hexp] using hW'
    field_simp

-- The policies of the run are positive.
private lemma policy_pos [Fintype A] [Nonempty A] {lam : ℝ} (q : ℕ → S × A → ℝ)
    (π : ℕ → StochasticPolicy S A) (hπ0 : ∀ s a, 0 < (π 0).prob s a)
    (hπ : ∀ k s a, (π (k + 1)).prob s a = (π k).prob s a * Real.exp (q k (s, a) / lam) /
      ∑ a', (π k).prob s a' * Real.exp (q k (s, a') / lam)) :
    ∀ k s a, 0 < (π k).prob s a := by
  intro k
  induction k with
  | zero => exact hπ0
  | succ k ih =>
    intro s a
    rw [hπ]
    exact div_pos (mul_pos (ih s a) (Real.exp_pos _))
      (Finset.sum_pos (fun a' _ => mul_pos (ih s a') (Real.exp_pos _)) Finset.univ_nonempty)

-- The estimates of the run are at most `max (‖q₀‖, ‖r‖ / (1 - γ))` plus the sum of the norms of
-- the errors so far: the operators map the functions below such a level into themselves, because
-- the divergences are nonnegative, and their fixed points are at most `‖r‖ / (1 - γ)`.
private lemma estimate_le [Fintype S] [Fintype A] [Nonempty A] {M : MDP S A ℝ}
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
  have hpos := policy_pos q π hπ0 hπ
  have hnorm : ∀ (f : S × A → ℝ) (z : S × A), |f z| ≤ ‖f‖ := fun f z => by
    rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm f z
  have h1γ : 0 < 1 - γ := by linarith
  set R := ‖Function.uncurry M.reward‖ with hR
  have hr : ∀ z : S × A, M.reward z.1 z.2 ≤ R := fun z =>
    (abs_le.mp (hnorm (Function.uncurry M.reward) z)).2
  -- the regularized average at a state is at most the plain average
  have hreg : ∀ k (f : S × A → ℝ) (s' : S), (π (k + 1)).expect f s' - lam *
      ∑ a', (π (k + 1)).prob s' a' * Real.log ((π (k + 1)).prob s' a' / (π k).prob s' a') ≤
      (π (k + 1)).expect f s' := fun k f s' => by
    have := kl_nonneg (π (k + 1)) (π k) s' (hpos (k + 1) s') (hpos k s')
    nlinarith
  -- the operator maps the functions below a level `B ≥ ‖r‖ / (1 - γ)` into themselves
  have hT : ∀ k (f : S × A → ℝ) (B : ℝ), R / (1 - γ) ≤ B → (∀ z, f z ≤ B) →
      ∀ z, klRegularizedBellman M γ lam (π (k + 1)) (π k) f z ≤ B := by
    intro k f B hB hf z
    simp only [klRegularizedBellman]
    have h1 : ∀ s', (π (k + 1)).expect f s' - lam * ∑ a', (π (k + 1)).prob s' a' *
        Real.log ((π (k + 1)).prob s' a' / (π k).prob s' a') ≤ B := fun s' =>
      (hreg k f s').trans (expect_le _ fun a => hf (s', a))
    have h2 := sum_prob_le hM h1 z.1 z.2
    have h3 := hr z
    have h4 : R ≤ (1 - γ) * B := by
      rw [div_le_iff₀ h1γ] at hB
      linarith
    nlinarith
  -- a fixed point of the operator is at most `‖r‖ / (1 - γ)`
  have hfixle : ∀ k (f : S × A → ℝ), klRegularizedBellman M γ lam (π (k + 1)) (π k) f = f →
      ∀ z, f z ≤ R / (1 - γ) := by
    intro k f hf
    refine le_of_le_avg hM hγ0 hγ1 (g := fun s' => (π (k + 1)).expect f s')
      (fun m hm s => expect_le _ fun a => hm (s, a)) (fun z => ?_)
    have h2 : ∑ s', M.prob z.1 z.2 s' * ((π (k + 1)).expect f s' - lam *
        ∑ a', (π (k + 1)).prob s' a' * Real.log ((π (k + 1)).prob s' a' / (π k).prob s' a')) ≤
        ∑ s', M.prob z.1 z.2 s' * (π (k + 1)).expect f s' :=
      Finset.sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left (hreg k f s') (hM.1 _ _ _)
    have h3 := hr z
    calc f z = klRegularizedBellman M γ lam (π (k + 1)) (π k) f z := (congrFun hf z).symm
      _ ≤ _ := by
        simp only [klRegularizedBellman]
        nlinarith
  induction k generalizing z with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, add_zero]
    exact (abs_le.mp (hnorm (q 0) z)).2.trans (le_max_left _ _)
  | succ k ih =>
    set Bk := max ‖q 0‖ (R / (1 - γ)) + ∑ j ∈ range k, ‖ε (j + 1)‖ with hBk
    have hB : R / (1 - γ) ≤ Bk := (le_max_right _ _).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _))
    have hyk : ∀ z, y k z ≤ Bk := by
      rcases hy k with ⟨m, -, hym⟩ | hfix
      · have hit : ∀ j z, ((klRegularizedBellman M γ lam (π (k + 1)) (π k))^[j] (q k)) z ≤ Bk := by
          intro j
          induction j with
          | zero => exact ih
          | succ j ihj =>
            intro z
            rw [Function.iterate_succ_apply']
            exact hT k _ _ hB ihj z
        intro z
        rw [hym]
        exact hit m z
      · intro z
        exact (hfixle k _ hfix z).trans hB
    rw [hq k, Pi.add_apply, Finset.sum_range_succ]
    have := (abs_le.mp (hnorm (ε (k + 1)) z)).2
    linarith [hyk z]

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
  classical
  have h1γ : 0 < 1 - γ := by linarith
  have hnorm : ∀ (f : S × A → ℝ) (z : S × A), |f z| ≤ ‖f‖ := fun f z => by
    rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm f z
  -- the partial sums, their exponential weights and the logarithms of the normalizers
  set Sg : ℕ → S × A → ℝ := fun k z => ∑ j ∈ range k, q j z with hSg
  set W : ℕ → S → ℝ := fun k s => ∑ a, (π 0).prob s a * Real.exp (Sg k (s, a) / lam) with hW
  set L : ℕ → S → ℝ := fun k s => lam * Real.log (W k s) with hL
  have hWpos : ∀ k s, 0 < W k s := fun k s =>
    Finset.sum_pos (fun a _ => mul_pos (hπ0 s a) (Real.exp_pos _)) Finset.univ_nonempty
  have hpol : ∀ k s a, (π k).prob s a = (π 0).prob s a * Real.exp (Sg k (s, a) / lam) / W k s :=
    fun k s a => policy_eq q π hπ0 hπ k s a
  have hpos : ∀ k s a, 0 < (π k).prob s a := policy_pos q π hπ0 hπ
  have hL0 : ∀ s, L 0 s = 0 := fun s => by
    simp [hL, hW, hSg, (π 0).sum_prob]
  -- the normalizer of the update is the ratio of consecutive weights
  have hZ : ∀ k s, ∑ a, (π k).prob s a * Real.exp (q k (s, a) / lam) = W (k + 1) s / W k s := by
    intro k s
    simp only [hpol k s, hW, hSg, Finset.sum_range_succ, Real.exp_add, Finset.sum_div]
    exact Finset.sum_congr rfl fun a _ => by ring
  have hlogZ : ∀ k s, lam * Real.log (∑ a, (π k).prob s a * Real.exp (q k (s, a) / lam)) =
      L (k + 1) s - L k s := fun k s => by
    rw [hZ, Real.log_div (hWpos _ s).ne' (hWpos k s).ne']
    simp only [hL]
    ring
  -- the regularized average of an estimate is the increment of `L`
  have hinc : ∀ k s, (π (k + 1)).expect (q k) s - lam * ∑ a, (π (k + 1)).prob s a *
      Real.log ((π (k + 1)).prob s a / (π k).prob s a) = L (k + 1) s - L k s := by
    intro k s
    have hZpos : 0 < ∑ a, (π k).prob s a * Real.exp (q k (s, a) / lam) :=
      Finset.sum_pos (fun a _ => mul_pos (hpos k s a) (Real.exp_pos _)) Finset.univ_nonempty
    have hlog : ∀ a, Real.log ((π (k + 1)).prob s a / (π k).prob s a) =
        q k (s, a) / lam - Real.log (∑ a', (π k).prob s a' * Real.exp (q k (s, a') / lam)) := by
      intro a
      have : (π (k + 1)).prob s a / (π k).prob s a =
          Real.exp (q k (s, a) / lam) / ∑ a', (π k).prob s a' * Real.exp (q k (s, a') / lam) := by
        rw [hπ k s a]
        field_simp [(hpos k s a).ne']
      rw [this, Real.log_div (Real.exp_pos _).ne' hZpos.ne', Real.log_exp]
    rw [← hlogZ]
    simp only [StochasticPolicy.expect, hlog, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      (π (k + 1)).sum_prob, one_mul]
    rw [Finset.mul_sum]
    rw [show ∑ i, lam * ((π (k + 1)).prob s i * (q k (s, i) / lam)) =
        ∑ i, (π (k + 1)).prob s i * q k (s, i) from
      Finset.sum_congr rfl fun i _ => by field_simp]
    ring
  -- Jensen's inequality: the average of an estimate under the current policy is at most the
  -- increment of `L`
  have hjen : ∀ k s, (π k).expect (q k) s ≤ L (k + 1) s - L k s := fun k s => by
    rw [← hlogZ]
    exact expect_le_mul_log (π k) hlam (q k) s (hpos k s)
  -- the operator at the current estimate
  have hTq : ∀ k z, klRegularizedBellman M γ lam (π (k + 1)) (π k) (q k) z =
      M.reward z.1 z.2 + γ * ∑ s', M.prob z.1 z.2 s' * (L (k + 1) s' - L k s') := by
    intro k z
    simp only [klRegularizedBellman, hinc]
  -- the operator is at most the Bellman operator of the new policy
  have hTle : ∀ k (f : S × A → ℝ) z, klRegularizedBellman M γ lam (π (k + 1)) (π k) f z ≤
      M.reward z.1 z.2 + γ * ∑ s', M.prob z.1 z.2 s' * (π (k + 1)).expect f s' := by
    intro k f z
    simp only [klRegularizedBellman]
    have : ∑ s', M.prob z.1 z.2 s' * ((π (k + 1)).expect f s' - lam * ∑ a', (π (k + 1)).prob s' a' *
        Real.log ((π (k + 1)).prob s' a' / (π k).prob s' a')) ≤
        ∑ s', M.prob z.1 z.2 s' * (π (k + 1)).expect f s' :=
      Finset.sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left (by
        have := kl_nonneg (π (k + 1)) (π k) s' (hpos (k + 1) s') (hpos k s')
        nlinarith) (hM.1 _ _ _)
    nlinarith
  -- the coefficient `θ k` of each iteration: `γ ^ m` for `m` steps, `0` for exact evaluation
  have hθ : ∀ k, ∃ θ, 0 ≤ θ ∧ θ ≤ γ ∧ ∀ β, 0 ≤ β →
      (∀ z, -β ≤ klRegularizedBellman M γ lam (π (k + 1)) (π k) (q k) z - q k z) →
      (∀ z, -(θ * β) ≤ klRegularizedBellman M γ lam (π (k + 1)) (π k) (y k) z - y k z) ∧
        ∀ z, -(β * (γ - θ) / (1 - γ)) ≤
          y k z - klRegularizedBellman M γ lam (π (k + 1)) (π k) (q k) z := by
    intro k
    set F := klRegularizedBellman M γ lam (π (k + 1)) (π k) with hF
    -- a lower bound on a difference passes through the operator with a factor `γ`
    have hstep : ∀ (f g : S × A → ℝ) (c : ℝ), (∀ z, -c ≤ f z - g z) →
        ∀ z, -(γ * c) ≤ F f z - F g z := by
      intro f g c hc z
      rw [hF, klRegularizedBellman_sub]
      have h1 : ∀ s', -c ≤ (π (k + 1)).expect (f - g) s' := fun s' =>
        le_expect _ fun a => by simpa using hc (s', a)
      have h2 := le_sum_prob hM h1 z.1 z.2
      nlinarith
    rcases hy k with ⟨m, hm1, hym⟩ | hfix
    · refine ⟨γ ^ m, pow_nonneg hγ0 m, pow_le_of_le_one hγ0 hγ1.le (by omega), fun β hβ hb => ?_⟩
      have hit : ∀ j z, -(γ ^ j * β) ≤ F^[j] (F (q k)) z - F^[j] (q k) z := by
        intro j
        induction j with
        | zero => intro z; simpa using hb z
        | succ j ih =>
          intro z
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          have := hstep _ _ _ ih z
          rw [pow_succ]
          linarith [mul_comm γ (γ ^ j * β), mul_assoc (γ ^ j) γ β, mul_comm (γ ^ j) γ]
      refine ⟨fun z => ?_, fun z => ?_⟩
      · rw [hym, ← Function.iterate_succ_apply' F m (q k), Function.iterate_succ_apply]
        exact hit m z
      · rw [hym]
        obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
        clear hm1 hym
        induction n with
        | zero => simp [hF]
        | succ n ih =>
          have h1 := hit (n + 1) z
          rw [← Function.iterate_succ_apply F (n + 1) (q k)] at h1
          have h2 : F^[n + 1 + 1] (q k) z - F (q k) z =
              (F^[n + 1] (q k) z - F (q k) z) + (F^[(n + 1).succ] (q k) z - F^[n + 1] (q k) z) := by
            ring
          rw [h2]
          have h3 : -(β * (γ - γ ^ (n + 1 + 1)) / (1 - γ)) =
              -(β * (γ - γ ^ (n + 1)) / (1 - γ)) - γ ^ (n + 1) * β := by
            field_simp
            ring
          rw [h3]
          exact add_le_add ih h1
    · have hfix' : F (y k) = y k := hfix
      refine ⟨0, le_rfl, hγ0, fun β hβ hb => ⟨fun z => ?_, fun z => ?_⟩⟩
      · rw [hfix']
        simp
      · -- the error of exact evaluation solves a discounted equation
        set X : S × A → ℝ := fun z => y k z - F (q k) z with hX
        have hrec : ∀ z, γ * ∑ s', M.prob z.1 z.2 s' * (π (k + 1)).expect X s' - γ * β ≤ X z := by
          intro z
          have h0 : X z = γ * ∑ s', M.prob z.1 z.2 s' * (π (k + 1)).expect (y k - q k) s' := by
            simp only [hX]
            nth_rewrite 1 [← hfix']
            exact klRegularizedBellman_sub M γ lam _ _ _ _ z
          have hyq : y k - q k = X + fun z => F (q k) z - q k z := by
            funext z
            simp only [hX, Pi.add_apply, Pi.sub_apply]
            ring
          rw [h0, hyq]
          simp only [expect_add]
          have h1 : ∀ s', -β ≤ (π (k + 1)).expect (fun z => F (q k) z - q k z) s' := fun s' =>
            le_expect _ fun a => hb (s', a)
          have h2 := le_sum_prob hM h1 z.1 z.2
          have h3 : ∑ s', M.prob z.1 z.2 s' * ((π (k + 1)).expect X s' +
              (π (k + 1)).expect (fun z => F (q k) z - q k z) s') =
              ∑ s', M.prob z.1 z.2 s' * (π (k + 1)).expect X s' +
              ∑ s', M.prob z.1 z.2 s' * (π (k + 1)).expect (fun z => F (q k) z - q k z) s' := by
            simp only [mul_add, Finset.sum_add_distrib]
          rw [h3]
          nlinarith
        have := ge_of_ge_avg hM hγ0 hγ1 (f := X) (g := fun s => (π (k + 1)).expect X s)
          (B := γ * β) (fun m hm s => le_expect _ fun a => hm (s, a)) hrec z
        simp only [hX] at this
        rw [sub_zero]
        calc -(β * γ / (1 - γ)) = -(γ * β) / (1 - γ) := by ring
          _ ≤ _ := this
  choose θ hθ0 hθγ hθb using hθ
  -- the bounds `β k` on the Bellman residuals
  let β : ℕ → ℝ := fun k => Nat.rec β₀ (fun j b => θ j * b + (1 + γ) * ‖ε (j + 1)‖) k
  have hβ0 : β 0 = β₀ := rfl
  have hβs : ∀ k, β (k + 1) = θ k * β k + (1 + γ) * ‖ε (k + 1)‖ := fun k => rfl
  have hβnn : ∀ k, 0 ≤ β k := by
    intro k
    induction k with
    | zero => exact hβ₀
    | succ k ih =>
      rw [hβs]
      exact add_nonneg (mul_nonneg (hθ0 k) ih) (mul_nonneg (by linarith) (norm_nonneg _))
  have hb : ∀ k z, -β k ≤ klRegularizedBellman M γ lam (π (k + 1)) (π k) (q k) z - q k z := by
    intro k
    induction k with
    | zero => intro z; have := hβ₀' z; rw [hβ0]; linarith
    | succ k ih =>
      intro z
      have hA := (hθb k (β k) (hβnn k) ih).1 z
      have hT1 := hTq (k + 1) z
      have hT2 := hTle k (y k) z
      have hj : ∀ s', (π (k + 1)).expect (y k) s' + (π (k + 1)).expect (ε (k + 1)) s' ≤
          L (k + 1 + 1) s' - L (k + 1) s' := fun s' => by
        have := hjen (k + 1) s'
        rw [hq k, expect_add] at this
        exact this
      have hP : ∑ s', M.prob z.1 z.2 s' * ((π (k + 1)).expect (y k) s' +
            (π (k + 1)).expect (ε (k + 1)) s') ≤
          ∑ s', M.prob z.1 z.2 s' * (L (k + 1 + 1) s' - L (k + 1) s') :=
        Finset.sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left (hj s') (hM.1 _ _ _)
      have hE : ∀ s', -‖ε (k + 1)‖ ≤ (π (k + 1)).expect (ε (k + 1)) s' := fun s' =>
        le_expect _ fun a => by linarith [(abs_le.mp (hnorm (ε (k + 1)) (s', a))).1]
      have hPE := le_sum_prob hM hE z.1 z.2
      have hsplit : ∑ s', M.prob z.1 z.2 s' * ((π (k + 1)).expect (y k) s' +
            (π (k + 1)).expect (ε (k + 1)) s') =
          ∑ s', M.prob z.1 z.2 s' * (π (k + 1)).expect (y k) s' +
          ∑ s', M.prob z.1 z.2 s' * (π (k + 1)).expect (ε (k + 1)) s' := by
        simp only [mul_add, Finset.sum_add_distrib]
      have hεz : ε (k + 1) z ≤ ‖ε (k + 1)‖ := (abs_le.mp (hnorm (ε (k + 1)) z)).2
      have hγP := mul_le_mul_of_nonneg_left hP hγ0
      have hγE := mul_le_mul_of_nonneg_left hPE hγ0
      rw [hsplit] at hγP
      rw [hT1, hq k, Pi.add_apply, hβs]
      nlinarith [hθ0 k, hβnn k]
  have hX : ∀ k z, -(β k * (γ - θ k) / (1 - γ)) ≤
      y k z - klRegularizedBellman M γ lam (π (k + 1)) (π k) (q k) z := fun k z =>
    (hθb k (β k) (hβnn k) (hb k)).2 z
  -- the partial sums of the estimates as discounted averages of `L`
  have hsumS : ∀ n z, Sg n z = n * M.reward z.1 z.2 + γ * ∑ s', M.prob z.1 z.2 s' * L n s' -
      ∑ k ∈ range n, (klRegularizedBellman M γ lam (π (k + 1)) (π k) (q k) z - q k z) := by
    intro n
    induction n with
    | zero => intro z; simp [hSg, hL0]
    | succ n ih =>
      intro z
      have h1 : Sg (n + 1) z = Sg n z + q n z := by simp [hSg, Finset.sum_range_succ]
      rw [h1, ih z, Finset.sum_range_succ, hTq n z, sum_prob_sub]
      push_cast
      ring
  -- the Bellman residuals in terms of the evaluation errors
  have hsumb : ∀ n z, ∑ k ∈ range n,
      (klRegularizedBellman M γ lam (π (k + 1)) (π k) (q k) z - q k z) =
      q n z - q 0 z - (∑ k ∈ range n, ε (k + 1)) z - ∑ k ∈ range n,
        (y k z - klRegularizedBellman M γ lam (π (k + 1)) (π k) (q k) z) := by
    intro n z
    rw [Finset.sum_apply]
    have h : ∀ k, klRegularizedBellman M γ lam (π (k + 1)) (π k) (q k) z - q k z =
        (q (k + 1) z - q k z) - ε (k + 1) z -
          (y k z - klRegularizedBellman M γ lam (π (k + 1)) (π k) (q k) z) := by
      intro k
      rw [hq k, Pi.add_apply]
      ring
    simp only [h, Finset.sum_sub_distrib, Finset.sum_range_sub (fun k => q k z)]
  -- bounds on `L K` from both sides
  choose astar hastar hπa using hC
  have hLlow : ∀ s, Sg K (s, astar s) - lam * C ≤ L K s := by
    intro s
    have h1 : (π 0).prob s (astar s) * Real.exp (Sg K (s, astar s) / lam) ≤ W K s :=
      Finset.single_le_sum (f := fun a => (π 0).prob s a * Real.exp (Sg K (s, a) / lam))
        (fun a _ => (mul_pos (hπ0 s a) (Real.exp_pos _)).le) (Finset.mem_univ _)
    have h2 : Real.exp (-C + Sg K (s, astar s) / lam) ≤ W K s := by
      rw [Real.exp_add]
      exact le_trans (mul_le_mul_of_nonneg_right (hπa s) (Real.exp_pos _).le) h1
    have h3 := Real.log_le_log (Real.exp_pos _) h2
    rw [Real.log_exp] at h3
    have h4 := mul_le_mul_of_nonneg_left h3 hlam.le
    rw [mul_add, mul_div_cancel₀ _ hlam.ne'] at h4
    simp only [hL]
    linarith
  have hLup : ∀ s, L K s ≤ (π K).expect (Sg K) s := by
    intro s
    have h1 : ∀ a, Sg K (s, a) = lam * Real.log ((π K).prob s a / (π 0).prob s a) + L K s := by
      intro a
      have : (π K).prob s a / (π 0).prob s a = Real.exp (Sg K (s, a) / lam) / W K s := by
        rw [hpol K s a]
        field_simp [(hπ0 s a).ne']
      rw [this, Real.log_div (Real.exp_pos _).ne' (hWpos K s).ne', Real.log_exp]
      simp only [hL]
      field_simp
      ring
    have hkl := kl_nonneg (π K) (π 0) s (hpos K s) (hπ0 s)
    simp only [StochasticPolicy.expect, h1, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
      (π K).sum_prob, one_mul]
    have : ∑ x, (π K).prob s x * (lam * Real.log ((π K).prob s x / (π 0).prob s x)) =
        lam * ∑ x, (π K).prob s x * Real.log ((π K).prob s x / (π 0).prob s x) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [this]
    nlinarith
  -- the optimal action values through the chosen optimal actions
  have hsup : ∀ s', Finset.univ.sup' Finset.univ_nonempty (fun b => qstar (s', b)) =
      qstar (s', astar s') := fun s' =>
    le_antisymm (Finset.sup'_le _ _ fun b _ => hastar s' b)
      (Finset.le_sup' (fun b => qstar (s', b)) (Finset.mem_univ _))
  have hstar' : ∀ z, qstar z = M.reward z.1 z.2 +
      γ * ∑ s', M.prob z.1 z.2 s' * qstar (s', astar s') := fun z => by
    rw [hstar z]
    simp only [hsup]
  -- the last policy is not better than the optimal values
  have hlow0 : ∀ z, 0 ≤ qstar z - qK z := by
    have key := ge_of_ge_avg hM hγ0 hγ1 (f := fun z => qstar z - qK z)
      (g := fun s' => (π K).expect (fun z => qstar z - qK z) s') (B := 0)
      (fun m hm s => le_expect _ fun a => hm (s, a)) (fun z => by
        have h1 : ∀ s', (π K).expect (fun z => qstar z - qK z) s' ≤
            qstar (s', astar s') - (π K).expect qK s' := fun s' => by
          have e : (π K).expect (fun z => qstar z - qK z) s' =
              (π K).expect qstar s' - (π K).expect qK s' := expect_sub _ qstar qK s'
          rw [e]
          have := expect_le (π K) (f := qstar) (m := qstar (s', astar s')) (s := s')
            fun a => hastar s' a
          linarith
        have h2 : ∑ s', M.prob z.1 z.2 s' * (π K).expect (fun z => qstar z - qK z) s' ≤
            ∑ s', M.prob z.1 z.2 s' * qstar (s', astar s') -
              ∑ s', M.prob z.1 z.2 s' * (π K).expect qK s' := by
          rw [← sum_prob_sub]
          exact Finset.sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left (h1 s') (hM.1 _ _ _)
        have h3 := mul_le_mul_of_nonneg_left h2 hγ0
        rw [hstar' z, hqK z]
        linarith)
    intro z
    simpa using key z
  -- lower bound on the sum of the first `K + 1` estimates
  set Eg : S × A → ℝ := ∑ k ∈ range K, ε (k + 1) with hEg
  set SX : ℝ := ∑ k ∈ range K, β k * (γ - θ k) / (1 - γ) with hSX
  set Sβ : ℝ := ∑ k ∈ range K, β k with hSβ
  set D : S × A → ℝ := fun z => Sg (K + 1) z - K * qstar z with hD
  have hS1 : ∀ z, Sg (K + 1) z = Sg K z + q K z := fun z => by
    simp [hSg, Finset.sum_range_succ]
  have hDlow : ∀ z, -(‖q 0‖ + γ * QK + γ * lam * C + ‖Eg‖ + SX) / (1 - γ) ≤ D z := by
    refine ge_of_ge_avg hM hγ0 hγ1 (g := fun s' => D (s', astar s')) (fun m hm s => hm _)
      (fun z => ?_)
    have e1 : ∑ s', M.prob z.1 z.2 s' * (L K s' - K * qstar (s', astar s')) =
        ∑ s', M.prob z.1 z.2 s' * L K s' - K * ∑ s', M.prob z.1 z.2 s' * qstar (s', astar s') := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s' _ => by ring
    have hDz : D z = γ * ∑ s', M.prob z.1 z.2 s' * (L K s' - K * qstar (s', astar s')) +
        q 0 z + Eg z + ∑ k ∈ range K,
          (y k z - klRegularizedBellman M γ lam (π (k + 1)) (π k) (q k) z) := by
      simp only [hD]
      rw [e1, hS1, hsumS K z, hsumb K z, hstar' z]
      ring
    have hX' : -SX ≤ ∑ k ∈ range K,
        (y k z - klRegularizedBellman M γ lam (π (k + 1)) (π k) (q k) z) := by
      calc -SX = ∑ k ∈ range K, -(β k * (γ - θ k) / (1 - γ)) := by
            rw [hSX, Finset.sum_neg_distrib]
        _ ≤ _ := Finset.sum_le_sum fun k _ => hX k z
    have hL' : ∀ s', D (s', astar s') - (QK + lam * C) ≤ L K s' - K * qstar (s', astar s') := by
      intro s'
      have h1 := hLlow s'
      have h2 : Sg K (s', astar s') =
          D (s', astar s') + K * qstar (s', astar s') - q K (s', astar s') := by
        simp only [hD, hS1]
        ring
      have h3 := hQK (s', astar s')
      linarith
    have hP : ∑ s', M.prob z.1 z.2 s' * D (s', astar s') - (QK + lam * C) ≤
        ∑ s', M.prob z.1 z.2 s' * (L K s' - K * qstar (s', astar s')) := by
      have e2 : ∑ s', M.prob z.1 z.2 s' * (D (s', astar s') - (QK + lam * C)) =
          ∑ s', M.prob z.1 z.2 s' * D (s', astar s') - (QK + lam * C) := by
        rw [sum_prob_sub M (fun s' => D (s', astar s')) (fun _ => QK + lam * C),
          ← Finset.sum_mul, hM.2, one_mul]
      rw [← e2]
      exact Finset.sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left (hL' s') (hM.1 _ _ _)
    have hγP := mul_le_mul_of_nonneg_left hP hγ0
    have h0 := (abs_le.mp (hnorm (q 0) z)).1
    have hE := (abs_le.mp (hnorm Eg z)).1
    rw [hDz]
    nlinarith
  -- upper bound on the sum of the first `K` estimates
  set U : S × A → ℝ := fun z => Sg K z - K * qK z with hU
  have hUup : ∀ z, U z ≤ Sβ / (1 - γ) := by
    refine le_of_le_avg hM hγ0 hγ1 (g := fun s' => (π K).expect U s')
      (fun m hm s => expect_le _ fun a => hm (s, a)) (fun z => ?_)
    have hbsum : -Sβ ≤ ∑ k ∈ range K,
        (klRegularizedBellman M γ lam (π (k + 1)) (π k) (q k) z - q k z) := by
      calc -Sβ = ∑ k ∈ range K, -β k := by rw [hSβ, Finset.sum_neg_distrib]
        _ ≤ _ := Finset.sum_le_sum fun k _ => hb k z
    have hexpU : ∀ s', (π K).expect U s' = (π K).expect (Sg K) s' - K * (π K).expect qK s' := by
      intro s'
      simp only [StochasticPolicy.expect, hU]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    have hP : ∑ s', M.prob z.1 z.2 s' * L K s' ≤
        ∑ s', M.prob z.1 z.2 s' * (π K).expect (Sg K) s' :=
      Finset.sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left (hLup s') (hM.1 _ _ _)
    have e : ∑ s', M.prob z.1 z.2 s' * (π K).expect U s' =
        ∑ s', M.prob z.1 z.2 s' * (π K).expect (Sg K) s' -
          K * ∑ s', M.prob z.1 z.2 s' * (π K).expect qK s' := by
      simp only [hexpU]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s' _ => by ring
    have hγP := mul_le_mul_of_nonneg_left hP hγ0
    rw [e]
    simp only [hU]
    rw [hsumS K z, hqK z]
    nlinarith
  -- the telescoping sum of the residual bounds
  have htel : Sβ - ∑ k ∈ range K, β k * θ k ≤
      β₀ + (1 + γ) * ∑ k ∈ range (K - 1), ‖ε (k + 1)‖ := by
    have h1 : ∀ k, β k * θ k = β (k + 1) - (1 + γ) * ‖ε (k + 1)‖ := fun k => by
      rw [hβs]
      ring
    have e : Sβ - ∑ k ∈ range K, β k * θ k =
        β 0 - β K + (1 + γ) * ∑ k ∈ range K, ‖ε (k + 1)‖ := by
      rw [Finset.sum_congr rfl (fun k _ => h1 k), Finset.sum_sub_distrib, ← Finset.mul_sum]
      have := Finset.sum_range_sub β K
      rw [Finset.sum_sub_distrib] at this
      rw [hSβ]
      linarith
    rw [e]
    obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
    rw [Finset.sum_range_succ, hβs K', Nat.add_sub_cancel, hβ0]
    nlinarith [hθ0 K', hβnn K', norm_nonneg (ε (K' + 1))]
  -- the final bound
  refine ⟨hlow0 z, ?_⟩
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hkey : (K : ℝ) * (qstar z - qK z) = q K z - D z + U z := by
    simp only [hD, hU, hS1]
    ring
  have hD1 := hDlow z
  have hU1 := hUup z
  rw [div_le_iff₀ h1γ] at hD1
  rw [le_div_iff₀ h1γ] at hU1
  have hqKn := hQK z
  have hSXe : SX * (1 - γ) = γ * Sβ - ∑ k ∈ range K, β k * θ k := by
    rw [hSX, hSβ, ← Finset.sum_div, div_mul_cancel₀ _ h1γ.ne', Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have e3 : (Sβ - ∑ k ∈ range K, β k * θ k) / (1 - γ) = SX + Sβ := by
    rw [div_eq_iff h1γ.ne', add_mul, hSXe]
    ring
  rw [le_div_iff₀ (by positivity)]
  have e1 : (qstar z - qK z) * ((1 - γ) * K) =
      (1 - γ) * q K z - D z * (1 - γ) + U z * (1 - γ) := by
    rw [show (qstar z - qK z) * ((1 - γ) * K) = (1 - γ) * (K * (qstar z - qK z)) by ring, hkey]
    ring
  have e2 : (1 - γ) * q K z ≤ (1 - γ) * QK := mul_le_mul_of_nonneg_left hqKn h1γ.le
  rw [e1]
  calc (1 - γ) * q K z - D z * (1 - γ) + U z * (1 - γ) ≤
      ‖q 0‖ + QK + γ * lam * C + ‖Eg‖ + (SX + Sβ) := by nlinarith
    _ = ‖q 0‖ + QK + γ * lam * C + ‖Eg‖ + (Sβ - ∑ k ∈ range K, β k * θ k) / (1 - γ) := by
        rw [e3]
    _ ≤ _ := by gcongr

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
  set G := klRegularizedBellman (exampleMDP c γ δ) γ lam π' π with hG
  set κ2 := ∑ b, π'.prob 2 b * Real.log (π'.prob 2 b / π.prob 2 b) with hκ2
  have hkl3 : ∑ b, π'.prob 3 b * Real.log (π'.prob 3 b / π.prob 3 b) = 0 := by
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [hπ3 b]
    rcases eq_or_ne (π.prob 3 b) 0 with h | h
    · simp [h]
    · simp [div_self h]
  have hexp3 : ∀ f : Fin 4 × Fin 2 → ℝ, (∀ b, f (3, b) = 0) → π'.expect f 3 = 0 :=
    fun f hf => by simp [StochasticPolicy.expect, hf]
  have hexp2 : ∀ f : Fin 4 × Fin 2 → ℝ, (∀ b, f (2, b) = c / γ) → π'.expect f 2 = c / γ :=
    fun f hf => by
      simp only [StochasticPolicy.expect, hf, ← Finset.sum_mul, π'.sum_prob, one_mul]
  -- one application of the operator
  have hP : ∀ f : Fin 4 × Fin 2 → ℝ, (∀ b, f (3, b) = 0) →
      (∀ b, G f (3, b) = 0) ∧ (∀ b, G f (2, b) = c / γ) ∧ G f (1, 1) = c - δ ∧
        ((∀ b, f (2, b) = c / γ) → G f (1, 0) = c - γ * lam * κ2) := by
    intro f hf
    have e3 := hexp3 f hf
    refine ⟨fun b => ?_, fun b => ?_, ?_, fun hf2 => ?_⟩
    · rw [hG, example_T]
      simp [exampleNext, exampleReward, e3, hkl3]
    · rw [hG, example_T]
      simp [exampleNext, exampleReward, e3, hkl3]
    · rw [hG, example_T]
      simp [exampleNext, exampleReward, e3, hkl3]
    · rw [hG, example_T]
      simp only [exampleNext, exampleReward]
      norm_num
      rw [hexp2 f hf2, hκ2, Fin.sum_univ_two]
      field_simp
  rcases hy with ⟨m, hm, rfl⟩ | hfix
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
    have h3 : ∀ j, ∀ b, (G^[j] qk) (3, b) = 0 := by
      intro j
      induction j with
      | zero => exact hq3
      | succ j ih =>
        rw [Function.iterate_succ_apply']
        exact (hP _ ih).1
    have h1 := hP _ (h3 (n + 1))
    have h0 := hP _ (h3 n)
    rw [Function.iterate_succ_apply' G (n + 1)]
    exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2 (by rw [Function.iterate_succ_apply']; exact h0.2.1)⟩
  · -- the fixed point vanishes at the absorbing state
    have hfix' : G yk = yk := hfix
    set u := π'.expect yk 3 with hu
    have h3 : ∀ b, yk (3, b) = γ * u := fun b => by
      conv_lhs => rw [← hfix']
      rw [hG, example_T]
      simp [exampleNext, exampleReward, hkl3, hu]
    have hu0 : u = 0 := by
      have e2 : π'.expect yk 3 = ∑ b, π'.prob 3 b * (γ * u) := by
        change ∑ b, π'.prob 3 b * yk (3, b) = _
        exact Finset.sum_congr rfl fun b _ => by rw [h3 b]
      have e : u = γ * u := by
        calc u = π'.expect yk 3 := hu
          _ = ∑ b, π'.prob 3 b * (γ * u) := e2
          _ = γ * u := by rw [← Finset.sum_mul, π'.sum_prob, one_mul]
      have : (1 - γ) * u = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · exact h
    have hy3 : ∀ b, yk (3, b) = 0 := fun b => by rw [h3, hu0, mul_zero]
    obtain ⟨_, h2, h11, h10⟩ := hP yk hy3
    rw [hfix'] at h2 h11 h10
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
    policy_pos q π (fun i b => by rw [hπ0]; norm_num) hπ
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
    kl_nonneg (π (k + 1)) (π k) 2 (hpos (k + 1) 2) (hpos k 2)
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
    set m := max (Q (3, 0)) (Q (3, 1)) with hm
    have h3 : ∀ b, Q (3, b) = γ * m := fun b => by
      rw [hQ 3 b, hn3, hr3, zero_add]
    have hm0 : m = 0 := by
      have e : m = γ * m := by
        conv_lhs => rw [hm]
        rw [h3 0, h3 1, max_self]
      have : (1 - γ) * m = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · exact h
    intro b
    rw [h3 b, hm0, mul_zero]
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
    have hV3 : ∀ b, stochQValue hM hγ0.le hγ1 (π k) 3 b = 0 := by
      set u := ∑ b', (π k).prob 3 b' * stochQValue hM hγ0.le hγ1 (π k) 3 b' with hu
      have h3 : ∀ b, stochQValue hM hγ0.le hγ1 (π k) 3 b = γ * u := fun b => by
        rw [hV k 3 b, hn3, hr3, zero_add]
      have hu0 : u = 0 := by
        have e : u = γ * u := by
          calc u = ∑ b', (π k).prob 3 b' * (γ * u) := Finset.sum_congr rfl fun b' _ => by
                rw [h3 b']
            _ = γ * u := by rw [← Finset.sum_mul, (π k).sum_prob, one_mul]
        have : (1 - γ) * u = 0 := by linarith
        rcases mul_eq_zero.mp this with h | h
        · linarith
        · exact h
      intro b
      rw [h3 b, hu0, mul_zero]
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
