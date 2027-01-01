/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.KLRegularizedValueIteration

/-!
# KL-regularized value iteration: examples

* The uniform start satisfies the hypothesis with `C = ln |A|`.
* A constant error `c` costs nothing: the bound is the one without errors, an explicit rate
  `1/k`.
* One state and two actions with errors `(-1)^k (1, -1)` acting on the choice of action: every
  error has span `2`, yet the values of the policies converge to the optimal values.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.KLRegularizedValueIteration

open Finset Filter Topology Metric Cslib.Algorithms.Lean.MarkovDecision

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]

/-- The uniform start: `e^{-ln |A|} = 1/|A|`. -/
example : Real.exp (-Real.log (Fintype.card A)) = 1 / Fintype.card A := by
  rw [Real.exp_neg, Real.exp_log (by exact_mod_cast Fintype.card_pos), one_div]

-- Every state has an optimal action, so a start with all probabilities at least `e^{-C}` satisfies
-- the two hypotheses on the start.
omit [DecidableEq S] in
private theorem start_of_le {M : MDP S A ℝ} {γ C : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) {π₀ : Simplex.StochasticPolicy S A}
    (h : ∀ s a, Real.exp (-C) ≤ π₀.prob s a) : (∀ s a, 0 < π₀.prob s a) ∧
      ∀ s, ∃ a, qValue M γ (optimalValue M γ hM hγ0 hγ1) s a = optimalValue M γ hM hγ0 hγ1 s ∧
        Real.exp (-C) ≤ π₀.prob s a := by
  refine ⟨fun s a => (Real.exp_pos _).trans_le (h s a), fun s => ?_⟩
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (qValue M γ (optimalValue M γ hM hγ0 hγ1) s)
  exact ⟨a, ha.symm.trans (congrFun (bellman_optimalValue hM hγ0 hγ1) s), h s a⟩

/-- A constant error `c`: the explicit rate without errors. -/
example {M : MDP S A ℝ} {γ τ C c : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hτ : 0 < τ) {q : ℕ → S × A → ℝ} {π : ℕ → Simplex.StochasticPolicy S A}
    (hπ0 : ∀ s a, Real.exp (-C) ≤ (π 0).prob s a)
    (hπ : ∀ k s a, (π (k + 1)).prob s a = (π k).prob s a * Real.exp (q k (s, a) / τ) /
      ∑ b, (π k).prob s b * Real.exp (q k (s, b) / τ))
    (hq : ∀ k s a, q (k + 1) (s, a) = M.reward s a + γ * ∑ s', M.prob s a s' *
      (∑ b, (π (k + 1)).prob s' b * q k (s', b) - τ * ∑ b, (π (k + 1)).prob s' b *
        Real.log ((π (k + 1)).prob s' b / (π k).prob s' b)) + c)
    (k : ℕ) (hk : 1 ≤ k) (s : S) :
    optimalValue M γ hM hγ0 hγ1 s - Simplex.stochValue M γ hM hγ0 hγ1 (π (k + 1)) s ≤
      (diam (Set.range (q 0)) + γ * max (diam (Set.range (q 0)))
        (diam (Set.range (fun p : S × A => M.reward p.1 p.2)) / (1 - γ)) + τ * C) /
          ((1 - γ) * k) := by
  have hconst : ∀ x : ℝ, diam (Set.range fun _ : S × A => x) = 0 := fun x =>
    diam_subsingleton (by rintro _ ⟨_, rfl⟩ _ ⟨_, rfl⟩; rfl)
  have h := klRegularizedValueIteration_spec hM hγ0 hγ1 hτ (ε := fun _ _ => c)
    (start_of_le hM hγ0 hγ1 hπ0).1 (start_of_le hM hγ0 hγ1 hπ0).2 hπ hq
  have hE : ∀ k, (∑ i ∈ range k, (fun _ _ => c : ℕ → S × A → ℝ) (i + 1)) =
      fun _ => (k : ℝ) * c := fun k => by
    funext p
    simp [Finset.sum_apply]
  have h1 := (h.1 k hk s).2
  have h3 := h.2.2 0 (fun k => (hconst c).le) k
  rw [hE, hconst, add_zero] at h1
  rw [add_zero] at h3
  refine h1.trans (div_le_div_of_nonneg_right ?_ (mul_pos (sub_pos.2 hγ1)
    (by exact_mod_cast hk)).le)
  nlinarith [mul_le_mul_of_nonneg_left h3 hγ0]

/-- One state, two actions, errors `(-1)^k (1, -1)`: the errors keep span `2`, yet the values
converge. -/
example {M : MDP Unit Bool ℝ} {γ τ C : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hτ : 0 < τ) {q : ℕ → Unit × Bool → ℝ} {π : ℕ → Simplex.StochasticPolicy Unit Bool}
    (hπ0 : ∀ s a, Real.exp (-C) ≤ (π 0).prob s a)
    (hπ : ∀ k s a, (π (k + 1)).prob s a = (π k).prob s a * Real.exp (q k (s, a) / τ) /
      ∑ b, (π k).prob s b * Real.exp (q k (s, b) / τ))
    (hq : ∀ k s a, q (k + 1) (s, a) = M.reward s a + γ * ∑ s', M.prob s a s' *
      (∑ b, (π (k + 1)).prob s' b * q k (s', b) - τ * ∑ b, (π (k + 1)).prob s' b *
        Real.log ((π (k + 1)).prob s' b / (π k).prob s' b)) +
          (-1) ^ (k + 1) * (if a then 1 else -1)) :
    (∀ k, 2 ≤ diam (Set.range (fun p : Unit × Bool => (-1 : ℝ) ^ k * (if p.2 then 1 else -1)))) ∧
      ∀ s, Tendsto (fun k => Simplex.stochValue M γ hM hγ0 hγ1 (π k) s) atTop
        (𝓝 (optimalValue M γ hM hγ0 hγ1 s)) := by
  have hsub : ∀ (f : Unit × Bool → ℝ) p p', f p - f p' ≤ diam (Set.range f) := fun f p p' =>
    (le_abs_self _).trans ((Real.dist_eq _ _).ge.trans
      (dist_le_diam_of_mem (Set.finite_range f).isBounded ⟨p, rfl⟩ ⟨p', rfl⟩))
  have hle : ∀ (f : Unit × Bool → ℝ), (∀ p, -1 ≤ f p ∧ f p ≤ 1) → diam (Set.range f) ≤ 2 := by
    intro f hf
    refine diam_le_of_forall_dist_le (by norm_num) ?_
    rintro _ ⟨p, rfl⟩ _ ⟨p', rfl⟩
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [(hf p).1, (hf p).2, (hf p').1, (hf p').2]
  have hsum : ∀ k, ∑ i ∈ range k, (-1 : ℝ) ^ (i + 1) = ((-1) ^ k - 1) / 2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  refine ⟨fun k => ?_, ?_⟩
  · set f : Unit × Bool → ℝ := fun p => (-1 : ℝ) ^ k * (if p.2 then 1 else -1) with hf
    have ht : f ((), true) = (-1) ^ k := by simp [hf]
    have hfa : f ((), false) = -(-1) ^ k := by simp [hf]
    have h1 := hsub f ((), true) ((), false)
    have h2 := hsub f ((), false) ((), true)
    rw [ht, hfa] at h1 h2
    rcases neg_one_pow_eq_or ℝ k with h | h <;> rw [h] at h1 h2 <;> linarith
  have h := klRegularizedValueIteration_spec hM hγ0 hγ1 hτ
    (ε := fun k p => (-1) ^ k * (if p.2 then 1 else -1))
    (start_of_le hM hγ0 hγ1 hπ0).1 (start_of_le hM hγ0 hγ1 hπ0).2 hπ hq
  refine h.2.1 (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_const_div_atTop_nhds_zero_nat 2) (fun k => ?_) (fun k => ?_))
  · exact div_nonneg (by simpa using hsub _ ((), true) ((), true)) (Nat.cast_nonneg _)
  · refine div_le_div_of_nonneg_right (hle _ fun p => ?_) (Nat.cast_nonneg _)
    rw [Finset.sum_apply, ← Finset.sum_mul, hsum]
    have h2 : |((-1 : ℝ) ^ k - 1) / 2| ≤ 1 := by
      rcases neg_one_pow_eq_or ℝ k with h | h <;> rw [h] <;> norm_num
    split_ifs <;> constructor <;> nlinarith [abs_le.1 h2]

end CSLibExtTest.Algorithms.Lean.MDP.KLRegularizedValueIteration
