/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.BernsteinBonusMonotone

/-!
# Tests for the monotonicity of optimistic backups with a Bernstein bonus

* The maximum is needed: for the weights `(1/2, 1/2)`, `v = (0, 1) ≤ w = (1, 1)` and `k > 1`, the
  mean plus `k` times the standard deviation is `1/2 + k/2` at `v` and `1` at `w`, so it decreases.
* The same functions with `c₁ = c₂ = 1`, `a = 2` and `H = 1`: the backups are `9/2` and `5`, in
  the order the theorem gives.
* The lower bound `0 ≤ v` is needed: for `v = (-10, 0) ≤ w = (0, 0)`, `c₁ = c₂ = 1`, `a = 2` and
  `H = 1/100`, the backup is `5` at `v` and `1/25` at `w`.
* The condition `c₁ ^ 2 ≤ c₂` is needed: for the weights `(4/5, 1/5)`, `v = (1, 0) ≤ w = (1, 1/4)`,
  `c₁ = 1`, `c₂ = 1/2`, `a = 3/5` and `H = 1`, the backup is `26/25` at `v` and `103/100` at `w`.
* With the exact transition probabilities, no bonus (`a = 0`) and `c₁ = c₂ = 0`, the optimal values
  of a tabular episodic MDP are a run of optimistic value iteration whose bonus condition holds with
  equality, so the second theorem applies to them.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.BernsteinBonusMonotone

open Finset Cslib.Algorithms.Lean.MarkovDecision

/-- The weights `(1/2, 1/2)` on two points. -/
private noncomputable def half : Fin 2 → ℝ := fun _ ↦ 1 / 2

/-- The function `(0, 1)`. -/
def v₀ : Fin 2 → ℝ := ![0, 1]

/-- The function `(1, 1)`. -/
private def w₀ : Fin 2 → ℝ := ![1, 1]

theorem sqrt_var_v₀ : √(∑ s, half s * v₀ s ^ 2 - (∑ s, half s * v₀ s) ^ 2) = 1 / 2 := by
  rw [show ∑ s, half s * v₀ s ^ 2 - (∑ s, half s * v₀ s) ^ 2 = (1 / 2) ^ 2 by
    simp [half, v₀, Fin.sum_univ_two]; norm_num]
  exact Real.sqrt_sq (by norm_num)

theorem sqrt_var_w₀ : √(∑ s, half s * w₀ s ^ 2 - (∑ s, half s * w₀ s) ^ 2) = 0 := by
  rw [show ∑ s, half s * w₀ s ^ 2 - (∑ s, half s * w₀ s) ^ 2 = 0 by
    simp [half, w₀, Fin.sum_univ_two]; norm_num, Real.sqrt_zero]

/-- The mean plus `k > 1` times the standard deviation decreases from `v = (0, 1)` to
`w = (1, 1)`. -/
example {k : ℝ} (hk : 1 < k) :
    ∑ s, half s * w₀ s + k * √(∑ s, half s * w₀ s ^ 2 - (∑ s, half s * w₀ s) ^ 2) <
      ∑ s, half s * v₀ s + k * √(∑ s, half s * v₀ s ^ 2 - (∑ s, half s * v₀ s) ^ 2) := by
  rw [sqrt_var_v₀, sqrt_var_w₀]
  simp only [half, v₀, w₀, Fin.sum_univ_two]
  norm_num
  linarith

/-- With `c₁ = c₂ = 1`, `a = 2` and `H = 1`, the backups are `9/2` at `v` and `5` at `w`, and the
theorem orders them. -/
example : bernsteinBackup half 2 1 1 1 v₀ = 9 / 2 ∧ bernsteinBackup half 2 1 1 1 w₀ = 5 ∧
    bernsteinBackup half 2 1 1 1 v₀ ≤ bernsteinBackup half 2 1 1 1 w₀ := by
  refine ⟨?_, ?_, bernsteinBackup_mono (fun _ ↦ by norm_num [half]) (by norm_num)
    (fun s ↦ by fin_cases s <;> simp [v₀]) (fun s ↦ by fin_cases s <;> simp [v₀, w₀])
    (fun s ↦ by fin_cases s <;> simp [v₀])⟩
  · rw [bernsteinBackup, sqrt_var_v₀]
    simp only [half, v₀, Fin.sum_univ_two]
    norm_num
  · rw [bernsteinBackup, sqrt_var_w₀]
    simp only [half, w₀, Fin.sum_univ_two]
    norm_num

/-- The lower bound `0 ≤ v` is needed: for `v = (-10, 0) ≤ w = (0, 0)`, `c₁ = c₂ = 1`, `a = 2` and
`H = 1/100`, the backups are `5` at `v` and `1/25` at `w`. -/
example : bernsteinBackup half 2 (1 / 100) 1 1 ![-10, 0] = 5 ∧
    bernsteinBackup half 2 (1 / 100) 1 1 ![0, 0] = 1 / 25 := by
  have h : √(∑ s, half s * (![-10, 0] : Fin 2 → ℝ) s ^ 2 -
      (∑ s, half s * (![-10, 0] : Fin 2 → ℝ) s) ^ 2) = 5 := by
    rw [show ∑ s, half s * (![-10, 0] : Fin 2 → ℝ) s ^ 2 -
        (∑ s, half s * (![-10, 0] : Fin 2 → ℝ) s) ^ 2 = 5 ^ 2 by
      simp [half, Fin.sum_univ_two]; norm_num]
    exact Real.sqrt_sq (by norm_num)
  constructor
  · rw [bernsteinBackup, h]
    simp only [half, Fin.sum_univ_two]
    norm_num
  · simp [bernsteinBackup, half]
    norm_num

/-- The condition `c₁ ^ 2 ≤ c₂` is needed: for the weights `(4/5, 1/5)`,
`v = (1, 0) ≤ w = (1, 1/4)`, `c₁ = 1`, `c₂ = 1/2`, `a = 3/5` and `H = 1`, the backups are `26/25`
at `v` and `103/100` at `w`. -/
example : bernsteinBackup ![4 / 5, 1 / 5] (3 / 5) 1 1 (1 / 2) ![1, 0] = 26 / 25 ∧
    bernsteinBackup ![4 / 5, 1 / 5] (3 / 5) 1 1 (1 / 2) ![1, 1 / 4] = 103 / 100 := by
  have h1 : √(∑ s, (![4 / 5, 1 / 5] : Fin 2 → ℝ) s * (![1, 0] : Fin 2 → ℝ) s ^ 2 -
      (∑ s, (![4 / 5, 1 / 5] : Fin 2 → ℝ) s * (![1, 0] : Fin 2 → ℝ) s) ^ 2) = 2 / 5 := by
    rw [show ∑ s, (![4 / 5, 1 / 5] : Fin 2 → ℝ) s * (![1, 0] : Fin 2 → ℝ) s ^ 2 -
        (∑ s, (![4 / 5, 1 / 5] : Fin 2 → ℝ) s * (![1, 0] : Fin 2 → ℝ) s) ^ 2 = (2 / 5) ^ 2 by
      simp [Fin.sum_univ_two]; norm_num]
    exact Real.sqrt_sq (by norm_num)
  have h2 : √(∑ s, (![4 / 5, 1 / 5] : Fin 2 → ℝ) s * (![1, 1 / 4] : Fin 2 → ℝ) s ^ 2 -
      (∑ s, (![4 / 5, 1 / 5] : Fin 2 → ℝ) s * (![1, 1 / 4] : Fin 2 → ℝ) s) ^ 2) = 3 / 10 := by
    rw [show ∑ s, (![4 / 5, 1 / 5] : Fin 2 → ℝ) s * (![1, 1 / 4] : Fin 2 → ℝ) s ^ 2 -
        (∑ s, (![4 / 5, 1 / 5] : Fin 2 → ℝ) s * (![1, 1 / 4] : Fin 2 → ℝ) s) ^ 2 = (3 / 10) ^ 2 by
      simp [Fin.sum_univ_two]; norm_num]
    exact Real.sqrt_sq (by norm_num)
  constructor
  · rw [bernsteinBackup, h1]
    simp [Fin.sum_univ_two]
    norm_num
  · rw [bernsteinBackup, h2]
    simp [Fin.sum_univ_two]
    norm_num

section ExactModel

variable {S A : Type*} [Fintype S] [Finite A] {H : ℕ} (M : CountableEpisodicMDP S A H)

/-- With the exact transition probabilities and no bonus, the backup is `∑_y P_h(y | x, a) v(y)`. -/
theorem bernsteinBackup_exact (h : Fin H) (x : S) (a : A) (v : S → ℝ) :
    bernsteinBackup (fun y ↦ (M.trans h x a y).toReal) 0 H 0 0 v =
      ∑ y, (M.trans h x a y).toReal * v y := by
  simp [bernsteinBackup]

/-- The optimal values satisfy the recursion of optimistic value iteration with the exact model. -/
theorem optimalActionValue_eq_min (h : Fin H) (x : S) (a : A) :
    M.optimalActionValue h x a = min (H : ℝ) (M.reward h x a +
      bernsteinBackup (fun y ↦ (M.trans h x a y).toReal) 0 H 0 0 (M.optimalValue h.succ)) := by
  obtain ⟨-, hQ, hV, -⟩ := M.optimalValue_bellman
  rw [bernsteinBackup_exact, ← hQ, min_eq_right]
  refine (le_ciSup (Set.finite_range _).bddAbove a).trans ?_
  rw [← hV]
  exact Real.iSup_le (fun π ↦ (M.value_mem_Icc π _ x).2.trans (sub_le_self _ (Nat.cast_nonneg _)))
    (Nat.cast_nonneg H)

/-- The second theorem applies to the optimal values, with the exact model and no bonus. -/
example : (∀ h x, M.optimalValue h x ≤ M.optimalValue h x) ∧
    ∀ h x a, M.optimalActionValue h x a ≤ M.optimalActionValue h x a :=
  M.optimalValue_le_of_bernsteinBackup (fun h x a y ↦ (M.trans h x a y).toReal)
    (fun _ _ _ _ ↦ ENNReal.toReal_nonneg) (fun _ _ _ ↦ 0) (by norm_num)
    M.optimalValue M.optimalActionValue M.optimalValue_last
    (optimalActionValue_eq_min M) M.optimalValue_castSucc
    (fun h x a ↦ (bernsteinBackup_exact M h x a _).ge)

end ExactModel

end CSLibExtTest.Algorithms.Lean.MDP.BernsteinBonusMonotone
