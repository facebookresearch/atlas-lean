/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.IntervalPredictor
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Tests for interval predictors of positive discrete-time systems. -/

open IntervalPredictor Matrix

namespace MathlibExtTest.Dynamics.IntervalPredictor

/-- The positive part of a matrix with a negative entry. -/
example : (!![1, -2; 3, 0] : Matrix (Fin 2) (Fin 2) ℚ).map (max 0) = !![1, 0; 3, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

/-- The interval bound of `Matrix.mulVec_mem_Icc` on a concrete matrix: for
`x ∈ [(0, -1), (1, 1)]`, the first coordinate `x₀ - 2 x₁` of `A x` lies in `[-2, 3]`. -/
example (x : Fin 2 → ℚ) (hlo : ![0, -1] ≤ x) (hhi : x ≤ ![1, 1]) :
    -2 ≤ (!![1, -2; 3, 0] *ᵥ x) 0 ∧ (!![1, -2; 3, 0] *ᵥ x) 0 ≤ 3 := by
  obtain ⟨h₁, h₂⟩ := Matrix.mulVec_mem_Icc !![1, -2; 3, 0] hlo hhi
  have h₁ := h₁ 0
  have h₂ := h₂ 0
  simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
    Matrix.sub_apply] at h₁ h₂
  norm_num at h₁ h₂ ⊢
  exact ⟨h₁, h₂⟩

/-- A lower predictor for `x (t + 1) = x t / 2 + 1 / 2` with `a, d ∈ [1 / 4, 3 / 4]`, started
at `1 / 2`. -/
private def lowerRec : ℕ → ℚ
  | 0 => 1 / 2
  | t + 1 => 1 / 4 * lowerRec t + 1 / 4

/-- An upper predictor for the same system, started at `2`. -/
private def upperRec : ℕ → ℚ
  | 0 => 2
  | t + 1 => 3 / 4 * upperRec t + 3 / 4

/-- The scalar predictor encloses the constant trajectory `1` of `x (t + 1) = x t / 2 + 1 / 2`
for parameter intervals `a ∈ [1 / 4, 3 / 4]` and `d ∈ [1 / 4, 3 / 4]`. -/
example (t : ℕ) : (1 : ℚ) ∈ Set.Icc (lowerRec t) (upperRec t) :=
  scalar_mem_Icc (x := fun _ => 1) (a := fun _ => 1 / 2) (d := fun _ => 1 / 2)
    (aLo := fun _ => 1 / 4) (aHi := fun _ => 3 / 4) (dLo := fun _ => 1 / 4)
    (dHi := fun _ => 3 / 4) (fun _ => by norm_num) (fun _ => zero_le_one)
    (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num) (by norm_num [lowerRec])
    (by norm_num [lowerRec, upperRec]) (fun _ => rfl) (fun _ => rfl) t

/-- The same predictor is bounded: `aHi t = 3 / 4 = 1 - 1 / 4`. -/
example : ∃ C, ∀ t, |lowerRec t| ≤ C ∧ |upperRec t| ≤ C :=
  scalar_bounded (ε := 1 / 4) (M := 3 / 4) (aLo := fun _ => 1 / 4) (aHi := fun _ => 3 / 4)
    (dLo := fun _ => 1 / 4) (dHi := fun _ => 3 / 4) (by norm_num) (by norm_num)
    (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
    (fun _ => by norm_num [abs_of_nonneg]) (fun _ => by norm_num [abs_of_nonneg]) (fun _ => rfl)
    (fun _ => rfl)

end MathlibExtTest.Dynamics.IntervalPredictor
