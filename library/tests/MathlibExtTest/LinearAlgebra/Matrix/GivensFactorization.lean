/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.GivensFactorization
import Mathlib.Tactic.NormNum

/-! # Tests for coordinate-plane rotations -/

open Matrix Matrix.GivensRotation

-- The first and third coordinates rotate; the intervening coordinate stays fixed.
example (a b c : ℝ) :
    (⟨0, 2, by decide, 0, 1, by norm_num⟩ : GivensRotation 3).toMatrix *ᵥ ![a, b, c] =
      ![c, b, -a] := by
  ext k
  fin_cases k <;> simp [toMatrix, Matrix.updateRow_mulVec, dotProduct, Matrix.one_apply]

-- The first coordinate is the positive norm, not just one of the two signed square roots.
example : ∃ l : List (GivensRotation 2), l.length = 1 ∧
    (l.map toMatrix).prod *ᵥ ![-3, -4] = Pi.single 0 5 := by
  have h : Real.sqrt ((3 : ℝ) ^ 2 + 4 ^ 2) = 5 := by
    rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
  simpa [Fin.sum_univ_two, h] using
    exists_givens_prod_mulVec (n := 0) (![-3, -4] : Fin 2 → ℝ)

-- No rank assumption is needed to clear a subdiagonal entry.
example : ∃ l : List (GivensRotation 2), l.length ≤ 1 ∧
    let B := (l.map toMatrix).prod * !![0, 0; -2, 0]
    B 1 0 = 0 ∧ 0 ≤ B 0 0 := by
  obtain ⟨l, hl, hu, hd⟩ := exists_givens_prod_mul_isUpperTriangular !![0, 0; -2, 0]
  exact ⟨l, hl, hu (by decide : (0 : Fin 2) < 1), hd 0 (by decide)⟩

-- A half turn is special orthogonal even though its diagonal entries are both negative.
example : ∃ l : List (GivensRotation 2), l.length ≤ 1 ∧
    (l.map toMatrix).prod = !![-1, 0; 0, -1] := by
  apply exists_givens_prod_of_mem_specialOrthogonalGroup
  norm_num [of_mem_specialOrthogonalGroup_fin_two_iff]

-- There is no plane in dimension one, and the factorization uses no factors.
example {A : Matrix (Fin 1) (Fin 1) ℝ} (h : A ∈ specialOrthogonalGroup (Fin 1) ℝ) : A = 1 := by
  obtain ⟨l, hl, rfl⟩ := exists_givens_prod_of_mem_specialOrthogonalGroup h
  have : l = [] := List.length_eq_zero_iff.mp (by simpa using hl)
  simp [this]
