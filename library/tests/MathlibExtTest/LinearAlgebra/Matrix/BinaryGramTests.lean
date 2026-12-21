/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.BinaryGram
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-!
# Tests: Binary Gram factorization
-/

namespace MathlibExtTest

open scoped Matrix

-- In dimension zero, the empty diagonal and identity matrix give the factorization.
example (A : Matrix (Fin 0) (Fin 0) (ZMod 2)) :
    ∃ (d : Fin 0 → ZMod 2) (M : Matrix (Fin 0) (Fin 0) (ZMod 2)),
      M.IsLowerTriangular ∧ (∀ i, M i i = 1) ∧ IsUnit M ∧ A + Matrix.diagonal d = M * Mᵀ := by
  exact ⟨0, 1, (by intro i; exact i.elim0), (fun i ↦ i.elim0), isUnit_one, Subsingleton.elim _ _⟩

-- The public theorem also applies to an arbitrary empty matrix.
example (A : Matrix (Fin 0) (Fin 0) (ZMod 2)) :
    ∃ (d : Fin 0 → ZMod 2) (M : Matrix (Fin 0) (Fin 0) (ZMod 2)),
      M.IsLowerTriangular ∧ (∀ i, M i i = 1) ∧ IsUnit M ∧ A + Matrix.diagonal d = M * Mᵀ :=
  A.exists_diagonal_add_eq_mul_transpose (Matrix.IsSymm.ext fun i _ ↦ i.elim0)

-- The first column contributes 1 at (2, 1), so the factor needs another 1 there
-- to cancel it. The diagonal correction is (1, 0, 1).
example :
    ∃ (d : Fin 3 → ZMod 2) (M : Matrix (Fin 3) (Fin 3) (ZMod 2)),
      M.IsLowerTriangular ∧ (∀ i, M i i = 1) ∧ IsUnit M ∧
      !![0, 1, 1; 1, 0, 0; 1, 0, 0] + Matrix.diagonal d = M * Mᵀ := by
  let M : Matrix (Fin 3) (Fin 3) (ZMod 2) := !![1, 0, 0; 1, 1, 0; 1, 1, 1]
  let N : Matrix (Fin 3) (Fin 3) (ZMod 2) := !![1, 0, 0; 1, 1, 0; 0, 1, 1]
  refine ⟨![1, 0, 1], M, ?_, ?_, ⟨⟨M, N, ?_, ?_⟩, rfl⟩, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
  · intro i
    fin_cases i <;> decide
  · decide
  · decide
  · decide

-- In the same fixture, retain all the factor properties and recover the trailing entry.
example :
    ∃ (d : Fin 3 → ZMod 2) (M : Matrix (Fin 3) (Fin 3) (ZMod 2)),
      M.IsLowerTriangular ∧ (∀ i, M i i = 1) ∧ IsUnit M ∧
      !![0, 1, 1; 1, 0, 0; 1, 0, 0] + Matrix.diagonal d = M * Mᵀ ∧ (M * Mᵀ) 2 1 = 0 := by
  let A : Matrix (Fin 3) (Fin 3) (ZMod 2) := !![0, 1, 1; 1, 0, 0; 1, 0, 0]
  have hA : A.IsSymm := by decide
  obtain ⟨d, M, hLower, hDiag, hUnit, hGram⟩ := A.exists_diagonal_add_eq_mul_transpose hA
  refine ⟨d, M, hLower, hDiag, hUnit, hGram, ?_⟩
  rw [← hGram, Matrix.add_apply, Matrix.diagonal_apply_ne d (by decide : (2 : Fin 3) ≠ 1), add_zero]
  rfl

-- No unit-diagonal lower triangular factor can give the uncorrected alternating matrix:
-- its first row is (1, 0), so the top-left entry of its Gram matrix is 1, not 0.
example (M : Matrix (Fin 2) (Fin 2) (ZMod 2)) (hLower : M.IsLowerTriangular)
    (hDiag : ∀ i, M i i = 1) : M * Mᵀ ≠ !![0, 1; 1, 0] := by
  intro hGram
  have h00 := congrFun (congrFun hGram (0 : Fin 2)) (0 : Fin 2)
  have h01 : M 0 1 = 0 := hLower (by decide)
  simp [Matrix.mul_apply, Fin.sum_univ_two, hDiag 0, h01] at h00

-- A client uses the theorem to retain the off-diagonal entry with an invertible factor.
example : ∃ M : Matrix (Fin 2) (Fin 2) (ZMod 2), IsUnit M ∧ (M * Mᵀ) 0 1 = 1 := by
  let A : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![0, 1; 1, 0]
  have hA : A.IsSymm := by decide
  obtain ⟨d, M, _, _, hUnit, hGram⟩ := A.exists_diagonal_add_eq_mul_transpose hA
  refine ⟨M, hUnit, ?_⟩
  rw [← hGram, Matrix.add_apply, Matrix.diagonal_apply_ne d (by decide : (0 : Fin 2) ≠ 1), add_zero]
  rfl

end MathlibExtTest
