/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.PMatrix

/-! Tests for P-matrices and P₀-matrices: the identity is a P-matrix, the zero matrix is a
P₀-matrix but not a P-matrix, and a P₀-matrix plus a positive multiple of the identity is a
P-matrix. -/

open Matrix

namespace MathlibExtTest.LinearAlgebra.Matrix.PMatrix

/-- The identity matrix is a P-matrix: every principal submatrix of `1` is again `1`, with
determinant `1 > 0`. -/
example : IsPMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  intro ι' _ _ f hf
  have heq : (1 : Matrix (Fin 2) (Fin 2) ℝ).submatrix f f = (1 : Matrix ι' ι' ℝ) := by
    ext i j
    by_cases h : i = j
    · simp [h, Matrix.submatrix_apply, Matrix.one_apply]
    · simp [h, Matrix.submatrix_apply, hf.ne h]
  rw [heq]
  simp

/-- The zero matrix is a P₀-matrix (every principal minor, including the full determinant, is
`0 ≥ 0`) but not a (strict) P-matrix (the `1 × 1` minor `0` is not `> 0`). -/
example :
    IsP0Matrix (0 : Matrix (Fin 2) (Fin 2) ℝ) ∧ ¬ IsPMatrix (0 : Matrix (Fin 2) (Fin 2) ℝ) := by
  constructor
  · intro ι' _ _ f hf
    have heq : (0 : Matrix (Fin 2) (Fin 2) ℝ).submatrix f f = (0 : Matrix ι' ι' ℝ) := by
      ext i j; simp
    rw [heq]
    rcases isEmpty_or_nonempty ι' with h | h
    · simp [Matrix.det_isEmpty]
    · rw [Matrix.det_eq_zero_of_row_eq_zero (Classical.arbitrary ι') (by simp)]
  · intro hP
    have := hP Unit (fun _ => (0 : Fin 2)) (fun a b _ => Subsingleton.elim a b)
    simp at this

/-- A P₀-matrix (here, the zero matrix) plus a positive multiple of the identity is a strict
P-matrix. -/
example :
    IsPMatrix ((0 : Matrix (Fin 1) (Fin 1) ℝ) + (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  have h0 : IsP0Matrix (0 : Matrix (Fin 1) (Fin 1) ℝ) := by
    intro ι' _ _ f hf
    have heq : (0 : Matrix (Fin 1) (Fin 1) ℝ).submatrix f f = (0 : Matrix ι' ι' ℝ) := by
      ext i j; simp
    rw [heq]
    rcases isEmpty_or_nonempty ι' with h | h
    · simp [Matrix.det_isEmpty]
    · rw [Matrix.det_eq_zero_of_row_eq_zero (Classical.arbitrary ι') (by simp)]
  exact h0.add_smul_one_isPMatrix one_pos

/-- A matrix whose `Finset`-indexed principal minors are all nonnegative (here, the zero
matrix) is a P₀-matrix. -/
example : IsP0Matrix (0 : Matrix (Fin 2) (Fin 2) ℝ) := by
  apply isP0Matrix_of_forall_finset
  intro I
  have heq : (0 : Matrix (Fin 2) (Fin 2) ℝ).submatrix (fun i : I => (i : Fin 2))
      (fun i : I => (i : Fin 2)) = (0 : Matrix I I ℝ) := by
    ext i j; simp
  rw [heq]
  rcases isEmpty_or_nonempty I with h | h
  · simp [Matrix.det_isEmpty]
  · rw [Matrix.det_eq_zero_of_row_eq_zero (Classical.arbitrary I) (by simp)]

end MathlibExtTest.LinearAlgebra.Matrix.PMatrix
