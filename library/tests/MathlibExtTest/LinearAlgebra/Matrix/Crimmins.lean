/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.Crimmins
import Mathlib.LinearAlgebra.Matrix.Notation

open Matrix

namespace MathlibExtTest.LinearAlgebra.Matrix.Crimmins

-- For a rank-at-most-one triangular matrix, the cubic test becomes one scalar equality. It
-- admits non-self-adjoint examples, but rules out every nonzero strictly upper triangular one.
example (a z : ℂ) : let T := !![a, z; 0, 0]
    (∃ P Q : Matrix (Fin 2) (Fin 2) ℂ, IsStarProjection P ∧ IsStarProjection Q ∧ T = P * Q) ↔
      a = (Complex.normSq a + Complex.normSq z : ℝ) := by
  intro T
  let s : ℂ := ↑(Complex.normSq a + Complex.normSq z)
  have hTT : T * Tᴴ = !![s, 0; 0, 0] := by
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply]
    fin_cases i <;> fin_cases j <;> simp [T, s, Complex.mul_conj]
  have left : T ^ 2 = a • T := by
    ext i j
    simp only [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> simp [T]
  have right : T * Tᴴ * T = s • T := by
    rw [hTT]; ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> simp [T]
  rw [exists_isStarProjection_mul_iff, left, right]
  change a • T = s • T ↔ a = s
  constructor
  · intro he
    by_cases ht : T = 0
    · have ha : a = 0 := congrFun (congrFun ht 0) 0
      have hz : z = 0 := congrFun (congrFun ht 0) 1
      simp [s, ha, hz]
    · exact (smul_left_injective ℂ ht) he
  · intro he; rw [he]

-- Project onto the diagonal line, then onto the first coordinate axis. The product is not
-- Hermitian; reversing even these concrete factors therefore changes the matrix.
example : let P : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, 0]
    let Q : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun _ _ ↦ 1 / 2
    let T := P * Q
    T = T.colProjection * Tᴴ.colProjection ∧ ¬ T.IsHermitian := by
  intro P Q T
  have hp : IsStarProjection P := by
    rw [isStarProjection_iff']; constructor
    · ext i j; fin_cases i <;> fin_cases j <;> norm_num [P, Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j; fin_cases i <;> fin_cases j <;> norm_num [P, star_eq_conjTranspose, diagonal_apply]
  have hq : IsStarProjection Q := by
    rw [isStarProjection_iff']; constructor
    · ext i j; norm_num [Q, Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j; norm_num [Q, star_eq_conjTranspose]
  refine ⟨T.eq_colProjection_mul_of_sq_eq ((exists_isStarProjection_mul_iff T).mp
    ⟨P, Q, hp, hq, rfl⟩), ?_⟩
  intro h
  have he := congrFun (congrFun h.eq 1) 0
  norm_num [T, P, Q, conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply] at he

end MathlibExtTest.LinearAlgebra.Matrix.Crimmins
