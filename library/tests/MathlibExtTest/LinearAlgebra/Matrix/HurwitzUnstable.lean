/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.HurwitzUnstable
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-! # Tests for Hurwitz-unstable and D-unstable matrices

The $1 \times 1$ matrices $(1)$ and $(2)$ are Hurwitz-unstable, the first also D-unstable, and
$(-1)$ is not. A positive real eigenvalue is found from the sign of the determinant for the
$3 \times 3$ identity (odd size) and for the $2 \times 2$ exchange matrix (even size). The empty
matrix is not Hurwitz-unstable. -/

open Matrix

namespace MathlibExtTest.LinearAlgebra.Matrix.HurwitzUnstable

/-- The matrix $(1)$ is Hurwitz-unstable. -/
theorem isHurwitzUnstable_one : (!![1] : Matrix (Fin 1) (Fin 1) ℝ).IsHurwitzUnstable := by
  obtain ⟨μ, hμ, h⟩ :=
    exists_pos_mem_spectrum_of_neg_one_pow_succ_mul_det_pos (A := !![(1 : ℝ)]) (by simp)
  exact isHurwitzUnstable_of_pos_mem_spectrum hμ h

/-- The matrix $(1)$ is D-unstable. -/
example : (!![1] : Matrix (Fin 1) (Fin 1) ℝ).IsDUnstable :=
  isHurwitzUnstable_one.isDUnstable

/-- Odd size: the $3 \times 3$ identity has a positive real eigenvalue. -/
example : ∃ μ : ℝ, 0 < μ ∧ μ ∈ spectrum ℝ (1 : Matrix (Fin 3) (Fin 3) ℝ) :=
  exists_pos_mem_spectrum_of_neg_one_pow_succ_mul_det_pos (by norm_num)

/-- Even size: the $2 \times 2$ exchange matrix has a positive real eigenvalue. -/
example : ∃ μ : ℝ, 0 < μ ∧ μ ∈ spectrum ℝ !![(0 : ℝ), 1; 1, 0] :=
  exists_pos_mem_spectrum_of_neg_one_pow_succ_mul_det_pos (by norm_num [det_fin_two])

/-- The matrix $(2)$ is Hurwitz-unstable. -/
example : (!![2] : Matrix (Fin 1) (Fin 1) ℝ).IsHurwitzUnstable := by
  by_contra h
  have := neg_one_pow_mul_det_nonneg_of_not_isHurwitzUnstable h
  simp at this
  linarith

/-- The matrix $(-1)$ is not Hurwitz-unstable. -/
theorem not_isHurwitzUnstable_neg_one :
    ¬ (!![-1] : Matrix (Fin 1) (Fin 1) ℝ).IsHurwitzUnstable := by
  rintro ⟨μ, hμ, hre⟩
  rw [mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, eval_charpoly, det_fin_one] at hμ
  have hμ' : μ = -1 := by
    simp at hμ
    linear_combination hμ
  rw [hμ'] at hre
  norm_num at hre

/-- The characteristic polynomial of the matrix $(-1)$ is positive at $2$. -/
example : 0 < (!![-1] : Matrix (Fin 1) (Fin 1) ℝ).charpoly.eval 2 :=
  eval_charpoly_pos_of_not_isHurwitzUnstable not_isHurwitzUnstable_neg_one two_pos

/-- The empty matrix is not Hurwitz-unstable. -/
example (A : Matrix (Fin 0) (Fin 0) ℝ) : ¬ A.IsHurwitzUnstable :=
  not_isHurwitzUnstable_of_isEmpty A

end MathlibExtTest.LinearAlgebra.Matrix.HurwitzUnstable
