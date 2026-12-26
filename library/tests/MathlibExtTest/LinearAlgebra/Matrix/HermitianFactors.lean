/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.HermitianFactors
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.Ring.Semiconj

open Matrix Complex Polynomial

namespace MathlibExtTest.LinearAlgebra.Matrix.HermitianFactors

private abbrev HasFactors {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :=
  ∃ H K : Matrix (Fin n) (Fin n) ℂ, IsUnit H ∧ H.IsHermitian ∧ K.IsHermitian ∧ A = H * K

-- The singular, non-Hermitian nilpotent Jordan block is similar to its adjoint. The first
-- factor is the coordinate interchange and the second is a singular orthogonal projection.
example : let A : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
    ¬ IsUnit A ∧ ¬ A.IsHermitian ∧
      ∃ P : (Matrix (Fin 2) (Fin 2) ℂ)ˣ, (↑P⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) * A * P.val = Aᴴ := by
  intro A
  have f : HasFactors A := by
    refine ⟨!![0, 1; 1, 0], !![0, 0; 0, 1], ?_, ?_, ?_, ?_⟩
    · rw [isUnit_iff_isUnit_det]; norm_num [det_fin_two]
    · apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [conjTranspose_apply]
    · apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [conjTranspose_apply]
    · apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
        simp [A, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨by rw [isUnit_iff_isUnit_det]; norm_num [A, det_fin_two], ?_,
    (similar_conjTranspose_iff_hermitian_factors A).mpr f⟩
  intro sh; have e := congrFun (congrFun sh.eq 0) 1
  norm_num [A, conjTranspose_apply] at e

private abbrev M := Matrix (Fin 4) (Fin 4) ℂ
private def defect : M := !![I, 1, 0, 0; 0, I, 0, 0; 0, 0, -I, 0; 0, 0, 0, -I]
private def obstruction (T : M) := (T ^ 2 + 1) * (T - I • (1 : M))

-- The characteristic polynomial is real, but the Jordan blocks for i and -i have different
-- sizes. A polynomial annihilates this matrix without annihilating its adjoint.
example : defect.charpoly = (X ^ 2 + 1) ^ 2 ∧ ¬ HasFactors defect := by
  constructor
  · have tri : defect.IsUpperTriangular := by
      intro i j hij; fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)
    calc defect.charpoly = ((X - C I) * (X + C I)) ^ 2 := by
           rw [charpoly_of_isUpperTriangular _ tri]; simp [Fin.prod_univ_succ, defect]; ring
         _ = _ := by rw [mul_comm (X - C I), ← sq_sub_sq, ← C_pow, I_sq]; simp
  · intro f; obtain ⟨P, e⟩ := (similar_conjTranspose_iff_hermitian_factors defect).mpr f
    have inter : SemiconjBy P.val defectᴴ defect := by
      change P.val * defectᴴ = defect * P.val; rw [← e]; simp [← Matrix.mul_assoc]
    have scalar : Commute P.val (I • (1 : M)) := by
      change _ * _ = _ * _; simp
    have ob := ((inter.pow_right 2).add_right (Commute.one_right P.val)).mul_right
      (inter.sub_right scalar)
    change P.val * obstruction defectᴴ = obstruction defect * P.val at ob
    have z : obstruction defect = 0 := by
      apply Matrix.ext; intro i j
      simp only [obstruction, sq, Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, Fin.sum_univ_succ, smul_eq_mul]
      fin_cases i <;> fin_cases j <;> norm_num [defect, Matrix.one_apply, I_mul_I]
    have z' : obstruction defectᴴ = 0 := P.isUnit.mul_left_cancel (by simpa [z] using ob)
    have bad := congrFun (congrFun z' 1) 0
    change obstruction defectᴴ 1 0 = 0 at bad
    simp only [obstruction, sq, Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, Fin.sum_univ_succ, smul_eq_mul, Matrix.conjTranspose_apply] at bad
    norm_num [defect, Matrix.one_apply, I_mul_I, RCLike.star_def] at bad
    have im := congrArg Complex.im bad
    norm_num at im

end MathlibExtTest.LinearAlgebra.Matrix.HermitianFactors
