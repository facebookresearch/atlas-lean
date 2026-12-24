/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.TwoPositiveFactors
import Mathlib.LinearAlgebra.Matrix.Notation

open Matrix
open scoped ComplexOrder

namespace MathlibExtTest.LinearAlgebra.Matrix.TwoPositiveFactors

private abbrev M := Matrix (Fin 2) (Fin 2) ℂ
private abbrev Factors (A : M) := ∃ P Q : M, P.PosSemidef ∧ Q.PosSemidef ∧ A = P * Q

-- Both factors really can be singular: the product of the projection onto the first axis
-- and the all-ones Gram matrix is singular, non-Hermitian, and diagonalizable.
private def P : M := !![1, 0; 0, 0]
private def Q : M := !![1, 1; 1, 1]
private def A : M := !![1, 1; 0, 0]

example : ¬ IsUnit P ∧ ¬ IsUnit Q ∧ ¬ IsUnit A ∧ ¬ A.IsHermitian ∧
    ∃ (S : Mˣ) (d : Fin 2 → ℝ), (∀ i, 0 ≤ d i) ∧
      (↑S⁻¹ : M) * A * S.val = diagonal (fun i ↦ (d i : ℂ)) := by
  have p : P = Pᴴ * P := by
    apply Matrix.ext; intro i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [P, conjTranspose_apply]
  let R : M := !![1, 1; 0, 0]
  have q : Q = Rᴴ * R := by
    apply Matrix.ext; intro i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [Q, R, conjTranspose_apply]
  have prod : A = P * Q := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, P, Q]
  refine ⟨?_, ?_, ?_, ?_, (exists_posSemidef_factors_iff A).mp
    ⟨P, Q, p ▸ posSemidef_conjTranspose_mul_self P, q ▸ posSemidef_conjTranspose_mul_self R, prod⟩⟩
  · rw [isUnit_iff_isUnit_det]; norm_num [P, det_fin_two]
  · rw [isUnit_iff_isUnit_det]; norm_num [Q, det_fin_two]
  · rw [isUnit_iff_isUnit_det]; norm_num [A, det_fin_two]
  · intro h; have e := congrFun (congrFun h.eq 0) 1
    norm_num [A, conjTranspose_apply] at e

-- A nonzero nilpotent Jordan block has only eigenvalue zero, but no two PSD factors.
example : let N : M := !![0, 1; 0, 0]; ¬ Factors N := by
  intro N f; obtain ⟨S, d, _, h⟩ := (exists_posSemidef_factors_iff N).mp f
  have sqN : N * N = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [N]
  have g := congrArg (fun X : M ↦ X * X) h.symm
  have z : diagonal (fun i ↦ (d i : ℂ) * d i) = (0 : M) := by
    simpa only [diagonal_mul_diagonal, Matrix.mul_assoc, Units.mul_inv_cancel_left,
      ← Matrix.mul_assoc N, sqN, Matrix.zero_mul, Matrix.mul_zero] using g
  have zero (i) : d i = 0 := by
    have e := congrFun (congrFun z i) i; simpa using e
  have zeroN := congrArg (fun X : M ↦ S.val * X * (↑S⁻¹ : M)) h
  have eN : N = 0 := by simpa [zero, Matrix.mul_assoc] using zeroN
  have e := congrFun (congrFun eN 0) 1; norm_num [N] at e

end MathlibExtTest.LinearAlgebra.Matrix.TwoPositiveFactors
