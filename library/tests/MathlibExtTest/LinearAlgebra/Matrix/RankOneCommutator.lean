/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.RankOneCommutator
import Mathlib.LinearAlgebra.Matrix.Notation

open Matrix Module

namespace MathlibExtTest.LinearAlgebra.Matrix.RankOneCommutator

private abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
private abbrev Common (A B : Mat) := ∃ b : Basis (Fin 2) ℂ (Fin 2 → ℂ),
  (LinearMap.toMatrix b b A.mulVecLin).IsUpperTriangular ∧
    (LinearMap.toMatrix b b B.mulVecLin).IsUpperTriangular

-- These operators do not commute and are not both upper triangular in the standard basis.
-- Their commutator is the nonzero outer product (1,-1)ᵀ(1,1).
example : let A : Mat := !![1, 1; 0, 0]
    let B : Mat := !![0, 0; 1, 1]
    A * B ≠ B * A ∧ Common A B := by
  intro A B
  constructor
  · intro h
    have he := congrFun (congrFun h 0) 0
    simp [A, B, Matrix.mul_apply, Fin.sum_univ_succ] at he
  · apply exists_common_upperTriangular_basis_of_rank_commutator_le_one
    have h : A * B - B * A = vecMulVec (![1, -1] : Fin 2 → ℂ) ![1, 1] := by
      apply Matrix.ext; intro i j
      fin_cases i <;> fin_cases j <;>
        norm_num [A, B, Matrix.mul_apply, Matrix.sub_apply, vecMulVec_apply, Fin.sum_univ_succ]
    rw [h]; exact rank_vecMulVec_le _ _

-- The bound cannot be raised to two: E₀₁ and E₁₀ have invertible commutator diag(1,-1),
-- while a commutator of two triangular 2-by-2 matrices is singular in their common basis.
example : let A : Mat := !![0, 1; 0, 0]
    let B : Mat := !![0, 0; 1, 0]
    (A * B - B * A).rank = 2 ∧ ¬ Common A B := by
  intro A B
  have det_ne : (A * B - B * A).det ≠ 0 := by
    norm_num [A, B, Matrix.det_fin_two, Matrix.mul_apply, Matrix.sub_apply, Fin.sum_univ_succ]
  refine ⟨rank_of_det_ne_zero det_ne, ?_⟩
  rintro ⟨b, hA, hB⟩
  let e : Mat ≃ₐ[ℂ] Mat := Matrix.toLinAlgEquiv'.trans (LinearMap.toMatrixAlgEquiv b)
  have ha : e A 1 0 = 0 := hA (by decide : (0 : Fin 2) < 1)
  have hb : e B 1 0 = 0 := hB (by decide : (0 : Fin 2) < 1)
  have hu : IsUnit (e (A * B - B * A)) :=
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr det_ne)).map e
  have hd := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  apply hd
  rw [map_sub, map_mul, map_mul]
  simp [Matrix.det_fin_two, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_succ, ha, hb,
    mul_comm]

end MathlibExtTest.LinearAlgebra.Matrix.RankOneCommutator
