/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.FixedRankTangentProjection

open Matrix Matrix.RankManifold
open scoped Matrix.Norms.Frobenius

namespace MathlibExtTest.LinearAlgebra.Matrix.FixedRankTangentProjection

-- At the zero matrix, including in rectangular dimensions, the tangent projection vanishes.
example (X : Matrix (Fin 2) (Fin 3) ℝ) :
    (tangentSpace (0 : Matrix (Fin 2) (Fin 3) ℝ)).projection (normalSpace 0)
      (isCompl_tangentSpace_normalSpace 0) X = 0 := by
  simpa using projection_tangentSpace_apply (0 : Matrix (Fin 2) (Fin 3) ℝ) X

-- Both leverage scores are 1/2 for the all-ones matrix. Their product must be subtracted.
example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, 1]
    ‖(tangentSpace A).projection (normalSpace A) (isCompl_tangentSpace_normalSpace A)
      (single 0 1 1)‖ ^ 2 = 3 / 4 := by
  intro A
  let B : Matrix (Fin 2) (Fin 2) ℝ := !![1/4, 1/4; 1/4, 1/4]
  have hB : IsMoorePenroseInverse A B := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [A, B, Matrix.mul_apply, Fin.sum_univ_two]
  rw [norm_projection_tangentSpace_single_sq, ← hB.eq_moorePenrose]
  norm_num [A, B, Matrix.mul_apply, Fin.sum_univ_two]

end MathlibExtTest.LinearAlgebra.Matrix.FixedRankTangentProjection
