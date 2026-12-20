/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.RankTwoDeterminant

/-! # Tests for the determinant of a rank-two update -/

open Matrix

-- Both the base determinant and its adjugate vanish. Only the mixed term survives.
example : (fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℤ) 1 !![0, 2; 3, 0] 0).det = -6 := by
  simpa [det_fin_two_of] using
    (det_add_mul_fin_two (0 : Matrix (Fin 2) (Fin 2) ℤ) 1 !![0, 2; 3, 0]).symm

-- The two updates repair the last two coordinates. The mixed term still sees the first one.
example (a : ℤ) : (fromBlocks !![a, 0, 0; 0, 0, 0; 0, 0, 0]
    !![0, 0; 1, 0; 0, 1] !![0, 0, 2; 0, 3, 0] (0 : Matrix (Fin 2) (Fin 2) ℤ)).det =
      -(a * 6) := by
  have h := det_add_mul_fin_two !![a, 0, 0; 0, 0, 0; 0, 0, 0]
    !![0, 0; 1, 0; 0, 1] !![0, 0, 2; 0, 3, 0]
  simpa [det_fin_three, trace_fin_two, adjugate_fin_three_of, Matrix.mul_apply,
    Fin.sum_univ_three, Fin.sum_univ_two, Matrix.add_apply, mul_assoc] using h.symm

-- The determinant of the base is not a unit. The update is nonsymmetric and 23 = 6 + 13 + 4.
example : (fromBlocks (!![2, 1; 0, 3] : Matrix (Fin 2) (Fin 2) ℤ)
    !![1, 1; 1, 0] !![1, 1; 3, -1] 0).det = 4 := by
  have h := det_add_mul_fin_two (!![2, 1; 0, 3] : Matrix (Fin 2) (Fin 2) ℤ)
    !![1, 1; 1, 0] !![1, 1; 3, -1]
  norm_num [det_fin_two, trace_fin_two, adjugate_fin_two_of, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.add_apply] at h
  omega
