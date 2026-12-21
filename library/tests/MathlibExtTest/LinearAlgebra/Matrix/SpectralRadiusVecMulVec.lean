/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.LinearAlgebra.Matrix.SpectralRadiusVecMulVec
import Mathlib.Tactic.NormNum

/-!
# Tests for the spectral radius of a rank-one matrix

`u vᵀ` with `u = (1, 2)` and `v = (3, -4)` has eigenvalues `v ⬝ᵥ u = -5` and `0`, so its spectral
radius is `5`; with `v ⬝ᵥ u = 0` it is nilpotent, with spectral radius `0`.
-/

namespace MathlibExtTest.LinearAlgebra.Matrix.SpectralRadiusVecMulVec

open _root_.Matrix
open scoped ENNReal NNReal

example : spectralRadius ℂ (vecMulVec ![(1 : ℂ), 2] ![3, -4]) = 5 := by
  rw [spectralRadius_vecMulVec]
  have h : (![(3 : ℂ), -4] ⬝ᵥ ![1, 2]) = -5 := by
    simp [dotProduct, Fin.sum_univ_two]
    norm_num
  rw [h, nnNorm_neg]
  simp

example : spectralRadius ℂ (vecMulVec ![(1 : ℂ), 2] ![2, -1]) = 0 := by
  rw [spectralRadius_vecMulVec]
  simp [dotProduct, Fin.sum_univ_two]

end MathlibExtTest.LinearAlgebra.Matrix.SpectralRadiusVecMulVec
