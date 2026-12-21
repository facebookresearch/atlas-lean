/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.RandomizedRangeFinderSpectral

/-!
# Spectral randomized range finder tests

Check the two opposite projection cases and the smallest admissible leading
block and oversampling. The latter uses a rectangular matrix and checks both
coefficients and the precise upper endpoint of the singular tail.
-/

open MeasureTheory

namespace MathlibExt.LinearAlgebra.Matrix.RandomizedRangeFinderWanted.Tests

example : ‖residual (1 : Matrix (Fin 4) (Fin 4) ℝ) (1 : Matrix (Fin 4) (Fin 4) ℝ)‖ = 0 := by
  simp [residual, Matrix.toEuclideanLin, Matrix.toLpLin_one, Submodule.starProjection_top]

example : ‖residual (1 : Matrix (Fin 4) (Fin 4) ℝ) (0 : Matrix (Fin 4) (Fin 2) ℝ)‖ = 1 := by
  simp [residual, Matrix.toEuclideanLin, Matrix.toLpLin_one]
  change ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4))‖ = 1
  exact ContinuousLinearMap.norm_id

example (A : Matrix (Fin 4) (Fin 5) ℝ) :
    (∫ ω, ‖residual A (Matrix.of fun i j => ω (i, j))‖ ∂gaussianMatrixLaw 5 4) ≤
      (1 + Real.sqrt 2) * (Matrix.toEuclideanLin A).singularValues 2 + Real.exp 1 *
        Real.sqrt ((Matrix.toEuclideanLin A).singularValues 2 ^ 2 +
          (Matrix.toEuclideanLin A).singularValues 3 ^ 2 +
          (Matrix.toEuclideanLin A).singularValues 4 ^ 2) := by
  have h := integral_norm_residual_le (k := 2) (p := 2) (hk := by decide)
    (hp := by decide) (hkp := by decide) A
  have hs : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [hs, Finset.sum_Ico_succ_top, Finset.Ico_self] at h ⊢
  exact h

end MathlibExt.LinearAlgebra.Matrix.RandomizedRangeFinderWanted.Tests
