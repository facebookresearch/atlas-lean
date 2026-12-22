/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.ANOVA.OrthogonalSumSquares

/-! # Checks for the sums of squares of orthogonal models -/

open ProbabilityTheory

-- The sample can have size one and a model can have rank zero.
example (U : Submodule ℝ (EuclideanSpace ℝ (Fin 1))) (y : EuclideanSpace ℝ (Fin 1)) :
    ‖U.starProjection y‖ ^ 2 = ‖U.starProjection y‖ ^ 2 +
      ‖(⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin 1))).starProjection y‖ ^ 2 := by
  simpa only [sup_bot_eq] using
    sum_sq_orthogonal_subspaces le_rfl (Submodule.isOrtho_bot_right (U := U)) y

-- A model and its orthogonal complement account for the entire response.
example (U : Submodule ℝ (EuclideanSpace ℝ (Fin 3))) (y : EuclideanSpace ℝ (Fin 3)) :
    ‖y‖ ^ 2 = ‖U.starProjection y‖ ^ 2 + ‖Uᗮ.starProjection y‖ ^ 2 := by
  have hy : (U ⊔ Uᗮ).starProjection y = y := by
    apply Submodule.starProjection_eq_self_iff.mpr
    rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection]
    exact Submodule.mem_top
  rw [← sum_sq_orthogonal_subspaces (by decide) U.isOrtho_orthogonal_right y, hy]
