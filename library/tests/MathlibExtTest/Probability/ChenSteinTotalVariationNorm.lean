/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.ChenSteinTotalVariationNorm
import MathlibExt.InformationTheory.MeasurePinsker

/-!
# Tests for the two forms of the total variation norm for laws on `ℕ`

For the Dirac masses at `0` and `1`, the supremum of `|∫ h dδ₀ - ∫ h dδ₁|` over `|h| ≤ 1` is `2`,
the largest value of the total variation norm between probability measures; for a law and
itself it is `0`.
-/

@[expose] public section

namespace MathlibExtTest.ChenSteinTotalVariationNormTest

open MeasureTheory WantedExt.Biology.ComputationalBiology.ChenSteinPoissonApproximationWanted

-- Two distinct Dirac masses: the supremum is `2`, the largest value of the norm, not `1`.
example : sSup ((fun h : ℕ → ℝ => |∫ w, h w ∂Measure.dirac 0 - ∫ w, h w ∂Measure.dirac 1|) ''
    {h | ∀ w, |h w| ≤ 1}) = 2 := by
  rw [sSup_integral_eq_tvDist,
    MathlibExt.InformationTheory.MeasurePinsker.tvDist_eq_two_mul_totalVariationDist,
    MathlibExt.Probability.TotalVariationDistance.totalVariationDist_dirac]
  norm_num

-- A law and itself: the supremum is `0`.
example (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    sSup ((fun h : ℕ → ℝ => |∫ w, h w ∂μ - ∫ w, h w ∂μ|) '' {h | ∀ w, |h w| ≤ 1}) = 0 := by
  rw [sSup_integral_eq_tvDist, tvDist_self]

end MathlibExtTest.ChenSteinTotalVariationNormTest
