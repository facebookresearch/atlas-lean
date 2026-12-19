/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.ZeroReplacement

/-!
# Tests for zero replacement of count distributions

A law with no mass at `0` is unchanged; the point mass at `0` stays put for `p = 1/2` and is lost
entirely at the boundary `p = 1`, where no zero is ever retained; the negative binomial law with
size `1` and mean `1` (geometric with ratio `1/2`) is not mapped to itself for `p = 1/2`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval

namespace MathlibExtTest.Probability.Distributions.ZeroReplacement

-- Overlooking probability `1/2`.
noncomputable def half : I := ⟨1 / 2, by constructor <;> norm_num⟩

-- A law with no mass at `0` keeps its masses: `P(Y' = 1) = 1 / (1 - p · 0) = 1`.
example : (zeroReplacement half (Measure.dirac 1)).real {1} = 1 := by
  rw [zeroReplacement_real_singleton half _ (by norm_num [half])]
  simp

-- The point mass at `0` is retained: `(1 - 1/2)⁻¹ (1/2) = 1`.
example : zeroReplacement half (Measure.dirac 0) {0} = 1 := by
  rw [zeroReplacement_singleton]
  have h : ((unitInterval.toNNReal (σ half) : ℝ≥0) : ℝ≥0∞) = 2⁻¹ := by
    rw [show unitInterval.toNNReal (σ half) = 2⁻¹ by
      ext
      norm_num [half, unitInterval.coe_symm_eq]]
    simp
  have h' : ((unitInterval.toNNReal half : ℝ≥0) : ℝ≥0∞) = 2⁻¹ := by
    rw [show unitInterval.toNNReal half = 2⁻¹ by
      ext
      norm_num [half]]
    simp
  simp only [↓reduceIte, Measure.dirac_apply_of_mem (Set.mem_singleton 0), mul_one, h, h',
    ENNReal.one_sub_inv_two]
  exact ENNReal.inv_mul_cancel (by simp) (by simp)

-- Boundary case `p = 1`: every zero is overlooked, so no zero is retained.
example : zeroReplacement 1 (Measure.dirac 0) {0} = 0 := by
  rw [zeroReplacement_singleton]
  simp

-- Size `1`, mean `1`, `p = 1/2`: the result is not the negative binomial law it started from.
example : zeroReplacement half (negBinomialMeasure 1 1) ≠ negBinomialMeasure 1 1 :=
  zeroReplacement_negBinomialMeasure_ne one_pos one_pos (by norm_num [half]) (by norm_num [half])
    zero_le_one

-- Mean `0`: the point mass at `0` is unchanged.
example : zeroReplacement half (negBinomialMeasure 1 0) = negBinomialMeasure 1 0 :=
  zeroReplacement_negBinomialMeasure_zero one_pos (by norm_num [half])

end MathlibExtTest.Probability.Distributions.ZeroReplacement
