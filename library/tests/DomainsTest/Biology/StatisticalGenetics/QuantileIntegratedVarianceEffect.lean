/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.QuantileIntegratedVarianceEffect
import Mathlib.Tactic.Ring

/-! # Tests for quantile-integrated variance effects -/

@[expose] public section

open MeasureTheory ProbabilityTheory StatisticalGenetics Set

-- The two dosage-specific medians alone identify the slope at the median.
example (P : ℝ → ProbabilityMeasure ℝ) (h₀ : cdfQuantile (P 0) (1 / 2) = -3)
    (h₁ : cdfQuantile (P 1) (1 / 2) = 2) : variantQuantileSlope P (1 / 2) = 5 := by
  apply variantQuantileSlope_of_affine P (t := ⟨1 / 2, by norm_num [mem_Ioo]⟩) h₀
  exact h₁.trans (by norm_num)

-- A location shift has nonzero slope at an interior quantile but zero integrated effect.
example (ν : ProbabilityMeasure ℝ) :
    variantQuantileSlope (locationScaleTraitLaw ν 7 3 0) (1 / 4) = 3 ∧
      quantileIntegratedVarianceEffect (locationScaleTraitLaw ν 7 3 0) = 0 := by
  constructor
  · rw [variantQuantileSlope_locationScale _ _ _ _ (by norm_num [mem_Ioo]) (by norm_num)]
    ring
  · exact quantileIntegratedVarianceEffect_location ν 7 3

-- The full dosage-specific model, not just the contrast between dosages zero and one.
example (ν : ProbabilityMeasure ℝ) :
    cdfQuantile (locationScaleTraitLaw ν 7 0 (-1 / 4) 2) (1 / 2) =
      7 + cdfQuantile ν (1 / 2) / 2 := by
  rw [cdfQuantile_locationScaleTraitLaw _ _ _ _ _ (by norm_num [mem_Ioo]) (by norm_num)]
  ring

-- A contraction, with positive scale at dosage one, gives a strictly negative effect.
example (ν : ProbabilityMeasure ℝ) (hs : StrictMonoOn (cdfQuantile ν) (Ioo 0 1))
    (hi : IntervalIntegrable (fun t ↦ cdfQuantile ν (1 - t) - cdfQuantile ν t) volume 0 (1 / 2)) :
    quantileIntegratedVarianceEffect (locationScaleTraitLaw ν 7 3 (-1 / 4)) < 0 := by
  rw [quantileIntegratedVarianceEffect_locationScale _ _ _ _ (by norm_num)]
  exact mul_neg_of_neg_of_pos (by norm_num) (pairedQuantileIntegral_pos hs hi)

example (P : ℝ → ProbabilityMeasure ℝ) : weightedVarianceEffect P (fun _ ↦ 0) = 0 := by
  simp [weightedVarianceEffect]
