/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.GaussianMixtureScoreGrowth

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

example (a y : ℝ) (v : ℝ≥0) [NeZero v] :
    let g := Measure.dirac a
    let s := deriv (fun z => log (gaussianMixtureDensity g v z)) y
    |s| = |a-y|/(v:ℝ) ∧ |s| ≤ (|y|+|a|)/(v:ℝ) := by
  let g := Measure.dirac a
  let s := deriv (fun z => log (gaussianMixtureDensity g v z)) y
  change |s| = |a-y|/(v:ℝ) ∧ |s| ≤ (|y|+|a|)/(v:ℝ)
  have hv : 0 < (v:ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (NeZero.ne v))
  have hg : Integrable (fun t : ℝ => t) g := integrable_dirac (by simp)
  obtain ⟨h₁, h₂⟩ := InformationTheory.gaussian_mixture_score_growth g hg v y
  have hp : gaussianPosteriorMean g v y = a := by
    simp [g, gaussianPosteriorMean, gaussianMixtureDensity,
      (gaussianPDFReal_pos a v y (NeZero.ne v)).ne']
  have ht := gaussianPosteriorMean_eq_add_mul_deriv_log g (v := v) y
  change gaussianPosteriorMean g v y = y + (v:ℝ)*s at ht
  rw [hp] at ht
  have hs : s = (a-y)/(v:ℝ) := by
    apply (eq_div_iff hv.ne').2
    linarith only [ht]
  constructor
  · rw [hs, abs_div, abs_of_pos hv]
  · simpa [g, s] using h₁.trans h₂
