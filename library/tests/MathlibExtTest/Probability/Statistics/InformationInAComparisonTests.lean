/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Statistics.InformationInAComparison
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Tests for two graders or one comparison

* Equal answers and unit noise: the comparison carries the information `2/π`.
* The information of the comparison is the same at `Δ` and `-Δ`.
* For noise variance `v > 0` and `r = 0`, the grade difference carries at least as much information
  as the comparison at every difference in quality.
* Unit noise and offsets of variance `1/2` for each rater: at equal answers the comparison carries
  more information than the grade difference.

Every hypothesis of the statements is proved.
-/

open MeasureTheory ProbabilityTheory Real
  MathlibExt.Probability.Statistics.FisherInformation
  MathlibExt.Probability.Statistics.InformationInAComparison
open scoped NNReal

namespace MathlibExtTest.Probability.Statistics.InformationInAComparison

/-- **Equal answers and unit noise.** For noise of variance $1$ and equal answers, the Fisher
information of the comparison is $2/\pi$. -/
theorem equal_answers_unit_noise :
    fisherInformation Measure.count (comparisonLaw 1) 0 = 2 / π := by
  have := (comparison_information_le (v := 1) one_ne_zero 0).2.2 rfl
  simpa using this

/-- **Symmetry.** For noise of variance $v > 0$, the Fisher information of the comparison is the
same at the differences $\Delta$ and $-\Delta$. -/
theorem symmetric_in_the_difference {v : ℝ≥0} (hv : v ≠ 0) (Δ : ℝ) :
    fisherInformation Measure.count (comparisonLaw v) (-Δ) =
      fisherInformation Measure.count (comparisonLaw v) Δ := by
  rw [comparison_information hv, comparison_information hv, neg_div, cdf_gaussianReal_neg]
  have hφ : gaussianPDFReal 0 1 (-(Δ / √v)) = gaussianPDFReal 0 1 (Δ / √v) := by
    simp only [gaussianPDFReal, sub_zero, neg_sq]
  rw [hφ]
  ring

/-- **Raters without their own standards.** For noise of variance $v > 0$ and no offsets
($r = 0$), the difference of the two grades carries at least as much Fisher information as the
comparison, at every difference $\Delta$. -/
theorem no_offsets {v : ℝ≥0} (hv : v ≠ 0) (Δ : ℝ) :
    fisherInformation Measure.count (comparisonLaw v) Δ ≤
      fisherInformation volume (fun θ x => gaussianPDFReal θ (v + 2 * 0) x) Δ := by
  refine (two_graders_or_one_comparison (r := 0) hv).2.1 ?_ Δ
  have := pi_gt_three
  have : (0 : ℝ) ≤ v := v.coe_nonneg
  push_cast
  nlinarith

/-- **Offsets of variance one half.** For noise of variance $1$ and offsets of variance $1/2$ for
each rater, at equal answers the comparison carries more Fisher information, $2/\pi$, than the
difference of the two grades, $1/2$. -/
theorem large_offsets :
    fisherInformation volume (fun θ x => gaussianPDFReal θ (1 + 2 * (1 / 2 : ℝ≥0)) x) 0 <
      fisherInformation Measure.count (comparisonLaw 1) 0 := by
  refine (two_graders_or_one_comparison (r := 1 / 2) one_ne_zero).2.2 ?_
  have := pi_lt_four
  push_cast
  nlinarith

end MathlibExtTest.Probability.Statistics.InformationInAComparison
