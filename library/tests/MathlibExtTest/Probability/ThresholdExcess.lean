/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.ThresholdExcess
import Mathlib.Probability.CDF

/-!
# Tests for the exact law of threshold excesses

The examples apply `MathlibExt.Probability.ThresholdExcess.thresholdExcessCdf` to the equally
weighted distribution on `{0, 2, 4}`. They check negative and zero excesses, fractional
conditional mass, and the finite upper endpoint, with the threshold at an atom.

The private fixture `MathlibExtTest.Probability.ThresholdExcess.threePointLaw` is certified by
`MathlibExtTest.Probability.ThresholdExcess.threePointLaw_isProbabilityMeasure`.
`MathlibExtTest.Probability.ThresholdExcess.threePointLaw_cdf` supplies the distribution-function
hypotheses, and `MathlibExtTest.Probability.ThresholdExcess.threePointLaw_values` records the
CDF values used by the examples.

## Source

QRM Tutorial, *Extreme value theory*, §5.2.1, Definition 5.13
([exact excess law][source]).

[source]: https://raw.githubusercontent.com/qrmtutorial/qrm/7ef6cf15b9f19775dfc1f58fb16d955cb4673de0/slides/qrm_05.pdf#page=24
-/

public section

open ProbabilityTheory MeasureTheory
open scoped ENNReal

namespace MathlibExtTest.Probability.ThresholdExcess

private noncomputable def threePointLaw : Measure ℝ :=
  (1 / 3 : ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac 2 + Measure.dirac 4)

private instance threePointLaw_isProbabilityMeasure : IsProbabilityMeasure threePointLaw := by
  constructor
  rw [threePointLaw, smul_apply]
  simp only [add_apply, measure_univ, one_add_one_eq_two, two_add_one_eq_three,
    div_eq_mul_inv, one_mul]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private theorem threePointLaw_cdf : IsDistributionFunction (cdf threePointLaw) :=
  ⟨tendsto_cdf_atBot threePointLaw, tendsto_cdf_atTop threePointLaw⟩

private theorem threePointLaw_values :
    cdf threePointLaw 0 = 1 / 3 ∧ cdf threePointLaw 2 = 2 / 3 ∧
      cdf threePointLaw 4 = 1 ∧ cdf threePointLaw 5 = 1 := by
  simp only [cdf_eq_real]
  norm_num [measureReal_def, threePointLaw, add_apply,
    smul_apply, Measure.dirac_apply', ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_inv]

example :
    (cond (cdf threePointLaw).measure (Set.Ioi 0) {x : ℝ | x - 0 ≤ -1}).toReal = 0 := by
  rw [MathlibExt.Probability.ThresholdExcess.thresholdExcessCdf
    (cdf threePointLaw) threePointLaw_cdf 0 (by rw [threePointLaw_values.1]; norm_num)]
  norm_num

example :
    (cond (cdf threePointLaw).measure (Set.Ioi 0) {x : ℝ | x - 0 ≤ 0}).toReal = 0 := by
  rw [MathlibExt.Probability.ThresholdExcess.thresholdExcessCdf
    (cdf threePointLaw) threePointLaw_cdf 0 (by rw [threePointLaw_values.1]; norm_num)]
  norm_num

example :
    (cond (cdf threePointLaw).measure (Set.Ioi 0) {x : ℝ | x - 0 ≤ 2}).toReal = 1 / 2 := by
  rw [MathlibExt.Probability.ThresholdExcess.thresholdExcessCdf
    (cdf threePointLaw) threePointLaw_cdf 0 (by rw [threePointLaw_values.1]; norm_num)]
  norm_num [threePointLaw_values.1, threePointLaw_values.2.1]

example :
    (cond (cdf threePointLaw).measure (Set.Ioi 0) {x : ℝ | x - 0 ≤ 4}).toReal = 1 := by
  rw [MathlibExt.Probability.ThresholdExcess.thresholdExcessCdf
    (cdf threePointLaw) threePointLaw_cdf 0 (by rw [threePointLaw_values.1]; norm_num)]
  norm_num [threePointLaw_values.1, threePointLaw_values.2.2.1]

example :
    (cond (cdf threePointLaw).measure (Set.Ioi 0) {x : ℝ | x - 0 ≤ 5}).toReal = 1 := by
  rw [MathlibExt.Probability.ThresholdExcess.thresholdExcessCdf
    (cdf threePointLaw) threePointLaw_cdf 0 (by rw [threePointLaw_values.1]; norm_num)]
  norm_num [threePointLaw_values.1, threePointLaw_values.2.2.2]

end MathlibExtTest.Probability.ThresholdExcess
