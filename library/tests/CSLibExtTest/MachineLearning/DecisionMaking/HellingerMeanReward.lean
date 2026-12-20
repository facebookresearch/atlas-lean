/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.DecisionMaking.HellingerMeanReward

/-!
# Tests for `CSLibExt.MachineLearning.DecisionMaking.HellingerMeanReward`

* The bound for the point masses at reward `0` and reward `1`, with no observation: the means differ
  by `1`, the total variation distance between the two point masses is `1`, and the bound gives
  `1 ≤ √2 d_Hell`.
* For the constant models that pay reward `0` and reward `1`, the mean rewards differ by `1`, and
  the bound for models gives `1 ≤ √2 d_Hell` between their laws.
-/

namespace CSLibExtTest.MachineLearning.DecisionMaking.HellingerMeanReward

open MeasureTheory ProbabilityTheory Cslib.MachineLearning.DecisionMaking
open MathlibExt.Probability.HellingerDistance MathlibExt.Probability.TotalVariationDistance

variable {O : Type*} [MeasurableSpace O]

/-- The model with one decision whose law is `P`. -/
noncomputable def constModel (P : Measure (ℝ × O)) [IsProbabilityMeasure P] : Model Unit O where
  kernel := Kernel.const Unit P
  isMarkovKernel_kernel := inferInstance

/-- The model with one decision that pays reward `r`, with no observation. -/
noncomputable def pays (r : ℝ) : Model Unit Unit := constModel (Measure.dirac (r, ()))

theorem meanReward_pays (r : ℝ) : (pays r).meanReward () = r := by
  simp [Model.meanReward, pays, constModel]

-- The bound for the point masses at rewards `0` and `1`: the means differ by `1`, as much as the
-- total variation distance, and `1 ≤ √2 d_Hell`.
example : |∫ x, x.1 ∂(Measure.dirac ((0 : ℝ), ())) - ∫ x, x.1 ∂(Measure.dirac ((1 : ℝ), ()))| =
      totalVariationDist (Measure.dirac ((0 : ℝ), ())) (Measure.dirac ((1 : ℝ), ())) ∧
    1 ≤ √2 * hellingerDist (Measure.dirac ((0 : ℝ), ())) (Measure.dirac ((1 : ℝ), ())) := by
  have h := (abs_integral_fst_sub_le_and_abs_meanReward_sub_le (D := Unit)
    (Measure.dirac ((0 : ℝ), ())) (Measure.dirac ((1 : ℝ), ())) (by simp) (by simp)).1
  have htv :
      totalVariationDist (Measure.dirac ((0 : ℝ), ())) (Measure.dirac ((1 : ℝ), ())) = 1 := by
    rw [totalVariationDist_dirac]
    norm_num
  have hint : |∫ x, x.1 ∂(Measure.dirac ((0 : ℝ), ())) - ∫ x, x.1 ∂(Measure.dirac ((1 : ℝ), ()))| =
      1 := by
    simp
  refine ⟨hint.trans htv.symm, ?_⟩
  linarith [h.2, htv]

-- The bound for models: the constant models paying `0` and `1` have mean rewards differing by `1`.
example : 1 ≤ √2 * hellingerDist ((pays 0).kernel ()) ((pays 1).kernel ()) := by
  have h := (abs_integral_fst_sub_le_and_abs_meanReward_sub_le (D := Unit)
    (Measure.dirac ((0 : ℝ), ())) (Measure.dirac ((0 : ℝ), ())) (by simp) (by simp)).2
    (pays 0) (pays 1) () (by simp [pays, constModel]) (by simp [pays, constModel])
  rw [meanReward_pays, meanReward_pays] at h
  norm_num at h
  exact h

end CSLibExtTest.MachineLearning.DecisionMaking.HellingerMeanReward
