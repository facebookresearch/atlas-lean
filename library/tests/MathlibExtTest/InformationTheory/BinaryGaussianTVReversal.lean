/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BinaryGaussianTVReversal
import Mathlib.Tactic.Linarith

open Real MeasureTheory ProbabilityTheory
open scoped unitInterval
open MathlibExt.Probability.TotalVariationDistance (totalVariationDist)

example :
    let p : unitInterval := ⟨2/3, by constructor <;> norm_num⟩
    totalVariationDist (gaussianReal (log 2) 1) (gaussianReal 0 1) <
      totalVariationDist (bernoulliMeasure true false p)
        (bernoulliMeasure true false (unitInterval.symm p)) := by
  let p : unitInterval := ⟨2/3, by constructor <;> norm_num⟩
  change totalVariationDist (gaussianReal (log 2) 1) (gaussianReal 0 1) <
    totalVariationDist (bernoulliMeasure true false p)
      (bernoulliMeasure true false (unitInterval.symm p))
  have he : 0 < log 2 := log_pos (by norm_num)
  have he₁ : log 2 ≤ 1 := by
    linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hp : (p:ℝ) = exp (log 2) / (1+exp (log 2)) := by
    rw [exp_log (by norm_num : (0:ℝ) < 2)]
    norm_num [p]
  have h := InformationTheory.binary_gaussian_tv_reversal he he₁ p hp
  linarith only [h, he]
