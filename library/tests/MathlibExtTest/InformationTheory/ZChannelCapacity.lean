/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ZChannelCapacity

open InformationTheory Real MeasureTheory ProbabilityTheory

namespace MathlibExtTest.InformationTheory.ZChannelCapacity

-- At crossover 1/2, the optimizer is Bernoulli(2/5) and its information is log₂(5/4).
example :
    let f : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
    let p := (bernoulliMeasure true false (⟨2 / 5, by constructor <;> norm_num⟩ : unitInterval)).toPMF
    finiteMutualInformation (zChannelJoint f p) = logb 2 (5 / 4) := by
  intro f p
  have ha : binEntropy f / (1 - (f : ℝ)) = log 2 + log 2 := by
    dsimp [f]
    rw [one_div, binEntropy_two_inv]
    ring
  have h := (zChannel_capacity (f := f) (by norm_num [f])).2.2 p
  rw [ha, exp_neg, exp_add, exp_log (by norm_num)] at h
  norm_num [f, p, Measure.toPMF_apply] at h ⊢
  exact h

-- A noiseless channel carries a full bit, whereas complete crossover destroys every signal.
example : (⨆ p : PMF Bool, finiteMutualInformation (zChannelJoint 0 p)) = 1 ∧
    ∀ p : PMF Bool, finiteMutualInformation (zChannelJoint 1 p) = 0 := by
  constructor
  · have h := (zChannel_capacity (f := 0) (by norm_num)).1
    simpa [one_add_one_eq_two, logb_self_eq_one one_lt_two] using h
  · exact zChannel_finiteMutualInformation_one

end MathlibExtTest.InformationTheory.ZChannelCapacity
