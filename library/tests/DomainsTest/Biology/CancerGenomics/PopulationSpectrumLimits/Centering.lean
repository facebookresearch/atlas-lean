/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Domains.Biology.CancerGenomics.PopulationSpectrumLimits.Centering

open Real MeasureTheory ProbabilityTheory
open Domains.Biology.CancerGenomics.PopulationSpectrumLimits

private noncomputable def stepMean := (Set.Ici (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ))

private theorem stepMean_neg (x : ℝ) (hx : x < 0) : stepMean x = 0 := by
  simp [stepMean, hx.not_ge]

example : residual 1 2 stepMean (-1) = -coefficient 1 2 stepMean * exp (2 * -1) :=
  residual_neg stepMean_neg _ _ (by norm_num)

example : 1 - residual 1 2 stepMean 0 +
    3 * (∫ x, residual 1 2 stepMean (0 - x) ∂expMeasure 1) = 0 := by
  have h (x : ℝ) : |stepMean x| ≤ 1 := by
    unfold stepMean
    rw [Set.indicator]
    split <;> norm_num
  have hm : Measurable stepMean := measurable_const.indicator measurableSet_Ici
  simpa only [show stepMean 0 = 1 by simp [stepMean]] using
    residual_centered (a := 1) (r := 2) (m := 3) (by norm_num) (by norm_num)
      (by norm_num) hm h stepMean_neg 0
