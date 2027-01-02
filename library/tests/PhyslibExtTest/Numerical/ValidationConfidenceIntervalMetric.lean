/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import PhyslibExt.Numerical.ValidationConfidenceIntervalMetric

/-!
# Tests for the confidence-interval validation metric

## i. Paired outputs and reflection
-/

namespace PhyslibExt.ValidationConfidenceInterval

open MathlibExt.Probability.ContinuousDistributions (studentTInterval)
open MathlibExt.Probability.FiniteProbability
  (sampleMean sampleMean_eq_sum_div sampleVarUnbiased sampleVarUnbiased_eq_sum_div)
open ProbabilityTheory (cdfQuantile studentTMeasure)

-- For readings 2 and 4 the standard error is 1. The 90% interval uses the 95th percentile.
example :
    let x : Fin 2 → ℝ := fun i => if i = 0 then 2 else 4
    let t := cdfQuantile (studentTMeasure 1) (19 / 20)
    validationMetric 1 x (1 / 10) = (-2, Set.Icc (-2 - t) (-2 + t)) := by
  intro x t
  have hm : sampleMean x = 3 := by norm_num [sampleMean_eq_sum_div, Fin.sum_univ_two, x]
  have hv : sampleVarUnbiased x = 2 := by
    rw [sampleVarUnbiased_eq_sum_div, hm]
    norm_num [Fin.sum_univ_two, x]
  have hs : Real.sqrt (2 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  norm_num [validationMetric_def, validationInterval, validationErrorEstimate, hm, hv,
    mul_div_cancel_right₀ _ hs, t]

-- Identical readings collapse the closed interval to the estimated error.
example : validationMetric 8 (fun _ : Fin 2 => 6) (1 / 10) = (2, {2}) := by
  norm_num [validationMetric_def, validationInterval, validationErrorEstimate,
    sampleVarUnbiased_eq_sum_div, sampleMean_eq_sum_div, Fin.sum_univ_two]

example {Ω : Type*} (model : ℝ) (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) (α : ℝ) :
    (validationMetric model (fun i : Fin n => X i ω) α).2 =
      (fun μ : ℝ => model - μ) ''
        studentTInterval X n (cdfQuantile (studentTMeasure (n - 1)) (1 - α / 2)) ω := by
  rw [validationMetric_def]
  exact validationInterval_eq_image model X n ω _

end PhyslibExt.ValidationConfidenceInterval
