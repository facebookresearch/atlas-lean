/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Statistics.NeymanScottConsistency

open MeasureTheory ProbabilityTheory Filter Topology
open MathlibExt.Probability.Statistics.NeymanScott

-- Two pairs with different means and opposite differences, 2 and -2, give (4 + 4) / 4.
example : conditionalVariance (fun i j : Fin 2 =>
    if i = 0 then (if j = 0 then 3 else 1) else (if j = 0 then 7 else 9)) = 2 := by
  convert conditionalVariance_eq_of_sq_sub_eq (n := 2) (by decide) _ 4 ?_ using 1
  · norm_num
  · intro i
    fin_cases i <;> norm_num

-- An independent limit check: the mean varies with i, but every pair differs by 2.
example : Tendsto (fun n : ℕ => conditionalVariance (fun (i : Fin n) (j : Fin 2) =>
    ((i : ℕ) : ℝ) + if j = 0 then 1 else -1)) atTop (𝓝 (2 : ℝ)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  symm
  convert conditionalVariance_eq_of_sq_sub_eq hn _ 4 ?_ using 1
  · norm_num
  · intro i
    norm_num

-- Unbiasedness only uses independence within each pair, not across the sample.
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (y : Fin 2 → Fin 2 → Ω → ℝ) (hind : ∀ i, IndepFun (y i 0) (y i 1) μ)
    (hlaw : ∀ i t, μ.map (y i t) = gaussianReal (i.val : ℝ) 6) :
    (∫ ω, conditionalVariance (fun i t => y i t ω) ∂μ) = 6 := by
  simpa using integral_conditionalVariance μ (by decide) (fun i => (i.val : ℝ)) 6
    (by norm_num) y hind hlaw

-- A client of the almost-sure result at variance 1 with nonconstant incidental means.
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (y : ℕ → Fin 2 → Ω → ℝ) (hind : iIndepFun (fun p : ℕ × Fin 2 => y p.1 p.2) μ)
    (hlaw : ∀ i t, μ.map (y i t) = gaussianReal (i : ℝ) 1) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => conditionalVariance (fun (i : Fin n) t => y i t ω)) atTop
      (𝓝 (1 : ℝ)) := by
  simpa only [NNReal.coe_one] using conditionalVariance_consistent μ (fun i => (i : ℝ)) 1
    zero_lt_one y hind hlaw
