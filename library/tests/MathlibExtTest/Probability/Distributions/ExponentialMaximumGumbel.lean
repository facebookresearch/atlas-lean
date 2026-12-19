/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Distributions.ExponentialMaximumGumbel
import Mathlib.Probability.Independence.InfinitePi

/-! # The first $n$ coordinates of an exponential product measure -/

open Filter MeasureTheory ProbabilityTheory Real
open scoped Topology

-- At rate two, centering the raw maximum by half the log sample size gives probability 1/e.
example : letI := isProbabilityMeasure_expMeasure (by norm_num : (0 : ℝ) < 2)
    let μ := Measure.infinitePi (fun _ : ℕ ↦ expMeasure 2)
    Tendsto (fun n : ℕ+ ↦ μ.real {ω | (⨆ i : Fin (n : ℕ), ω i) ≤ log (n : ℕ) / 2})
      atTop (𝓝 (exp (-1))) := by
  have := isProbabilityMeasure_expMeasure (by norm_num : (0 : ℝ) < 2)
  let ν := fun _ : ℕ ↦ expMeasure 2
  have hi := iIndepFun_infinitePi (P := ν) (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
  have h := tendsto_measureReal_exponential_maximum (by norm_num : (0 : ℝ) < 2) hi
    (fun i ↦ (measurePreserving_eval_infinitePi ν i).hasLaw) 0
  simp only [gumbelCDF, sub_zero, neg_zero, zero_div, exp_zero] at h
  refine h.congr fun n ↦ ?_
  congr 1
  ext ω
  change 2 * _ - _ ≤ 0 ↔ _ ≤ _ / 2
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
  constructor <;> intro hle <;> linarith

-- At this negative normalized cutoff the unscaled cutoff is negative for n = 1.
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : ∀ i, HasLaw (X i) (expMeasure 1) μ) (hi : iIndepFun X μ) :
    Tendsto (fun n : ℕ+ ↦ μ.real {ω | (⨆ i : Fin (n : ℕ), X i ω) - log (n : ℕ) ≤ -log 2})
      atTop (𝓝 (exp (-2))) := by
  simpa [gumbelCDF, exp_log (by norm_num : (0 : ℝ) < 2)] using
    tendsto_measureReal_exponential_maximum zero_lt_one hi hX (-log 2)
