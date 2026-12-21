/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Process.BrownianLastZero
import MathlibExt.Probability.BrownianMotionExistence
import MathlibExt.Probability.OrnsteinUhlenbeck
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic

/-! # Tests for the last Brownian zero -/

open Set Real MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace MathlibExtTest.Probability.BrownianLastZero

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  (hB : IsBrownianReal B P) (hm : ∀ r, Measurable (B r)) (hc : ∀ ω, Continuous fun r ↦ B r ω)

-- At a non-unit horizon, the median last zero lies halfway along the interval.
example : P.real {ω | (lastZeroBefore B 2 ω : ℝ) ≤ 1} = 1 / 2 := by
  have h := (hB.lastZero_cdf hm hc (t := 2) (by norm_num)
    (u := 1 / 2) (by constructor <;> norm_num)).1
  have hs : √(1 / 2 : ℝ) = sin (π / 4) := by
    rw [sin_pi_div_four]
    have h₁ := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have h₂ := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    nlinarith [sqrt_nonneg (1 / 2), sqrt_nonneg 2, sq_nonneg (√(1 / 2) - √2 / 2)]
  rw [hs, arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])] at h
  convert h using 1 <;> norm_num
  field_simp
  norm_num

-- Closed and open endpoints are handled correctly, even at the boundaries of the CDF.
example {t : ℝ≥0} (ht : 0 < t) : P.real {ω | (lastZeroBefore B t ω : ℝ) ≤ 0} = 0 := by
  simpa using (hB.lastZero_cdf hm hc ht (u := 0) (by constructor <;> norm_num)).1

example {t : ℝ≥0} (ht : 0 < t) : P.real {ω | (lastZeroBefore B t ω : ℝ) ≤ t} = 1 := by
  simpa using (hB.lastZero_cdf hm hc ht (u := 1) (by constructor <;> norm_num)).1

-- The interval (1,4) is zero-free with probability 1/3, not 2/3 (the hitting probability).
example : P {ω | ∀ s ∈ Ioo (1 : ℝ≥0) 4, B s ω ≠ 0} = ENNReal.ofReal (1 / 3) := by
  have h := hB.measure_noZero_Ioo hm hc (a := 1) (b := 4) (by norm_num) (by norm_num)
  norm_num only [NNReal.coe_one, NNReal.coe_ofNat] at h
  rw [← sin_pi_div_six, arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])] at h
  convert h using 2
  field_simp
  ring

-- Instantiate the law on a continuous version of the canonical Brownian coordinate process.
example : ∃ P : Measure (ℝ≥0 → ℝ), ∃ B : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ,
    IsBrownianReal B P ∧ HasLaw (fun ω ↦ (lastZeroBefore B 3 ω : ℝ) / 3) arcsineMeasure P := by
  obtain ⟨P, h⟩ := exists_isPreBrownianReal_eval
  have : IsProbabilityMeasure P := h.isGaussianProcess.isProbabilityMeasure
  obtain ⟨B, hm, hc, _, hB⟩ := h.exists_isBrownianReal_modification (fun t ↦ measurable_pi_apply t)
  exact ⟨P, B, hB, by simpa using hB.hasLaw_lastZero_div hm hc (t := 3) (by norm_num)⟩

end MathlibExtTest.Probability.BrownianLastZero
