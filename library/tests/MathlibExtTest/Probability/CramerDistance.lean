/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.CramerDistance

/-!
# Tests for the Cramér distance

* **Dirac masses.** For `a ≤ b` the distribution functions of `δ_a` and `δ_b` differ by the
  indicator of `[a, b)`, so `ℓ₂(δ_a, δ_b) = (b - a)^{1/2}`. In particular `ℓ₂(δ₀, δ₁) = 1`, which
  is not `0` although their distribution functions agree off `[0, 1)`, and
  `ℓ₂(δ₀, δ₂) = √2 < 2`, a strict triangle inequality.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExtTest.Probability.CramerDistance

open MathlibExt.Probability.CramerDistance MeasureTheory Set ProbabilityTheory
open scoped ENNReal

/-- The Dirac mass at `a` as a probability measure. -/
noncomputable def dirac (a : ℝ) : ProbabilityMeasure ℝ := ⟨Measure.dirac a, inferInstance⟩

theorem cdf_dirac (a t : ℝ) : cdf ((dirac a : ProbabilityMeasure ℝ) : Measure ℝ) t =
    if a ≤ t then 1 else 0 := by
  rw [cdf_eq_real]
  by_cases h : a ≤ t <;> simp [dirac, h, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic]

-- For `a ≤ b` the squared difference of the distribution functions is the indicator of `[a, b)`.
theorem ofReal_sq_cdf_dirac_sub {a b : ℝ} (hab : a ≤ b) (t : ℝ) :
    ENNReal.ofReal ((cdf ((dirac a : ProbabilityMeasure ℝ) : Measure ℝ) t -
        cdf ((dirac b : ProbabilityMeasure ℝ) : Measure ℝ) t) ^ 2) =
      (Ico a b).indicator 1 t := by
  rw [cdf_dirac, cdf_dirac]
  by_cases ha : a ≤ t <;> by_cases hb : b ≤ t
  · simp [ha, hb, indicator, not_lt.2 hb]
  · simp [ha, hb, indicator, lt_of_not_ge hb]
  · exact absurd (hab.trans hb) ha
  · simp [ha, hb, indicator]

theorem cramerDistance_dirac {a b : ℝ} (hab : a ≤ b) :
    cramerDistance (dirac a) (dirac b) = ENNReal.ofReal (b - a) ^ (1 / 2 : ℝ) := by
  rw [cramerDistance_eq_lintegral]
  simp_rw [ofReal_sq_cdf_dirac_sub hab]
  rw [lintegral_indicator_one measurableSet_Ico, Real.volume_Ico]

theorem cramerDistance_dirac_zero_one : cramerDistance (dirac 0) (dirac 1) = 1 := by
  rw [cramerDistance_dirac zero_le_one]
  simp

-- The two Dirac masses are at positive distance.
example : cramerDistance (dirac 0) (dirac 1) ≠ 0 := by
  rw [cramerDistance_dirac_zero_one]
  exact one_ne_zero

-- A strict triangle inequality: `ℓ₂(δ₀, δ₂) = √2 < 2 = ℓ₂(δ₀, δ₁) + ℓ₂(δ₁, δ₂)`.
example : cramerDistance (dirac 0) (dirac 2) < cramerDistance (dirac 0) (dirac 1) +
    cramerDistance (dirac 1) (dirac 2) := by
  rw [cramerDistance_dirac (by norm_num), cramerDistance_dirac zero_le_one,
    cramerDistance_dirac (by norm_num : (1 : ℝ) ≤ 2)]
  norm_num
  calc (2 : ℝ≥0∞) ^ (1 / 2 : ℝ) < 2 ^ (1 : ℝ) :=
        ENNReal.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num) (by norm_num)
    _ = 2 := ENNReal.rpow_one 2

end MathlibExtTest.Probability.CramerDistance
