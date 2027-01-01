/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Ramanujan.CosDivSincIntegral

open MathlibExt.Analysis.Ramanujan.SinSinc MathlibExt.Analysis.SpecialFunctions.ArcsinTaylorSeries
  MathlibExt.Analysis.Ramanujan.CosDivSincIntegral

namespace MathlibExtTest.Analysis.Ramanujan.CosDivSincIntegral

/-- Over the whole quarter period, the integral of θ cot θ is (π / 2) log 2. -/
example : (∫ θ in (0 : ℝ)..(Real.pi / 2), cosDivSinc θ) = Real.pi / 2 * Real.log 2 := by
  rw [integral_cosDivSinc_eq_arcsinIntegralSeries_sin (by positivity) le_rfl, Real.sin_pi_div_two,
    arcsinIntegralSeries_one]

/-- Over [0, π / 6] the integral is the integrated arcsine series at sin (π / 6) = 1 / 2. -/
example : (∫ θ in (0 : ℝ)..(Real.pi / 6), cosDivSinc θ) = arcsinIntegralSeries (1 / 2) := by
  rw [integral_cosDivSinc_eq_arcsinIntegralSeries_sin (by positivity)
    (by linarith [Real.pi_pos]), Real.sin_pi_div_six]

/-- The integrated arcsine series is positive at one. -/
example : 0 < arcsinIntegralSeries 1 := by
  rw [arcsinIntegralSeries_one]
  exact mul_pos (by positivity) (Real.log_pos one_lt_two)

end MathlibExtTest.Analysis.Ramanujan.CosDivSincIntegral
