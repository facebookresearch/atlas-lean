/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Integral.QuadraticDifferenceIntegral

open Set MeasureTheory Real

-- A positive fractional exponent below the boundary gives continuity even at the origin.
example : ContinuousAt (fun z : ℝ × ℝ ↦ (z.1 ^ 2 - z.2 ^ 2) / (z.1 ^ 2 + z.2 ^ 2) ^ (3 / 4 : ℝ))
    (0, 0) := ((continuous_quadratic_difference_ratio_iff (3 / 4)).mpr (by norm_num)).continuousAt

-- At the boundary the quotient is not continuous, even though it is defined at zero.
example : ¬Continuous (fun z : ℝ × ℝ ↦ (z.1 ^ 2 - z.2 ^ 2) / (z.1 ^ 2 + z.2 ^ 2)) := by
  simpa only [rpow_one] using (continuous_quadratic_difference_ratio_iff 1).not.mpr (lt_irrefl _)

-- The weighted integrand is still integrable on the open unit square.
example : IntegrableOn (fun z : ℝ × ℝ ↦
    (z.1 ^ 2 - z.2 ^ 2) / (z.1 ^ 2 + z.2 ^ 2) ^ (3 / 4 : ℝ) * log (4 + sin z.1))
    (Ioo (0 : ℝ) 1 ×ˢ Ioo 0 1) (volume.prod volume) :=
  quadratic_difference_log_sine_integral_swap.1.mono_set (prod_mono Ioo_subset_Icc_self
    Ioo_subset_Icc_self)

-- In either order, each interval integral from `0` to `1` is the Bochner integral over `(0,1]`.
example :
    let F (x y : ℝ) := (x ^ 2 - y ^ 2) / (x ^ 2 + y ^ 2) ^ (3 / 4 : ℝ) * log (4 + sin x)
    (∫ x in Ioc (0 : ℝ) 1, ∫ y in Ioc (0 : ℝ) 1, F x y) =
      ∫ y in Ioc (0 : ℝ) 1, ∫ x in Ioc (0 : ℝ) 1, F x y := by
  simpa only [intervalIntegral.integral_of_le zero_le_one] using
    quadratic_difference_log_sine_integral_swap.2
