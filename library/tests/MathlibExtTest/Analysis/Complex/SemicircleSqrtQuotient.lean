/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Complex.SemicircleSqrtQuotient
import Mathlib.MeasureTheory.Integral.CircleIntegral

/-!
# Tests for the semicircle integral of a square-root quotient

The integrand at the starting point of the radius-4 arc, the bound at `R = 2`, and the limit.
-/

open Filter Topology Complex Real

-- At `t = 0` on the radius-4 arc, `z = 4`, `γ'(0) = 4i` and `4^{1/2} = 2`, so the integrand is
-- `4i · 2 / 17`.
example : deriv (circleMap 0 4) 0 • ((circleMap 0 4 0) ^ (1 / 2 : ℂ) / ((circleMap 0 4 0) ^ 2 + 1))
    = 8 * I / 17 := by
  have h4 : ((4 : ℝ) : ℂ) ^ (1 / 2 : ℂ) = 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, ← ofReal_cpow (by norm_num),
      ← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    push_cast
    rfl
  rw [deriv_circleMap]
  simp only [circleMap_zero, ofReal_zero, zero_mul, Complex.exp_zero, mul_one, smul_eq_mul]
  rw [h4]
  push_cast
  field_simp
  ring

-- The bound at `R = 2`.
example : ‖∫ t in (0 : ℝ)..π, deriv (circleMap 0 2) t •
    ((circleMap 0 2 t) ^ (1 / 2 : ℂ) / ((circleMap 0 2 t) ^ 2 + 1))‖ ≤ π * 2 * √2 / (2 ^ 2 - 1) :=
  norm_integral_upperSemicircle_cpow_half_div_le one_lt_two

-- The limit as `R → ∞`.
example : Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..π, deriv (circleMap 0 R) t •
    ((circleMap 0 R t) ^ (1 / 2 : ℂ) / ((circleMap 0 R t) ^ 2 + 1))) atTop (𝓝 0) :=
  tendsto_integral_upperSemicircle_cpow_half_div
