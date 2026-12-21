/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Complex.SemicircleSqrtIntegral
import Mathlib.MeasureTheory.Integral.CircleIntegral

/-!
# Tests for the principal square root over an upper semicircle

The integrand at the starting point, the value of the principal power at the endpoint `-3` (the
left-hand limit `√3 i` along the path), and the value of the integral.
-/

open Complex Real

-- At `t = 0` the point is `3`, with `γ'(0) = 3i`, so the integrand is `3√3 i`.
example : deriv (circleMap 0 3) 0 • (circleMap 0 3 0) ^ (1 / 2 : ℂ) = 3 * I * (√3 : ℝ) := by
  have h3 : ((3 : ℝ) : ℂ) ^ (1 / 2 : ℂ) = ((√3 : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, ofReal_cpow (by norm_num)]
    push_cast
    rfl
  rw [deriv_circleMap]
  simp only [circleMap_zero, ofReal_zero, zero_mul, Complex.exp_zero, mul_one, smul_eq_mul]
  rw [h3]
  push_cast
  ring

-- At the endpoint `t = π` the point is `-3`, and the principal power gives `√3 i`, the left-hand
-- limit of `√3 e^{it/2}` at `t = π`.
example : (circleMap 0 3 π) ^ (1 / 2 : ℂ) = (√3 : ℝ) * I := by
  have hz : circleMap 0 3 π = ((3 : ℝ) : ℂ) * (-1) := by
    simp [circleMap_zero, exp_pi_mul_I]
  have hsqrt : ((√3 : ℝ) : ℂ) = exp ((Real.log 3 : ℂ) / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by norm_num), ofReal_exp]
    push_cast
    ring_nf
  rw [hz, cpow_def_of_ne_zero (by norm_num), log_ofReal_mul (by norm_num) (by norm_num),
    log_neg_one, hsqrt]
  conv_rhs => rw [← exp_pi_div_two_mul_I, ← Complex.exp_add]
  congr 1
  ring

-- The value of the integral.
example : ∫ t in (0 : ℝ)..π, deriv (circleMap 0 3) t • (circleMap 0 3 t) ^ (1 / 2 : ℂ) =
    -2 * (√3 : ℝ) * (1 + I) :=
  integral_upperSemicircle_cpow_half
