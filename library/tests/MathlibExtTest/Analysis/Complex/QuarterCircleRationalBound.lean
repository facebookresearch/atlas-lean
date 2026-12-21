/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Complex.QuarterCircleRationalBound
import Mathlib.MeasureTheory.Integral.CircleIntegral

/-!
# Tests for the quarter-circle bound

The integrand at the starting point `z = 2`, the non-vanishing of `z² - 1` on the arc, and the
bound.
-/

open Complex Real

-- At `t = 0` the point is `z = 2`, with `γ'(0) = 2i`, so the integrand is `2i / 3`.
example : deriv (circleMap 0 2) 0 • ((circleMap 0 2 0) ^ 2 - 1)⁻¹ = 2 * I / 3 := by
  rw [deriv_circleMap]
  simp [circleMap]
  norm_num
  ring

-- On the arc `|z| = 2`, so `z² - 1 ≠ 0`.
example (t : ℝ) : (circleMap 0 2 t) ^ 2 - 1 ≠ 0 := by
  intro h
  have h1 : ‖(circleMap 0 2 t) ^ 2‖ = ‖(1 : ℂ)‖ := by rw [sub_eq_zero.1 h]
  rw [norm_pow, norm_circleMap_zero, norm_one] at h1
  norm_num at h1

-- The bound `π / 3`.
example : ‖∫ t in (0 : ℝ)..π / 2, deriv (circleMap 0 2) t • ((circleMap 0 2 t) ^ 2 - 1)⁻¹‖ ≤
    π / 3 :=
  norm_integral_quarterCircle_inv_sq_sub_one_le
