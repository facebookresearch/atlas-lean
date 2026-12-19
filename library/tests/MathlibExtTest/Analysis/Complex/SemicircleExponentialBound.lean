/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Complex.SemicircleExponentialBound

/-!
# Tests for exponential damping on an upper semicircle

A constant amplitude, and the unit semicircle with `s = 1`; the bound does not depend on the
radius.
-/

open Complex Real

-- A constant amplitude `c`: the bound is `π ‖c‖ / s` for every radius.
example {R s : ℝ} (hR : 0 < R) (hs : 0 < s) (c : ℂ) :
    ‖∫ θ in (0 : ℝ)..π, deriv (circleMap 0 R) θ • (c * exp (I * s * circleMap 0 R θ))‖ ≤
      π * ‖c‖ / s :=
  norm_integral_upperSemicircle_mul_exp_le hR hs (f := fun _ => c) fun _ _ => le_rfl

-- The unit semicircle with `s = 1` and the amplitude `1`.
example : ‖∫ θ in (0 : ℝ)..π, deriv (circleMap 0 1) θ • (1 * exp (I * (1 : ℝ) * circleMap 0 1 θ))‖ ≤
    π := by
  simpa using norm_integral_upperSemicircle_mul_exp_le one_pos one_pos (M := 1)
    (f := fun _ => 1) fun _ _ => by simp

-- An amplitude that is not continuous on the arc: the indicator of the upper half-plane.
example {R s : ℝ} (hR : 0 < R) (hs : 0 < s) :
    ‖∫ θ in (0 : ℝ)..π, deriv (circleMap 0 R) θ •
        ((if 0 < (circleMap 0 R θ).im then 1 else 0) * exp (I * s * circleMap 0 R θ))‖ ≤
      π * 1 / s :=
  norm_integral_upperSemicircle_mul_exp_le hR hs
    (f := fun z => if 0 < z.im then 1 else 0) fun _ _ => by split_ifs <;> simp
