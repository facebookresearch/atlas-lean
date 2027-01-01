/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.FluidDynamics.Rankine
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the Rankine vortex

Check the stream function at the center, in the core, at the circle, and outside it.

## i. Overview

A clockwise vortex has positive stream function inside the circle. The signs reverse when
the direction of rotation changes.

## ii. Key results

For either direction the values at zero and at twice the core radius have opposite signs.

## iii. Table of contents

* A. Clockwise rotation and a sign check

## iv. References

* `PhyslibExt.FluidDynamics.Rankine`

## A. Clockwise rotation and a sign check
-/

open Rankine Real

/-- With radius two and vorticity minus four, the center value is four. -/
example (f : Flow) (ha : f.a = 2) (hw : f.vort = -4) :
    f.ψ 0 = 4 ∧ f.ψ 1 = 3 ∧ f.ψ 2 = 0 ∧ f.ψ 4 = -8 * log 2 := by
  obtain ⟨core, outer⟩ := formula f
  rw [ha, hw] at core outer
  rw [core 0 (by constructor <;> norm_num), core 1 (by constructor <;> norm_num),
    core 2 (by constructor <;> norm_num), outer 4 (by norm_num),
    show (2 : ℝ) / 4 = 2⁻¹ by norm_num, log_inv]
  norm_num

/-- Opposite signs across the circle for either sign of the nonzero vorticity. -/
example (f : Flow) : f.ψ 0 * f.ψ (2 * f.a) < 0 := by
  obtain ⟨core, outer⟩ := formula f
  have hr : f.a / (2 * f.a) = 2⁻¹ := by
    rw [mul_comm 2 f.a, div_mul_eq_div_div, div_self f.pos.ne', one_div]
  rw [core 0 ⟨le_rfl, f.pos.le⟩, outer _ (lt_mul_of_one_lt_left f.pos one_lt_two), hr, log_inv]
  convert mul_neg_of_pos_of_neg
    (div_pos (mul_pos (sq_pos_of_ne_zero f._signed) (pow_pos f.pos 4)) (by norm_num : (0 : ℝ) < 8))
    (neg_neg_of_pos (log_pos (by norm_num : (1 : ℝ) < 2))) using 1
  ring
