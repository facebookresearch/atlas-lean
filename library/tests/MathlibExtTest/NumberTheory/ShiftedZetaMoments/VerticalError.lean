/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ShiftedZetaMoments.VerticalError
import Mathlib.Tactic.NormNum

/-! # Tests for linearity and the unit-scale estimate -/

namespace MathlibExtTest.NumberTheory.ShiftedZetaMoments

open MathlibExt.NumberTheory.ShiftedZetaMoments

example (R : ℝ) :
    verticalError R (fun w => w + 1) = verticalError R id + verticalError R (fun _ => 1) :=
  verticalError_add (f := id) (g := fun _ => 1) (by fun_prop) (by fun_prop)
    (by fun_prop) (by fun_prop)

example (R : ℝ) (hR : 0 ≤ R) : ‖vertical R (-1) (fun _ => 1)‖ ≤ Real.pi := by
  simpa using norm_vertical_le_const (f := fun _ => 1) (a := -1) hR (by norm_num) zero_le_one
    (by simp)

end MathlibExtTest.NumberTheory.ShiftedZetaMoments
