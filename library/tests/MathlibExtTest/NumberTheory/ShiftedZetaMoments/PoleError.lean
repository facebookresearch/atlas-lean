/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ShiftedZetaMoments.PoleError
import Mathlib.Tactic.NormNum

/-! # The pole at minus one with zero exponential parameter -/

namespace MathlibExtTest.NumberTheory.ShiftedZetaMoments

open MathlibExt.NumberTheory.ShiftedZetaMoments

example : ‖verticalError 4 (fun w => (w + 1)⁻¹)‖ ≤ 32 + 2 * Real.pi := by
  simpa using norm_pole_error (l := 0) (R := 4) (b := 1) le_rfl le_rfl
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end MathlibExtTest.NumberTheory.ShiftedZetaMoments
