/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ShiftedZetaMoments.RegularError
import Mathlib.Tactic.NormNum

/-! # Constant factor on the shifted rectangle -/

namespace MathlibExtTest.NumberTheory.ShiftedZetaMoments

open MathlibExt.NumberTheory.ShiftedZetaMoments

example (R : ℝ) (hR : Real.exp 2 ≤ R) :
    ‖verticalError R Complex.exp‖ ≤ 48 + 168 * Real.exp (-1) := by
  simpa using regular_error (f := fun _ => 1) (l := 1) (d := 1) (H := 1) (R := R)
    le_rfl one_pos le_rfl (by norm_num) zero_le_one (by simpa using hR) isOpen_univ
    (Set.subset_univ _) (by fun_prop) (by norm_num) (by simp)

end MathlibExtTest.NumberTheory.ShiftedZetaMoments
