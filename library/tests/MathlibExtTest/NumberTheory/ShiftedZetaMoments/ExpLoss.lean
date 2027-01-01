/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ShiftedZetaMoments.ExpLoss

/-! # Truncation at the origin and on the unit disk -/

namespace MathlibExtTest.NumberTheory.ShiftedZetaMoments

open MathlibExt.NumberTheory.ShiftedZetaMoments

example : ‖Complex.exp 0 - truncExp 0 0‖ ≤ 1 := by
  simpa using truncExp_error 0 0

example (z : ℂ) (h : ‖z‖ ≤ 1) :
    Real.exp (2 * z.re) ≤ Real.exp 2 * ‖truncExp 8 z‖ ^ 2 := by
  simpa using exp_le_truncExp zero_lt_one h (M := 8) (by norm_num)

end MathlibExtTest.NumberTheory.ShiftedZetaMoments
