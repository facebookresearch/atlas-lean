/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.IndefiniteValues.StandardRestriction

/-! # Both signatures have a frame -/

namespace MathlibExt.Dynamics.IndefiniteValues

example (C : ℝ) (hc : C ≠ 0) :
    ∃ (g : M3) (s : ℝ), g.det ≠ 0 ∧ s ≠ 0 ∧ ∀ v : V3,
      s * quadForm (gram g) v = v 0 ^ 2 - v 1 ^ 2 + C * v 2 ^ 2 := by
  simpa [sub_eq_add_neg] using
    standard_frame (show (0 : ℝ) < 1 from zero_lt_one) (neg_lt_zero.mpr zero_lt_one) hc 0 0 0

end MathlibExt.Dynamics.IndefiniteValues
