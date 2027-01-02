/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RobinCriterion.IncrementBounds

/-! # The first exponent of two missing from 5040 -/

namespace MetaMathlibExt.Robin

example : excess 2 3 170000 = 0 ∧ excess 2 4 170000 = 170000 := by decide +kernel

example : netIncrement 2 4 500000 170000 ≤ 0 := by
  have h := netIncrement_le (p := 2) le_rfl 4 500000 170000
  rwa [show charge 2 4 500000 170000 = 0 by decide +kernel, Nat.cast_zero] at h

end MetaMathlibExt.Robin
