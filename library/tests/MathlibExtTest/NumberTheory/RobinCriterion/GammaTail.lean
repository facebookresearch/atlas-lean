/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RobinCriterion.GammaTail

/-! # The gamma contribution and its bounds at one -/

namespace MetaMathlibExt.Robin

example : gammaTail 1 = Real.log (4 * Real.pi) - 1 := by
  simp [gammaTail, gammaTerm]

example : 0 ≤ gammaTail 1 ∧ gammaTail 1 ≤ 2.1 := by
  simpa using gammaTail_bounds (x := 1) le_rfl

end MetaMathlibExt.Robin
