/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Order.FixedCharge.Exchange
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.NormNum

/-! An inactive purchase does not incur a setup fee. -/

namespace FixedCharge.Tests

example : fee (7 : ℚ) 0 = 0 ∧ fee (7 : ℚ) (1/2) = 7 := by
  norm_num [fee]

end FixedCharge.Tests
