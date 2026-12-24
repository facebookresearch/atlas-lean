/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.LotSizing.Model
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.NormNum

/-! Setups are conditional and holding cost is on stock after demand has been met. -/

namespace Cslib.Algorithms.Lean.LotSizing.TestsModel

example : charge (⟨1,5,2,3⟩ : Period ℚ) (3/2) (1/2) = 19/2 := by
  norm_num [charge, FixedCharge.fee]
example : charge (⟨1,5,2,3⟩ : Period ℚ) 0 0 = 0 := by
  norm_num [charge, FixedCharge.fee]

end Cslib.Algorithms.Lean.LotSizing.TestsModel
