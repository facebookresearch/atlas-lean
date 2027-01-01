/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.UnitOpenShopDelaysWeightedMemNP

/-! # Tests for weighted open-shop certificates -/

namespace MetaMathlibExt.Complexity.NPComplete.UnitOpenShopDelaysWeighted

open MetaMathlibExt.BitstringEncoding
open UnitFlowShopDelaysWeighted (UnitFlowShopDelaysWeightedInstance)

example : unitOpenShopDelaysWeightedDec ∈ Cslib.Complexity.NP :=
  unitOpenShopDelaysWeighted_mem_NP

example : unitOpenShopDelaysWeightedDec [true] = false := by
  have h : bitDecode (α := UnitFlowShopDelaysWeightedInstance) [true] = none := by decide
  simp [unitOpenShopDelaysWeightedDec, h]

example : verify (([], 0), []) = true := by decide
-- A zip must not hide missing or extra start times.
example : verify (([(1, 3)], 9), []) = false := by decide
example : verify (([], 0), [(2, 0)]) = false := by decide

-- Machine 1 goes first. The job finishes at 3, so its weighted cost is 9.
example : verify (([(1, 3)], 9), [(2, 0)]) = true := by decide
example : verify (([(1, 3)], 8), [(2, 0)]) = false := by decide
-- The cost is computed from the starts; a claimed product of 5 cannot lower it to 8.
example : cost ((1, 3), (2, 0)) = 3 + 6 ∧ cost ((1, 3), (2, 0)) ≠ 3 + 5 := by decide
-- Increasing the delay makes the same starts illegal.
example : verify (([(2, 3)], 9), [(2, 0)]) = false := by decide
-- Two charged jobs may swap machines but cannot reuse a start on either machine.
example : verify (([(1, 3), (1, 3)], 18), [(2, 0), (0, 2)]) = true := by decide
example : verify (([(1, 3), (1, 3)], 17), [(2, 0), (0, 2)]) = false := by decide
example : verify (([(1, 3), (1, 3)], 18), [(2, 0), (2, 0)]) = false := by decide
example : verify (([(1, 3), (1, 3)], 24), [(2, 0), (2, 4)]) = false := by decide
example : verify (([(1, 3), (1, 3)], 21), [(2, 0), (3, 0)]) = false := by decide
-- An uncharged job can use a placeholder even when its delay exceeds the whole budget.
example : verify (([(1, 3), (100, 0)], 9), [(2, 0), (0, 0)]) = true := by decide
example : verify (([(100, 0), (1, 3)], 9), [(0, 0), (2, 0)]) = true := by decide

end MetaMathlibExt.Complexity.NPComplete.UnitOpenShopDelaysWeighted
