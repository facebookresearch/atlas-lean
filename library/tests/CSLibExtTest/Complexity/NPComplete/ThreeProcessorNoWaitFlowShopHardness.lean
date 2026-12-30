/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ThreeProcessorNoWaitFlowShopHardness

namespace MetaMathlibExt.Complexity.NPComplete.ThreeProcessorNoWaitFlowShop

open NoWaitFlowShopScheduling

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec
    threeProcessorNoWaitFlowShopDec :=
  satDec_polyManyOneRed_threeProcessorNoWaitFlowShop

-- With no vertices the instance is the final job alone, with all its slack.
example : shopOf 0 0 [] = (3, [[1, 6, 1]], 8) := by decide

-- A malformed input goes to the empty bit string.
example : vertexCoverToShop [] = [] := by decide

-- One edge has a cover of one vertex and none of zero vertices.
example : NoWaitFlowShopSchedulingFeasible (shopOf 2 1 [(0, 1)]) :=
  (feasible_shopOf_iff (by decide) (by decide)).mpr ⟨{0}, by decide, by decide⟩

example : ¬ NoWaitFlowShopSchedulingFeasible (shopOf 2 0 [(0, 1)]) := by
  rw [feasible_shopOf_iff (by decide) (by decide)]
  rintro ⟨s, hs, hc⟩
  obtain rfl := Finset.card_eq_zero.mp (Nat.le_zero.mp hs)
  simp at hc

end MetaMathlibExt.Complexity.NPComplete.ThreeProcessorNoWaitFlowShop
