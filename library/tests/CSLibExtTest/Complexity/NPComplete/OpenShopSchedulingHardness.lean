/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.OpenShopSchedulingHardness

namespace MetaMathlibExt.Complexity.NPComplete.OpenShopScheduling

open BitstringEncoding Partition

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec openShopSchedulingDec :=
  satDec_polyManyOneRed_openShopScheduling

-- A truncated frame is not the encoding of a zero-sum list.
example : convertShop (reduceToSubsetSum [true]) = [] := by decide

example : convertShop (reduceToSubsetSum (bitEncode ([0] : List ℕ))) =
    bitEncode ((3, [], 1) : OpenShopSchedulingInstance) := by decide

-- The two equal positive entries give distinct jobs. The zero gives none.
example : convertShop (reduceToSubsetSum (bitEncode ([1, 0, 1] : List ℕ))) =
    bitEncode ((3, [[2, 2, 2], [2, 2, 2], [2, 2, 2]], 6) : OpenShopSchedulingInstance) := by
  rw [reduceToSubsetSum, bitDecode_bitEncode]
  exact convertShop_encode (xs := [1, 0, 1]) (by decide)

example : OpenShopSchedulingFeasible (shop 2 [2, 2]) := by
  rw [shop_iff (by decide) (by decide) (by decide)]
  exact ⟨[2], by decide, rfl⟩

example : ¬ OpenShopSchedulingFeasible (shop 3 [2, 4]) := by
  rw [shop_iff (by decide) (by decide) (by decide)]
  rintro ⟨s, hs, he⟩
  have : s ∈ [2, 4].sublists := List.mem_sublists.mpr hs
  simp [List.sublists] at this
  grind

end MetaMathlibExt.Complexity.NPComplete.OpenShopScheduling
