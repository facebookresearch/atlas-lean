/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ThreeProcessorEqualLengthJobShopHardness

/-!
# Tests for the reduction to three-processor equal-length job-shop scheduling
-/

namespace CSLibExtTest.Complexity.NPComplete.ThreeProcessorEqualLengthJobShopHardness

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.JobShopScheduling
open MetaMathlibExt.Complexity.NPComplete.ThreeProcessorEqualLengthJobShop

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec
    threeProcessorEqualLengthJobShopDec :=
  satDec_polyManyOneRed_threeProcessorEqualLengthJobShop

-- The guard preserves the routes and deadline, even when the first tasks compete for a processor.
private def routes (d : ℕ) : JobShopSchedulingInstance :=
  (3, [[(1, 1), (1, 2)], [(1, 1), (1, 3)]], d)

example (d : ℕ) : fromUnit (bitEncode (routes d)) = bitEncode (routes d) := by
  simp [fromUnit, keepUnit, routes]

-- A single task of length two satisfies the equal-length condition, but not the unit guard.
example : fromUnit (bitEncode ((3, [[(2, 1)]], 2) : JobShopSchedulingInstance)) =
    bitEncode ((0, [], 0) : JobShopSchedulingInstance) := by decide +kernel

-- Neither a nonunit task late in the list nor a decoding failure may slip through.
example : fromUnit (bitEncode ((3, [[(1, 2)], [(1, 1), (0, 2)]], 3) : JobShopSchedulingInstance)) =
    bitEncode ((0, [], 0) : JobShopSchedulingInstance) := by decide +kernel

example : fromUnit [true] = bitEncode ((0, [], 0) : JobShopSchedulingInstance) := by decide +kernel

end CSLibExtTest.Complexity.NPComplete.ThreeProcessorEqualLengthJobShopHardness
