/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.UnitFlowShopChainsWeightedCompletionMemNP

/-!
# Tests for the weighted unit flow shop verifier
-/

namespace CSLibExtTest.Complexity.NPComplete.UnitFlowShopChainsWeightedCompletion

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.UnitFlowShopChainsWeightedCompletion

example : unitFlowShopChainsWeightedCompletionDec ∈ Cslib.Complexity.NP :=
  unitFlowShopChainsWeightedCompletion_mem_NP

private def checkRows (i : Instance) (rs : List Bits) := verify (bitEncode i, packRows rs)

example : checkRows ([], [], 0) [] = true := by decide

-- Costs are 2 * 2 and 3 * 4. The second job starts just as the first finishes.
private def serial := [row 2 0 1 4 16, row 1 2 3 12 12]

example : checkRows ([2, 3], [(0, 1)], 16) serial = true := by decide
example : checkRows ([2, 3], [(0, 1)], 15) serial = false := by decide
example : checkRows ([2, 3], [(1, 0)], 16) serial = false := by decide
example : checkRows ([2, 3], [(0, 2)], 16) serial = false := by decide

-- Underreporting the suffix sum or the individual charge cannot create a cheap schedule.
example : checkRows ([2, 3], [], 15) [row 2 0 1 4 15, row 1 2 3 12 12] = false := by decide
example : checkRows ([2, 3], [], 15) [row 2 0 1 3 15, row 1 2 3 12 12] = false := by decide

-- Zero-weight jobs still need distinct slots and distinct countdowns.
example : checkRows ([0, 0], [], 0) [row 2 0 1 0 0, row 1 1 2 0 0] = true := by decide
example : checkRows ([0, 0], [], 0) [row 2 0 1 0 0, row 1 0 2 0 0] = false := by decide
example : checkRows ([0, 0], [], 0) [row 1 0 1 0 0, row 1 0 1 0 0] = false := by decide

example (w : List Bool) : verify ([true], w) = false := by
  have h : bitDecode (α := Instance) [true] = none := rfl
  simp [verify, h]

end CSLibExtTest.Complexity.NPComplete.UnitFlowShopChainsWeightedCompletion
