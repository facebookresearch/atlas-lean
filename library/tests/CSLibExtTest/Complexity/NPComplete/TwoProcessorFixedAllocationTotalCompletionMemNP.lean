/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TwoProcessorFixedAllocationTotalCompletionMemNP

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorFixedAllocationTotalCompletion

open MetaMathlibExt.BitstringEncoding (bitEncode delimit)

example : twoProcessorFixedAllocationTotalCompletionDec ∈ Cslib.Complexity.NP :=
  twoProcessorFixedAllocationTotalCompletion_mem_NP

private def accepts (i : Inst) (rs : List Row) : Bool := verify (bitEncode i, bitEncode rs)

-- The two sentinel rows compare even with no jobs. A truncated frame is not an empty list.
example : accepts ([], 0) [] = true := by decide
example : verify ([true], []) = false := by decide
example : verify (bitEncode (([], 0) : Inst), [true]) = false := by decide

-- Equal finish times are possible on disjoint processors, but not on the same processor.
example : accepts ([(1, [0]), (1, [1])], 2) [(0, 1, 1, 0), (0, 1, 2, 1)] = true := by decide
example : accepts ([(1, [0]), (1, [0])], 2) [(0, 1, 1, 0), (0, 1, 2, 0)] = false := by decide
-- Forging equal running sums cannot bypass the conflict test.
example : accepts ([(1, [0]), (1, [0])], 2) [(0, 1, 1, 0), (0, 1, 1, 0)] = false := by decide

-- Code 2 covers either ordering of both processors, but not a repeated processor.
example : accepts ([(1, [1, 0]), (1, [0])], 3) [(0, 1, 1, 2), (1, 2, 3, 0)] = true := by decide
example : accepts ([(1, [0, 1]), (1, [0])], 2) [(0, 1, 1, 2), (1, 2, 3, 0)] = false := by decide
example : accepts ([(1, [0, 0])], 1) [(0, 1, 1, 2)] = false := by decide
example : accepts ([(0, [0])], 0) [(0, 0, 0, 0)] = false := by decide

-- The one-bit noncanonical payload [false] represents 2, both as duration and as bound.
example : verify (delimit (delimit (delimit [false] ++ bitEncode ([0] : List ℕ))) ++ [false],
    bitEncode ([(0, 2, 2, 0)] : List Row)) = true := by decide

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorFixedAllocationTotalCompletion
