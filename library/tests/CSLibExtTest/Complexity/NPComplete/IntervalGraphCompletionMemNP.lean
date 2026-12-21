/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.IntervalGraphCompletionMemNP

/-!
# Tests for the sparse interval completion certificate
-/

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.IntervalGraphCompletion

example : intervalGraphCompletionDec ∈ Cslib.Complexity.NP := intervalGraphCompletion_mem_NP

-- A four-cycle with isolated vertices. Two intervals touching at an endpoint count as meeting.
private def cycleInput : IntervalGraphCompletionInstance :=
  (2 ^ 80, [(0, 1), (1, 2), (2, 3), (3, 0)], 1)

private def intervals : Table := [(0, 0, 1), (1, 1, 2), (2, 2, 3), (3, 0, 3)]

example : accepts (bitEncode cycleInput, bitEncode (intervals, ([(1, 3)] : Edges))) = true := by
  rw [accepts_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  simp [cycleInput, intervals, WellFormed, Fits]

-- The same table without the chord fails, even though the budget would allow it.
example : accepts (bitEncode cycleInput, bitEncode (intervals, ([] : Edges))) = false := by
  rw [Bool.eq_false_iff, ne_eq, accepts_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  simp [cycleInput, intervals, WellFormed, Fits]

-- Empty graphs require no rows; the budget must still be positive.
example : accepts (bitEncode ((0, [], 1) : IntervalGraphCompletionInstance),
    bitEncode (([], []) : Table × Edges)) = true := by decide

example : accepts (bitEncode ((0, [], 0) : IntervalGraphCompletionInstance),
    bitEncode (([], []) : Table × Edges)) = false := by decide

example (w : List Bool) : accepts ([], w) = false := by
  have h : bitDecode (α := IntervalGraphCompletionInstance) [] = none := rfl
  simp [accepts, h]
