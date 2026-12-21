/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.BoundedParallelBatchingReleaseCompletionMemNP

/-!
# Tests for the bounded parallel batching verifier

The first two jobs start together at time one, so even the shorter job finishes at time
three. The last job starts exactly when that batch finishes. The rows give suffix sums,
starts, slots, finishes and slack.
-/

namespace CSLibExtTest.Complexity.NPComplete.BoundedParallelBatchingReleaseCompletionMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.BoundedParallelBatchingReleaseCompletion

private def input : Inst := (2, [(2, 1), (1, 0), (1, 3)], 10)

private def schedule : List Row := [(10, 1, 0, 3, 0), (7, 1, 1, 3, 1), (4, 3, 0, 4, 0)]

example : verify (bitEncode input, bitEncode schedule) = true := by decide +kernel

-- The sum counts the first batch twice, not once.
example : verify (bitEncode ((2, input.2.1, 9) : Inst), bitEncode schedule) = false := by
  decide +kernel

-- Two claims on slot zero in the same batch.
example : verify (bitEncode input, bitEncode ([(10, 1, 0, 3, 0), (7, 1, 0, 3, 1),
    (4, 3, 0, 4, 0)] : List Row)) = false := by decide +kernel

-- The release date now rules out the first start.
example : verify (bitEncode ((2, [(2, 2), (1, 0), (1, 3)], 10) : Inst),
    bitEncode schedule) = false := by decide +kernel

-- A corrupted middle suffix sum, despite an unchanged total.
example : verify (bitEncode input, bitEncode ([(10, 1, 0, 3, 0), (6, 1, 1, 3, 1),
    (4, 3, 0, 4, 0)] : List Row)) = false := by decide +kernel

-- Identical jobs can share a batch, but they still require distinct slots and both count.
example : verify (bitEncode ((2, [(1, 0), (1, 0), (1, 0)], 4) : Inst), bitEncode
    ([(4, 0, 0, 1, 0), (3, 0, 1, 1, 0), (2, 1, 0, 2, 0)] : List Row)) = true := by
  decide +kernel

-- All three local timing checks pass, but the second batch overlaps the first.
example : verify (bitEncode ((2, [(2, 1), (1, 0), (1, 2)], 9) : Inst), bitEncode
    ([(9, 1, 0, 3, 0), (6, 1, 1, 3, 1), (3, 2, 0, 3, 0)] : List Row)) = false := by
  decide +kernel

example : verify ([], bitEncode schedule) = false := by decide +kernel

example : verify (bitEncode input, [true]) = false := by decide +kernel

example : boundedParallelBatchingReleaseCompletionDec ∈ Cslib.Complexity.NP :=
  boundedParallelBatchingReleaseCompletion_mem_NP

end CSLibExtTest.Complexity.NPComplete.BoundedParallelBatchingReleaseCompletionMemNP
