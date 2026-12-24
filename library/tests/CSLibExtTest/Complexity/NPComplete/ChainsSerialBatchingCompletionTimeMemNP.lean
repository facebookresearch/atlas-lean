/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ChainsSerialBatchingCompletionTimeMemNP

/-!
# Serial batching: checks on raw certificates
-/

namespace CSLibExtTest.Complexity.NPComplete.ChainsSerialBatchingCompletionTimeMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.ChainsSerialBatchingCompletionTime

example : chainsSerialBatchingCompletionTimeDec ∈ Cslib.Complexity.NP :=
  chainsSerialBatchingCompletionTime_mem_NP

private abbrev Witness := ℕ × List ℕ × List ℕ × List ℕ × List (List ℕ × List ℕ) × ℕ

-- With a set-up of two and jobs of lengths one and two, distinct batches finish at 3 and 7.
private def input (k : ℕ) := bitEncode (([1, 2], [(0, 1)], 2, k) : Inst)

private def separate := bitEncode ((2, [0, 1], [1, 2], [3, 7],
  [([2], [1, 0]), ([2, 2], [1, 2])], 10) : Witness)

example : verify (input 10, separate) = true := by decide +kernel
example : verify (input 9, separate) = false := by decide +kernel

-- Both jobs may also complete together at 5, despite the precedence edge.
example : verify (input 10, bitEncode ((2, [0, 1], [1, 1], [5, 5],
    [([2], [1, 2]), ([2], [1, 2])], 10) : Witness)) = true := by decide +kernel

-- The reversed order meets this bound, but violates precedence.
example : verify (input 11, bitEncode ((2, [0, 1], [2, 1], [7, 4],
    [([2, 2], [1, 2]), ([2], [0, 2])], 11) : Witness)) = false := by decide +kernel

-- Omitting job 1 from the enumeration cannot hide a failed check.
example : indexCheck (bitEncode ([0, 0] : List ℕ)) (bitEncode (2 : ℕ)) = false := by decide

-- Two immediate successors do not form a chain.
example : chains (bitEncode ([0, 1, 2] : List ℕ))
    (bitEncode ([(0, 1), (0, 2)] : List (ℕ × ℕ))) (bitEncode ([0, 0, 0] : List ℕ)) = false := by
  decide

example : verify ([true], separate) = false := by decide

example : verify (bitEncode (([], [], 0, 0) : Inst),
    bitEncode ((0, [], [], [], [], 0) : Witness)) = true := by decide +kernel

end CSLibExtTest.Complexity.NPComplete.ChainsSerialBatchingCompletionTimeMemNP
