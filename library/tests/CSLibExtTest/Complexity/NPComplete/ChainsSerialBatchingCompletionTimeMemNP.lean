/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ChainsSerialBatchingCompletionTimeMemNP

/-!
# Serial batching: checks on decoded certificates
-/

namespace CSLibExtTest.Complexity.NPComplete.ChainsSerialBatchingCompletionTimeMemNP

open MetaMathlibExt.Complexity.NPComplete.ChainsSerialBatchingCompletionTime

example : chainsSerialBatchingCompletionTimeDec ∈ Cslib.Complexity.NP :=
  chainsSerialBatchingCompletionTime_mem_NP

-- With a set-up of two and jobs of lengths one and two, distinct batches finish at 3 and 7.
private def input (k : ℕ) : Inst := ([1, 2], [(0, 1)], 2, k)

example : check (input 10, [1, 2]) = true := by decide +kernel
example : check (input 9, [1, 2]) = false := by decide +kernel

-- Both jobs may also complete together at 5, despite the precedence edge.
example : check (input 10, [1, 1]) = true := by decide +kernel

-- The reversed order meets this bound, but violates precedence.
example : check (input 11, [2, 1]) = false := by decide +kernel

-- A missing batch number counts as zero, and zero is not a batch number.
example : check (([1, 2], [], 2, 10), [1]) = false := by decide +kernel
example : check (([1, 2], [], 2, 10), [0, 0]) = false := by decide +kernel

-- Numbers beyond the last job are ignored.
example : check (input 10, [1, 2, 7]) = true := by decide +kernel

-- A chain of three jobs needs all three of its pairs.
example : check (([0, 0, 0], [(0, 1), (0, 2), (1, 2)], 0, 0), [1, 1, 1]) = true := by
  decide +kernel
example : check (([0, 0, 0], [(0, 1), (1, 2)], 0, 0), [1, 1, 1]) = false := by decide +kernel

-- Two immediate successors do not form a chain, and neither do two immediate predecessors.
example : check (([0, 0, 0], [(0, 1), (0, 2)], 0, 0), [1, 1, 1]) = false := by decide +kernel
example : check (([0, 0, 0], [(0, 2), (1, 2)], 0, 0), [1, 1, 1]) = false := by decide +kernel

example : check (([], [], 0, 0), []) = true := by decide +kernel

end CSLibExtTest.Complexity.NPComplete.ChainsSerialBatchingCompletionTimeMemNP
