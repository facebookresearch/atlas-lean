/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.BoundedParallelBatchingReleaseMakespanMemNP

/-! # Tests of the bounded parallel-batching makespan verifier -/

namespace CSLibExtTest.Complexity.NPComplete.BoundedParallelBatchingReleaseMakespanMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.BoundedParallelBatchingReleaseMakespan

example : boundedParallelBatchingReleaseMakespanDec ∈ Cslib.Complexity.NP :=
  boundedParallelBatchingReleaseMakespan_mem_NP

private def input (b d : ℕ) := bitEncode ((b, [(2, 1), (1, 0), (1, 0)], d) : Instance)

private def witness (b : ℕ) (r : List Row) := bitEncode (List.replicate b (0 : ℕ), r)

-- The first two jobs share a batch. The last starts at its completion and meets the deadline.
example : verify (input 2 4, witness 2 [(1, 3), (1, 2), (3, 4)]) = true := by decide +kernel

-- Starting after the shorter job alone is not enough.
example : verify (input 2 4, witness 2 [(1, 3), (1, 2), (2, 3)]) = false := by decide +kernel

-- Capacity, release and deadline violations, respectively.
example : verify (input 1 4, witness 1 [(1, 3), (1, 2), (3, 4)]) = false := by decide +kernel
example : verify (input 2 4, witness 2 [(0, 2), (0, 1), (2, 3)]) = false := by decide +kernel
example : verify (input 2 3, witness 2 [(1, 3), (1, 2), (3, 4)]) = false := by decide +kernel

-- Two spellings of the same start time must not evade the multiplicity check.
example : verify (input 1 4, delimit (bitEncode [(0 : ℕ)]) ++
    (delimit (delimit [false] ++ bitEncode (4 : ℕ)) ++
      bitEncode ([(2, 3), (0, 1)] : List Row))) = false := by decide +kernel

example : verify ([], []) = false := by decide

end CSLibExtTest.Complexity.NPComplete.BoundedParallelBatchingReleaseMakespanMemNP
