/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.UnboundedParallelBatchingWeightedLateJobsMemNP

/-!
# Tests for the unbounded parallel-batching weighted late jobs verifier
-/

namespace CSLibExtTest.Complexity.NPComplete.UnboundedParallelBatchingWeightedLateJobsMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.UnboundedParallelBatchingWeightedLateJobs

example : unboundedParallelBatchingWeightedLateJobsDec ∈ Cslib.Complexity.NP :=
  unboundedParallelBatchingWeightedLateJobs_mem_NP

private def jobs : List JobData := [(2, 0, 2, 5), (3, 0, 3, 7)]
private def input (k : ℕ) := bitEncode ((jobs, k) : Inst)

-- In one batch both jobs finish at 3: the first is late and the second finishes on time.
private def together : Certificate := ([((2, 2, 5), 0, 3), ((3, 3, 7), 0, 3)], [5, 0])

example : verify (input 5, bitEncode together) = true := by decide +kernel
example : verify (input 4, bitEncode together) = false := by decide +kernel
example : verify (input 5, bitEncode (together.1, [0, 0])) = false := by decide +kernel

-- The first row cannot underreport the batch length to avoid a charge.
example : verify (input 0, bitEncode
    (([((2, 2, 5), 0, 2), ((3, 3, 7), 0, 3)], [0, 0]) : Certificate)) = false := by decide +kernel

private def apart (s : ℕ) : Certificate := ([((2, 2, 5), 0, 2), ((3, 3, 7), s, 3)], [0, 7])

example : verify (input 7, bitEncode (apart 2)) = true := by decide +kernel
example : verify (input 7, bitEncode (apart 1)) = false := by decide +kernel

private def delayed : Certificate := ([((2, 2, 5), 1, 2), ((3, 3, 7), 3, 3)], [5, 7])

example : verify (input 11, bitEncode delayed) = false := by decide +kernel
example : verify (input 12, bitEncode delayed) = true := by decide +kernel

-- Reject an otherwise valid witness if the input violates the zero-release convention.
example : verify (bitEncode (((2, 1, 2, 5) :: jobs.tail, 5) : Inst),
    bitEncode together) = false := by decide +kernel

-- A successful decode need not be canonical (the last zero bit in the bound is redundant).
private def raw := delimit (bitEncode jobs) ++ [true, false, true, false]

example : raw ≠ input 5 := by decide +kernel
example : verify (raw, bitEncode together) = true := by decide +kernel

example : verify (bitEncode (([], 0) : Inst), bitEncode (([], []) : Certificate)) = true := by
  decide +kernel
example : verify ([], bitEncode together) = false := by decide +kernel
example : verify (input 5, []) = false := by decide +kernel

end CSLibExtTest.Complexity.NPComplete.UnboundedParallelBatchingWeightedLateJobsMemNP
