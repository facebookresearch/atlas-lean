/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ParallelMachinesWeightedLateJobsMemNP

/-! # Tests of the weighted late jobs verifier -/

namespace MetaMathlibExt.Complexity.NPComplete.ParallelMachinesWeightedLateJobs

open MetaMathlibExt.BitstringEncoding (bitEncode)
open UniformMachinesWeightedLateJobs (UniformMachinesWeightedLateJobsInstance)

example : parallelMachinesWeightedLateJobsDec 2 ∈ Cslib.Complexity.NP :=
  parallelMachinesWeightedLateJobs_mem_NP 2 (by decide +kernel)

-- Two jobs due at one. Only the second one fits in the late-weight budget.
private def input : List Bool :=
  bitEncode (((([1, 1], [(1, 1)], 1), [1, 1]), [2, 1]) : UniformMachinesWeightedLateJobsInstance)

private def first : Entry := ((0, 0), (0, 1), 0, 0)

-- Finishing exactly at the due date and spending exactly the budget are allowed.
example : verify 1 (input, bitEncode [first, ((1, 0), (0, 0), 0, 1)]) = true := by decide +kernel

-- The same two intervals cannot both be run on machine zero, even with a repeated tag.
example : verify 1 (input, bitEncode [first, ((1, 0), (0, 1), 0, 0)]) = false := by decide +kernel
example : verify 1 (input, bitEncode [first, first]) = false := by decide +kernel

-- Two charged jobs cannot reuse one unit of the budget.
example : verify 1 (bitEncode (((([2, 2], [(1, 1)], 1), [1, 1]), [1, 1]) :
    UniformMachinesWeightedLateJobsInstance),
    bitEncode ([((0, 0), (0, 0), 0, 1), ((1, 0), (0, 0), 0, 1)] : List Entry)) = false := by
  decide +kernel

-- An empty schedule works for zero jobs, but a missing input is not an empty instance.
example : verify 1 (bitEncode (((([], [(1, 1)], 1), []), []) :
    UniformMachinesWeightedLateJobsInstance), []) = true := by decide +kernel
example : verify 1 ([], []) = false := by decide +kernel

end MetaMathlibExt.Complexity.NPComplete.ParallelMachinesWeightedLateJobs
