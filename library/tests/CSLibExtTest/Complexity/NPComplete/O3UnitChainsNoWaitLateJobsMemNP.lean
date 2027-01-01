/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.O3UnitChainsNoWaitLateJobsMemNP

/-! # Tests for the no-wait open-shop verifier -/

namespace MetaMathlibExt.Complexity.NPComplete.O3UnitChainsNoWaitLateJobs

open MetaMathlibExt.BitstringEncoding (bitDecode bitEncode delimit)
open F3UnitChainsLateJobs (F3UnitChainsLateJobsInstance)

example : o3UnitChainsNoWaitLateJobsDec ∈ Cslib.Complexity.NP :=
  o3UnitChainsNoWaitLateJobs_mem_NP

-- The empty schedule requires no certificate bits, but a missing input is malformed.
example : Valid ([], [], 0) [] := by decide
example : o3UnitChainsNoWaitLateJobsDec [] = false := rfl
example : bitDecode (α := F3UnitChainsLateJobsInstance × List Row)
    (delimit (bitEncode (([3], [], 0) : F3UnitChainsLateJobsInstance)) ++ [true]) = none := rfl

-- Two jobs share all three time slots, in different machine orders.
example : Valid ([3, 3], [], 0) [((0, 0, 1, 2), false), ((0, 1, 2, 0), false)] := by decide

-- A collision on just one machine, or a gap within one job, invalidates the schedule.
example : ¬ Valid ([3, 3], [], 0) [((0, 0, 1, 2), false), ((0, 1, 0, 2), false)] := by decide
example : ¬ Valid ([4], [], 0) [((0, 0, 1, 3), false)] := by decide

private def chainRows : List Row := [((0, 1, 2, 0), false), ((3, 5, 4, 3), true)]

-- Job 0 finishes on time, job 1 starts at that instant and misses its due date by one.
example : Valid ([3, 5], [(0, 1)], 1) chainRows := by decide
example : ¬ Valid ([3, 5], [(0, 1)], 0) chainRows := by decide
example : ¬ Valid ([3, 5], [(1, 0)], 1) chainRows := by decide
example : ¬ Valid ([3, 5], [(0, 1), (0, 1)], 1) chainRows := by decide
example : ¬ Valid ([3, 5], [(0, 2)], 1) chainRows := by decide

end MetaMathlibExt.Complexity.NPComplete.O3UnitChainsNoWaitLateJobs
