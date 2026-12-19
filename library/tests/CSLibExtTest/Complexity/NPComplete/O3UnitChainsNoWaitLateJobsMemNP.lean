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

open MetaMathlibExt.BitstringEncoding (bitEncode bitDecode_bitEncode)
open F3UnitChainsLateJobs (F3UnitChainsLateJobsInstance)

example : o3UnitChainsNoWaitLateJobsDec ∈ Cslib.Complexity.NP :=
  o3UnitChainsNoWaitLateJobs_mem_NP

private def accepts (i : F3UnitChainsLateJobsInstance) (rs : List Row) : Prop :=
  verify (bitEncode i, bitEncode rs) = true

private theorem accepts_iff (i : F3UnitChainsLateJobsInstance) (rs : List Row) :
    accepts i rs ↔ Valid i rs :=
  verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)

-- The empty schedule requires no certificate bits, but a missing input is malformed.
example : accepts ([], [], 0) [] := by
  rw [accepts_iff, Valid]
  decide
example : verify ([], []) = false := by decide
example : verify (bitEncode (([3], [], 0) : F3UnitChainsLateJobsInstance), [true]) = false := by
  decide

-- Two jobs share all three time slots, in different machine orders.
example : accepts ([3, 3], [], 0) [((0, 0, 1, 2), false), ((0, 1, 2, 0), false)] := by
  rw [accepts_iff, Valid]
  decide

-- A collision on just one machine, or a gap within one job, invalidates the schedule.
example : ¬ accepts ([3, 3], [], 0) [((0, 0, 1, 2), false), ((0, 1, 0, 2), false)] := by
  rw [accepts_iff, Valid]
  decide
example : ¬ accepts ([4], [], 0) [((0, 0, 1, 3), false)] := by
  rw [accepts_iff, Valid]
  decide

private def chainRows : List Row := [((0, 1, 2, 0), false), ((3, 5, 4, 3), true)]

-- Job 0 finishes on time, job 1 starts at that instant and misses its due date by one.
example : accepts ([3, 5], [(0, 1)], 1) chainRows := by
  rw [accepts_iff, Valid]
  decide
example : ¬ accepts ([3, 5], [(0, 1)], 0) chainRows := by
  rw [accepts_iff, Valid]
  decide
example : ¬ accepts ([3, 5], [(1, 0)], 1) chainRows := by
  rw [accepts_iff, Valid]
  decide
example : ¬ accepts ([3, 5], [(0, 1), (0, 1)], 1) chainRows := by
  rw [accepts_iff, Valid]
  decide
example : ¬ accepts ([3, 5], [(0, 2)], 1) chainRows := by
  rw [accepts_iff, Valid]
  decide

end MetaMathlibExt.Complexity.NPComplete.O3UnitChainsNoWaitLateJobs
