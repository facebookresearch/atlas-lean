/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.O2UnitChainsLateJobsMemNP

/-!
# Tests for the two-machine open-shop verifier

Exercise both empty and nonempty tables, the due-date boundary, repeated arcs, simultaneous
operations, a missing index and a noncanonical due date.
-/

namespace CSLibExtTest.Complexity.NPComplete.O2UnitChainsLateJobsMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.O2UnitChainsLateJobs
open MetaMathlibExt.Complexity.NPComplete.F3UnitChainsLateJobs (F3UnitChainsLateJobsInstance)

example : o2UnitChainsLateJobsDec ∈ Cslib.Complexity.NP := o2UnitChainsLateJobs_mem_NP

private def accepts (i : F3UnitChainsLateJobsInstance) (c : Certificate) : Bool :=
  verify (bitEncode i, bitEncode c)

example : accepts ([], [], 0) (1, [], [], []) = true := by decide

-- Only job 1 is late. Its first operation can start when job 0 finishes, at time 2.
example : accepts ([2, 3], [(0, 1)], 1) (2, [1], [(1, 0), (2, 3)], [1]) = true := by decide

example : accepts ([2, 3], [(0, 1)], 1) (2, [1], [(1, 0), (2, 3)], [0]) = false := by decide

-- A duplicated arc cannot be hidden by omitting the second row from the scan.
example : accepts ([2, 4], [(0, 1), (0, 1)], 0) (2, [1], [(0, 1), (2, 3)], []) = false := by
  decide

example : accepts ([2, 4], [(0, 1), (0, 1)], 0) (2, [0], [(0, 1), (2, 3)], []) = false := by
  decide

-- A machine collision and a collision within one job, respectively.
example : accepts ([2, 2], [], 0) (2, [1], [(0, 1), (0, 1)], []) = false := by decide

example : accepts ([2], [], 0) (1, [], [(1, 1)], []) = false := by decide

-- The binary payload `[false]` also decodes to 2.
example : verify (delimit (delimit [false]) ++ delimit [],
    bitEncode ((1, [], [(1, 0)], []) : Certificate)) = true := by decide

example : verify ([true], bitEncode ((1, [], [], []) : Certificate)) = false := by decide

end CSLibExtTest.Complexity.NPComplete.O2UnitChainsLateJobsMemNP
