/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MultipurposeUnitOpenShopReleaseLateJobsMemNP

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeUnitOpenShopReleaseLateJobs

example : multipurposeUnitOpenShopReleaseLateJobsDec ∈ Cslib.Complexity.NP :=
  multipurposeUnitOpenShopReleaseLateJobs_mem_NP

-- Two jobs sharing a machine. The second job cannot be on time at its release date.
private abbrev two : Inst := ((1, [[0]], [[1], [1]], 1), [(0, 1), (1, 1)])

example : check two ([0, 1, 2], [(1, [(0, 0)]), (0, [(1, 0)])]) := by
  simp [check, shape, Covers, Each, slots, ticket, op]

-- A missing job index cannot hide an operation from the check.
example : ¬ check two ([0, 2], [(1, [(0, 0)])]) := by
  simp [check, Covers, two]

-- Even if the first job finishes on time, the late ticket cannot be used twice.
example : ¬ check two ([0, 1, 2], [(0, [(0, 0)]), (0, [(1, 0)])]) := by
  simp [check, two, Each, ticket]

-- Simultaneous starts are forbidden on one machine even with enough late tickets.
example : ¬ check ((1, [[0]], [[1], [1]], 2), [(0, 0), (0, 0)])
    ([0, 1, 2], [(0, [(0, 0)]), (1, [(0, 0)])]) := by
  simp [check, slots, Each, op]

-- Two different lists can describe the same machine set, even with no jobs to schedule.
example : ¬ check ((2, [[0, 1], [1, 0, 1]], [], 0), []) ([0, 1, 2], []) := by
  simp [check, shape, Each]

end MetaMathlibExt.Complexity.NPComplete.MultipurposeUnitOpenShopReleaseLateJobs
