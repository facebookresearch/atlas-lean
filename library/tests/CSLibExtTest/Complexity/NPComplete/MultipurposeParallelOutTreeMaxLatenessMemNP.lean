/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MultipurposeParallelOutTreeMaxLatenessMemNP

/-! # Tests for the out-tree schedule certificate -/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelOutTreeMaxLateness

example : multipurposeParallelOutTreeMaxLatenessDec ∈ Cslib.Complexity.NP :=
  multipurposeParallelOutTreeMaxLateness_mem_NP

private def jobs (arcs : List (ℕ × ℕ)) : Inst :=
  ((1, [[(1, [1])], [(1, [1])], [(1, [1])]], 0), arcs, [2, 3, 4], (0, 1))

private def schedule (desc : List ℕ) : Cert :=
  (3, [0, 1, 2], [(1, 0, 1, 2, desc), (1, 1, 2, 3, [2]), (1, 2, 3, 4, [])])

-- The shortcut into job 2 is not an extra immediate predecessor. All three jobs
-- finish exactly one unit early, as required by the negative lateness bound.
example : valid (jobs [(0, 1), (1, 2), (0, 2)]) (schedule [1, 2]) := by
  simp [valid, shape, indices, localTest, pairTest, covers, reaches, start, row, jobs, schedule,
    List.getD]

-- Two incomparable parents really do violate the out-tree condition.
example : ¬ valid (jobs [(0, 2), (1, 2)]) (schedule [2]) := by
  simp [valid, shape, indices, localTest, pairTest, covers, reaches, start, row, jobs, schedule,
    List.getD]

-- A table containing only the direct arcs misses a strict descendant.
example : ¬ valid (jobs [(0, 1), (1, 2)]) (schedule [1]) := by
  simp [valid, shape, indices, localTest, pairTest, covers, reaches, start, row, jobs, schedule,
    List.getD]

-- A certificate cannot skip a job by omitting its index from the loops.
example : ¬ indices (3, [0, 2], []) := by unfold indices; decide

end MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelOutTreeMaxLateness
