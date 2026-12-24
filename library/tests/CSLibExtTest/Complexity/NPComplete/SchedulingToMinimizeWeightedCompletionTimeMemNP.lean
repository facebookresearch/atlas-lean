/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.SchedulingToMinimizeWeightedCompletionTimeMemNP

/-!
# SCHEDULING TO MINIMIZE WEIGHTED COMPLETION TIME: NP membership tests

The tests run the certificate check on three tasks with (length, weight) `(1, 2)`, `(2, 1)` and
`(1, 1)`, started at times `0`, `0` and `1`. Two tasks run at each of the times `0` and `1`, and the
weighted completions are `1 · 2`, `2 · 1` and `2 · 1`, with sum `6`. With two processors and the
bound `6` the certificate passes, and it gives a feasible schedule. It fails with one processor,
with the bound `5`, with a mask that leaves out a running task, with a completion time other than
the start plus the length, with a weighted completion other than the completion times the weight,
and with a list of weighted completions other than the rows'.
-/

namespace CSLibExtTest.Complexity.NPComplete.SchedulingToMinimizeWeightedCompletionTimeMemNP

open MetaMathlibExt.Complexity.NPComplete.SchedulingToMinimizeWeightedCompletionTime

-- The rows `(σ(t), C(t), P(t), mask)` of the schedule `0, 0, 1`.
example : accepts (2, [(1, 2), (2, 1), (1, 1)], 6)
    ([(0, 1, 2, [1, 1, 0]), (0, 2, 2, [1, 1, 0]), (1, 2, 2, [0, 1, 1])], [2, 2, 2]) = true := by
  decide

-- The passing certificate gives a feasible schedule.
example : SchedulingToMinimizeWeightedCompletionTimeFeasible (2, [(1, 2), (2, 1), (1, 1)], 6) :=
  (accepts_sound (c := ([(0, 1, 2, [1, 1, 0]), (0, 2, 2, [1, 1, 0]), (1, 2, 2, [0, 1, 1])],
    [2, 2, 2])) (by decide)).2

-- With one processor, two tasks still run at time `0`.
example : accepts (1, [(1, 2), (2, 1), (1, 1)], 6)
    ([(0, 1, 2, [1, 1, 0]), (0, 2, 2, [1, 1, 0]), (1, 2, 2, [0, 1, 1])], [2, 2, 2]) = false := by
  decide

-- The weighted completion time `6` exceeds the bound `5`.
example : accepts (2, [(1, 2), (2, 1), (1, 1)], 5)
    ([(0, 1, 2, [1, 1, 0]), (0, 2, 2, [1, 1, 0]), (1, 2, 2, [0, 1, 1])], [2, 2, 2]) = false := by
  decide

-- The mask of the third task leaves out the second one, which runs at time `1`.
example : accepts (2, [(1, 2), (2, 1), (1, 1)], 6)
    ([(0, 1, 2, [1, 1, 0]), (0, 2, 2, [1, 1, 0]), (1, 2, 2, [0, 0, 1])], [2, 2, 2]) = false := by
  decide

-- The second task cannot complete at time `3`: it starts at `0` and has length `2`.
example : accepts (2, [(1, 2), (2, 1), (1, 1)], 6)
    ([(0, 1, 2, [1, 1, 0]), (0, 3, 3, [1, 1, 0]), (1, 2, 2, [0, 1, 1])], [2, 3, 2]) = false := by
  decide

-- The first task's weighted completion is `1 · 2 = 2`, not `1`.
example : accepts (2, [(1, 2), (2, 1), (1, 1)], 6)
    ([(0, 1, 1, [1, 1, 0]), (0, 2, 2, [1, 1, 0]), (1, 2, 2, [0, 1, 1])], [1, 2, 2]) = false := by
  decide

-- The list of weighted completions must be the rows' list `[2, 2, 2]`.
example : accepts (2, [(1, 2), (2, 1), (1, 1)], 6)
    ([(0, 1, 2, [1, 1, 0]), (0, 2, 2, [1, 1, 0]), (1, 2, 2, [0, 1, 1])], [2, 2, 1]) = false := by
  decide

example : schedulingToMinimizeWeightedCompletionTimeDec ∈ Cslib.Complexity.NP :=
  schedulingToMinimizeWeightedCompletionTime_mem_NP

end CSLibExtTest.Complexity.NPComplete.SchedulingToMinimizeWeightedCompletionTimeMemNP
