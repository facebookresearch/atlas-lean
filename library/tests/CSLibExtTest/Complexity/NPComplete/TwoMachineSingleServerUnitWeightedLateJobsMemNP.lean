/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TwoMachineSingleServerUnitWeightedLateJobsMemNP

/-!
# Checks for two machines with a single server, unit processing times, weighted late jobs
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoMachineSingleServerUnitWeightedLateJobs

open TwoMachineSingleServerUnitWeightedTardiness (IsSingleServerSchedule)

example : twoMachineSingleServerUnitWeightedLateJobsDec ∈ Cslib.Complexity.NP :=
  twoMachineSingleServerUnitWeightedLateJobs_mem_NP

/-! ### Removing idle time -/

-- Setups `[0, 1)` and `[5, 7)` on two machines: some schedule on the same machines starts no job
-- later and completes every job by `(1 + 1) + (2 + 1) = 5`.
example : ∃ t' : Fin 2 → ℕ, IsSingleServerSchedule 2 ![1, 2] ![1, 1] ![0, 1] t' ∧
    ∀ j, t' j ≤ ![0, 5] j ∧ t' j + ![1, 2] j + ![1, 1] j ≤ ∑ k, (![1, 2] k + ![1, 1] k) :=
  exists_isSingleServerSchedule_le_sum (by unfold IsSingleServerSchedule; decide)

/-! ### The verifier

Jobs are `(s, w, d)` and slots `((position, machine), (setup start, setup end), (charge, total
before))`; a job completes one time unit after its setup ends. -/

-- Job `0` is set up on `[0, 1)` on machine `0` and completes at `2`, on time; job `1` is set up
-- on `[1, 3)` on machine `1` and completes at `4`, after its due date `3`: the charge is `5`.
example : verdict ([(1, 3, 2), (2, 5, 3)], 5)
    [((1, 0), (0, 1), (0, 0)), ((2, 1), (1, 3), (5, 0))] = true := by decide

-- The same schedule has late weight `5`, above the bound `4`.
example : verdict ([(1, 3, 2), (2, 5, 3)], 4)
    [((1, 0), (0, 1), (0, 0)), ((2, 1), (1, 3), (5, 0))] = false := by decide

-- The server cannot set up both jobs at time `0`.
example : verdict ([(1, 3, 2), (2, 5, 3)], 10)
    [((1, 0), (0, 1), (0, 0)), ((2, 1), (0, 2), (0, 0))] = false := by decide

-- On one machine, job `1` cannot start before job `0` completes at `2`.
example : verdict ([(1, 3, 2), (2, 5, 3)], 10)
    [((1, 0), (0, 1), (0, 0)), ((2, 0), (1, 3), (5, 0))] = false := by decide
example : verdict ([(1, 3, 2), (2, 5, 3)], 5)
    [((1, 0), (0, 1), (0, 0)), ((2, 0), (2, 4), (5, 0))] = true := by decide

-- Jobs without setup use no server time, so two of them may start together on two machines,
-- but not on one.
example : verdict ([(0, 1, 1), (0, 1, 1)], 0)
    [((1, 0), (0, 0), (0, 0)), ((2, 1), (0, 0), (0, 0))] = true := by decide
example : verdict ([(0, 1, 1), (0, 1, 1)], 0)
    [((1, 0), (0, 0), (0, 0)), ((2, 0), (0, 0), (0, 0))] = false := by decide

-- A late job of weight `0` is charged nothing.
example : verdict ([(1, 0, 0)], 0) [((1, 0), (0, 1), (0, 0))] = true := by decide

-- An understated charge, a skipped position and a third machine are rejected.
example : verdict ([(1, 3, 2), (2, 5, 3)], 10)
    [((1, 0), (0, 1), (0, 0)), ((2, 1), (1, 3), (0, 0))] = false := by decide
example : verdict ([(1, 3, 2), (2, 5, 3)], 10)
    [((1, 0), (0, 1), (0, 0)), ((3, 1), (1, 3), (5, 0))] = false := by decide
example : verdict ([(1, 3, 2)], 10) [((1, 2), (0, 1), (0, 0))] = false := by decide

-- Every job needs a slot, and with no jobs the empty certificate meets every bound.
example : verdict ([(1, 3, 2)], 10) [] = false := by decide
example : verdict ([], 0) [] = true := by decide

end MetaMathlibExt.Complexity.NPComplete.TwoMachineSingleServerUnitWeightedLateJobs
