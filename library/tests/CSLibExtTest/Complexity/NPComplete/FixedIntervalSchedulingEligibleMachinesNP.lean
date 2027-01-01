/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.FixedIntervalSchedulingEligibleMachinesNP

/-! # Tests for the fixed-interval schedule certificate -/

namespace MetaMathlibExt.Complexity.NPComplete.FixedIntervalSchedulingEligibleMachines

example : fixedIntervalSchedulingEligibleMachinesDec ∈ Cslib.Complexity.NP :=
  fixedIntervalSchedulingEligibleMachines_mem_NP

-- Identical jobs still have distinct positions. The third job can start at their finish time,
-- but only on machine 1; a repeated eligible machine does not change the answer.
private def jobs (bound : ℕ) : FixedIntervalSchedulingEligibleMachinesInstance :=
  (2, [(0, 4, 3, [0, 1]), (0, 4, 3, [0, 1]), (4, 5, 7, [1, 1])], bound)

example : checkSchedule (jobs 13) [1, 0, 1] = true := by decide
example : checkSchedule (jobs 13) [1, 1, 1] = false := by decide
example : checkSchedule (jobs 13) [1, 0, 0] = false := by decide

-- Rejecting one job loses exactly its weight. A missing entry is not a rejection.
example : checkSchedule (jobs 10) [1, 2, 1] = true := by decide
example : checkSchedule (jobs 10) [1, 99, 1] = true := by decide
example : checkSchedule (jobs 11) [1, 2, 1] = false := by decide
example : checkSchedule (jobs 6) [0, 1] = false := by decide
example : checkSchedule (jobs 13) [1, 0, 1, 1] = false := by decide

-- With no machines, every job can be rejected, but it must still be well formed.
example : checkSchedule (0, [], 0) [] = true := by decide
example : checkSchedule (0, [(1, 2, 5, [])], 0) [0] = true := by decide
example : checkSchedule (0, [(1, 2, 5, [])], 1) [0] = false := by decide
example : checkSchedule (0, [(1, 2, 5, [0])], 0) [0] = false := by decide
example : checkSchedule (0, [(2, 2, 5, [])], 0) [0] = false := by decide

end MetaMathlibExt.Complexity.NPComplete.FixedIntervalSchedulingEligibleMachines
