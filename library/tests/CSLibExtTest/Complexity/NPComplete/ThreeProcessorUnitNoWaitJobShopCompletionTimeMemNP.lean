/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ThreeProcessorUnitNoWaitJobShopCompletionTimeMemNP

/-! # Checks on the total completion time verifier -/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeProcessorUnitNoWaitJobShopCompletionTime

open JobShopScheduling (JobShopSchedulingInstance)

example : threeProcessorUnitNoWaitJobShopCompletionTimeDec ∈ Cslib.Complexity.NP :=
  threeProcessorUnitNoWaitJobShopCompletionTime_mem_NP

-- Empty job collection and empty job. There must be three processors and a positive bound.
example : check ((3, [], 1), []) = true := by decide
example : check ((3, [[]], 1), [0]) = false := by decide
example : check ((2, [], 1), []) = false := by decide
example : check ((3, [], 0), []) = false := by decide

-- The two jobs can overlap on different processors. Their completions sum to three.
private def jobs (K : ℕ) : JobShopSchedulingInstance := (3, [[(1, 1), (1, 2)], [(1, 2)]], K)

example : check (jobs 3, [0, 0]) = true := by decide
example : check (jobs 2, [0, 0]) = false := by decide

-- A collision between jobs, and a later start of the second job that avoids it.
example : check (jobs 4, [0, 1]) = false := by decide
example : check (jobs 5, [0, 2]) = true := by decide
example : check (jobs 4, [0, 2]) = false := by decide

-- A start time that the certificate leaves out counts as `0`, and further entries are ignored.
example : check (jobs 3, [0]) = true := by decide
example : check (jobs 4, [1]) = true := by decide
example : check (jobs 3, [0, 0, 7]) = true := by decide

-- Consecutive tasks of a job on one processor, a task of length two, and a processor out of range.
example : check ((3, [[(1, 1), (1, 1)]], 4), [0]) = false := by decide
example : check ((3, [[(1, 1), (1, 2), (1, 1)]], 4), [0]) = true := by decide
example : check ((3, [[(2, 1)]], 4), [0]) = false := by decide
example : check ((3, [[(1, 4)]], 4), [0]) = false := by decide
example : check ((3, [[(1, 0)]], 4), [0]) = false := by decide

end MetaMathlibExt.Complexity.NPComplete.ThreeProcessorUnitNoWaitJobShopCompletionTime
