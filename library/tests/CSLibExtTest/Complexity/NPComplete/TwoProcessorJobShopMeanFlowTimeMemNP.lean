/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TwoProcessorJobShopMeanFlowTimeMemNP

/-! # Two-processor job-shop mean flow time certificate tests -/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorJobShopMeanFlowTime

open JobShopScheduling

example : twoProcessorJobShopMeanFlowTimeDec ∈ Cslib.Complexity.NP :=
  twoProcessorJobShopMeanFlowTime_mem_NP

-- No jobs need no start times, but there must be two processors and a positive bound.
example : check ((2, [], 1), []) = true := by decide
example : check ((2, [], 0), []) = false := by decide
example : check ((3, [], 1), []) = false := by decide

-- Every job must have a task.
example : check ((2, [[]], 1), [[]]) = false := by decide

-- One job: a task of length `2` on processor `1`, then a task of length `1` on processor `2`. It
-- completes at time `3`.
private def single (K : ℕ) : JobShopSchedulingInstance := (2, [[(2, 1), (1, 2)]], K)

example : check (single 3, [[0, 2]]) = true := by decide

-- A completion time above the bound is rejected.
example : check (single 2, [[0, 2]]) = false := by decide

-- The second task may not start before the first one ends.
example : check (single 4, [[0, 1]]) = false := by decide

-- Consecutive tasks of a job on the same processor make the instance malformed.
example : check ((2, [[(1, 1), (1, 1)]], 4), [[0, 1]]) = false := by decide

-- So does a task on a processor other than `1` and `2`.
example : check ((2, [[(1, 3)]], 1), [[0]]) = false := by decide

-- Two jobs of one task of length `1` on processor `1`: they run one after the other, completing at
-- times `1` and `2`.
private def pair : JobShopSchedulingInstance := (2, [[(1, 1)], [(1, 1)]], 3)

example : check (pair, [[0], [1]]) = true := by decide

-- Overlapping tasks on one processor are rejected, whether or not they start at the same time.
example : check (pair, [[0], [0]]) = false := by decide
example : check ((2, [[(2, 1)], [(2, 1)]], 5), [[0], [1]]) = false := by decide

-- A start time that the certificate leaves out counts as `0`.
example : check (pair, [[1]]) = true := by decide
example : check (pair, [[0]]) = false := by decide

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorJobShopMeanFlowTime
