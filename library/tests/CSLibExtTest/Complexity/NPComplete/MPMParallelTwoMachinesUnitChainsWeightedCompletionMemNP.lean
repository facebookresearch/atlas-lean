/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletionMemNP

/-! # Tests for the weighted completion schedule certificate -/

namespace MetaMathlibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion

example : mpmParallelTwoMachinesUnitChainsWeightedCompletionDec ∈ Cslib.Complexity.NP :=
  mpmParallelTwoMachinesUnitChainsWeightedCompletion_mem_NP

-- There is no row in the empty schedule.
example : check (((2, [], 0), []), []) [] = true := by decide

private def chain (K : ℕ) : Input := (((2, [[(1, [1])], [(1, [2])]], K), [(0, 1)]), [3, 5])

-- The weighted sum is 3 + 2 * 5.
example : check (chain 13) [(0, 1, 0), (0, 2, 1)] = true := by decide
example : check (chain 12) [(0, 1, 0), (0, 2, 1)] = false := by decide

-- Every job needs a row and an eligible machine.
example : check (chain 13) [(0, 1, 0)] = false := by decide
example : check (chain 13) [(0, 2, 0), (0, 2, 1)] = false := by decide

-- An arc joins jobs with the same label, and simultaneous jobs must still respect arcs.
example : check (chain 13) [(0, 1, 0), (1, 2, 1)] = false := by decide
example : check (chain 13) [(0, 1, 0), (0, 2, 0)] = false := by decide

-- A zero weight allows completion after the numerical bound, but not a machine collision.
private def freeJobs : Input := (((2, [[(1, [1])], [(1, [1])]], 0), []), [0, 0])

example : check freeJobs [(0, 1, 0), (1, 1, 1)] = true := by decide
example : check freeJobs [(0, 1, 0), (1, 1, 0)] = false := by decide
example : check freeJobs [(0, 1, 0), (1, 2, 0)] = false := by decide

-- Jobs that no path joins need different labels.
example : check freeJobs [(0, 1, 0), (0, 1, 1)] = false := by decide

-- A chain may list an arc that skips a job, but one job must not immediately precede two others.
private def threeJobs (E : List (ℕ × ℕ)) : Input :=
  (((2, [[(1, [1, 2])], [(1, [1, 2])], [(1, [1, 2])]], 6), E), [1, 1, 1])

example : check (threeJobs [(0, 1), (0, 2), (1, 2)]) [(0, 1, 0), (0, 1, 1), (0, 1, 2)] = true := by
  decide
example : check (threeJobs [(0, 1), (0, 2)]) [(0, 1, 0), (0, 1, 1), (0, 1, 2)] = false := by decide
example : check (threeJobs [(0, 1), (0, 2)]) [(0, 1, 0), (0, 1, 1), (0, 2, 1)] = false := by decide

end MetaMathlibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion
