/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ParallelFixedMachinesWeightedCompletionTimeHardness

/-!
# Tests for the reduction to `Pm||Σw_iC_i`

A list of PARTITION entries becomes an instance on `m` processors: a positive entry `a` gives a job
of length and weight `2 a`, and `m - 2` blocking jobs of length and weight `S`, the sum of the
entries, fill the other processors.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ParallelFixedMachinesWeightedCompletionTime

open SchedulingToMinimizeWeightedCompletionTime (SchedulingToMinimizeWeightedCompletionTimeFeasible)

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec
    (parallelFixedMachinesWeightedCompletionTimeDec 3) :=
  satDec_polyManyOneRed_parallelFixedMachinesWeightedCompletionTime 3 (by norm_num)

-- Without positive entries the instance has no job and the positive bound `1`.
example : target 5 [] = (5, [], 1) := by decide

example : target 5 [0, 0, 0] = (5, [], 1) := by decide

-- On four processors the entries `1, 0, 2, 3` give three jobs and two blocking jobs of length
-- `S = 6`; the bound is `3 · 6² + 2 · (1 + 4 + 9) = 136`.
example : target 4 [1, 0, 2, 3] = (4, [(2, 2), (4, 4), (6, 6), (6, 6), (6, 6)], 136) := by decide

-- On two processors there is no blocking job and the bound is `S² + 2 Σ a²`.
example : target 2 [2, 2] = (2, [(4, 4), (4, 4)], 32) := by decide

example : WellFormed 4 (target 4 [1, 0, 2, 3]) := target_wellFormed (by norm_num) _

-- A split of the entries gives a schedule.
example : SchedulingToMinimizeWeightedCompletionTimeFeasible (target 4 [1, 0, 2, 3]) :=
  ((target_correct (by norm_num) _).mpr ⟨[1, 2], by decide, rfl⟩).2

-- An odd total has no split, so there is no schedule within the bound.
example : ¬ SchedulingToMinimizeWeightedCompletionTimeFeasible (target 3 [1, 2]) := by
  intro h
  obtain ⟨s, -, hs⟩ := (target_correct (by norm_num) _).mp ⟨target_wellFormed (by norm_num) _, h⟩
  change s.sum * 2 = 3 at hs
  omega

-- The total `6` of `1, 1, 4` is even, but no part of the entries sums to `3`.
example : ¬ SchedulingToMinimizeWeightedCompletionTimeFeasible (target 3 [1, 1, 4]) := by
  intro h
  obtain ⟨s, hs, hsum⟩ :=
    (target_correct (by norm_num) _).mp ⟨target_wellFormed (by norm_num) _, h⟩
  change s.sum * 2 = 6 at hsum
  have key : ∀ t ∈ ([1, 1, 4] : List ℕ).sublists, t.sum * 2 ≠ 6 := by decide
  exact key s (List.mem_sublists.2 hs) hsum

end MetaMathlibExt.Complexity.NPComplete.ParallelFixedMachinesWeightedCompletionTime
