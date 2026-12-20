/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.SchedulingToMinimizeWeightedCompletionTimeHardness

/-! # Tests for the reduction to weighted completion time -/

namespace MetaMathlibExt.Complexity.NPComplete.SchedulingToMinimizeWeightedCompletionTime

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec
    schedulingToMinimizeWeightedCompletionTimeDec :=
  satDec_polyManyOneRed_schedulingToMinimizeWeightedCompletionTime

-- Zero entries produce no job; even an empty schedule must have a positive threshold.
example : target [] = (2, [], 1) := by decide
example : target [0, 0] = (2, [], 1) := by decide

-- Two equal occurrences can run on different processors, exactly at the bound.
example : target [3, 0, 3] = (2, [(6, 6), (6, 6)], 72) := by decide

example : SchedulingToMinimizeWeightedCompletionTimeFeasible (target [3, 0, 3]) :=
  (target_correct _).mp ⟨[3], by decide, rfl⟩

-- With an odd total the load difference cannot vanish.
example : ¬ SchedulingToMinimizeWeightedCompletionTimeFeasible (target [1, 2]) := by
  intro h
  obtain ⟨ys, -, hy⟩ := (target_correct _).mpr h
  change ys.sum * 2 = 3 at hy
  omega

#print axioms satDec_polyManyOneRed_schedulingToMinimizeWeightedCompletionTime

end MetaMathlibExt.Complexity.NPComplete.SchedulingToMinimizeWeightedCompletionTime
