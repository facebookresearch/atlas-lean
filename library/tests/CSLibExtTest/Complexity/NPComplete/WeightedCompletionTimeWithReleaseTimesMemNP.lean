/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.WeightedCompletionTimeWithReleaseTimesMemNP

/-!
# Checks for weighted completion time with release times
-/

namespace MetaMathlibExt.Complexity.NPComplete.WeightedCompletionTimeWithReleaseTimes

example : weightedCompletionTimeWithReleaseTimesDec ∈ Cslib.Complexity.NP :=
  weightedCompletionTimeWithReleaseTimes_mem_NP

-- Task `(2, 0, 1)` runs on `[0, 2)` with cost `2`, task `(1, 1, 3)` on `[2, 3)` with cost `9`.
example : verdict ([(2, 0, 1), (1, 1, 3)], 11) [(2, 2, 0, 2), (11, 9, 2, 3)] = true := by decide

-- The same schedule has weighted completion time `11`, above the bound `10`.
example : verdict ([(2, 0, 1), (1, 1, 3)], 10) [(2, 2, 0, 2), (11, 9, 2, 3)] = false := by decide

-- Starting the second task at time `1` overlaps the first.
example : verdict ([(2, 0, 1), (1, 1, 3)], 20) [(2, 2, 0, 2), (8, 6, 1, 2)] = false := by decide

-- Starting the second task at time `0` violates its release time `1` (and overlaps).
example : verdict ([(2, 0, 1), (1, 1, 3)], 20) [(2, 2, 0, 2), (5, 3, 0, 1)] = false := by decide

-- Two identical tasks cannot share a start time, although their running totals differ.
example : verdict ([(1, 0, 1), (1, 0, 1)], 3) [(1, 1, 0, 1), (2, 1, 0, 1)] = false := by decide
example : verdict ([(1, 0, 1), (1, 0, 1)], 3) [(1, 1, 0, 1), (3, 2, 1, 2)] = true := by decide

-- A running total that skips a cost is rejected.
example : verdict ([(1, 0, 1), (1, 0, 1)], 4) [(1, 1, 0, 1), (4, 2, 1, 2)] = false := by decide

-- Zero lengths and weights are malformed, and the bound must be positive.
example : verdict ([(0, 0, 1)], 5) [(0, 0, 0, 0)] = false := by decide
example : verdict ([(1, 0, 0)], 5) [(0, 0, 0, 1)] = false := by decide
example : verdict ([], 1) [] = true := by decide
example : verdict ([], 0) [] = false := by decide

end MetaMathlibExt.Complexity.NPComplete.WeightedCompletionTimeWithReleaseTimes
