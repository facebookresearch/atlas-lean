/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MultipurposeOpenShopTwoMachinesReleaseMakespanMemNP

/-! # Tests of the multipurpose open-shop certificate -/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopTwoMachinesReleaseMakespan

example : multipurposeOpenShopTwoMachinesReleaseMakespanDec ∈ Cslib.Complexity.NP :=
  multipurposeOpenShopTwoMachinesReleaseMakespan_mem_NP

-- A missing intermediate index cannot hide a conflict.
example : ¬ Covers [0, 2, 3] 3 := by simp [Covers]

-- Two lists differing only in order and multiplicity do not give distinct stages.
example : ¬ Environment ((2, [[0, 1], [1, 0, 1]], [], 0), []) [0, 1, 2] := by
  simp [Environment, Every, List.getD]

-- Start exactly at release, finish exactly at the deadline, on the second machine.
example : Legal ((2, [[1]], [[4]], 7), [3]) 0 0 (1, 3, 7) := by unfold Legal; decide

example : ¬ Legal ((2, [[1]], [[4]], 7), [3]) 0 0 (1, 2, 6) := by unfold Legal; decide

example : ¬ Legal ((2, [[1]], [[4]], 7), [3]) 0 0 (1, 3, 6) := by unfold Legal; decide

example : ¬ Legal ((2, [[1]], [[4]], 7), [3]) 0 0 (0, 3, 7) := by unfold Legal; decide

-- A zero-time operation can fall inside another interval. Positive-time overlaps conflict
-- when either the machine or the job is shared, but not otherwise.
example : Compatible 0 0 0 1 (0, 0, 5) (0, 2, 2) := by unfold Compatible; decide
example : ¬ Compatible 0 0 0 1 (0, 0, 5) (1, 2, 3) := by unfold Compatible; decide
example : ¬ Compatible 0 0 1 0 (0, 0, 5) (0, 2, 3) := by unfold Compatible; decide
example : Compatible 0 0 1 0 (0, 0, 5) (1, 2, 3) := by unfold Compatible; decide
example : Compatible 0 0 1 0 (0, 0, 5) (0, 5, 6) := by unfold Compatible; decide

end MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopTwoMachinesReleaseMakespan
