/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.ShiftBriberyBordaMemNP

namespace MetaMathlibExt.Complexity.NPComplete.ShiftBriberyBorda

example : shiftBriberyBordaDec ∈ Cslib.Complexity.NP := shiftBriberyBorda_mem_NP

-- No candidate enumeration is needed for an empty electorate, even when m is large.
example : check (2 ^ 100, 7, [], 0) ([], [], [], [], []) := by
  exact ⟨by decide, Or.inl rfl⟩

-- Candidate 2 passes candidate 1 but not candidate 0.
example : pointsOK 4 2 [0, 1, 2, 3] ([0, 1, 2, 3], [1, 2]) 1 1 1 := by
  simp [pointsOK]

example : ¬ pointsOK 4 2 [0, 1, 2, 3] ([0, 1, 2, 3], [1, 2]) 1 1 2 := by
  simp [pointsOK]

-- Shifting both places gives the preferred candidate the maximum two points.
example : check (3, 2, [([0, 1, 2], [2, 5])], 5)
    ([0], [0, 1, 2], [2], [5], [[1], [0], [2]]) := by
  simp [check, covers, rowOK, pointsOK, price, List.getD]

end MetaMathlibExt.Complexity.NPComplete.ShiftBriberyBorda
