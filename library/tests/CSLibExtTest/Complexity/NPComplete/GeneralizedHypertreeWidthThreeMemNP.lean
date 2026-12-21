/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.GeneralizedHypertreeWidthThreeMemNP

/-! # Boundary cases for ranked bag certificates -/

namespace MetaMathlibExt.Complexity.NPComplete.GeneralizedHypertreeWidthThree

example : generalizedHypertreeWidthThreeDec ∈ Cslib.Complexity.NP :=
  generalizedHypertreeWidthThree_mem_NP

-- No edge is needed for an empty bag, even when there are no vertices.
example : Accept (0, []) [(0, [])] := by
  simp [Accept, WellFormed, Guarded, OrderedBags]

-- Gaps in the ranks and repeated vertices and edges are harmless.
example : Accept (8, [[7, 7], [7, 7]]) [(5, [7])] := by
  simp [Accept, WellFormed, Guarded, OrderedBags]

-- A single bag can use three different guards, but not four.
example : Guarded [[0], [1], [2]] [0, 1, 2] := by
  simp [Guarded]

example : ¬Guarded [[0], [1], [2], [3]] [0, 1, 2, 3] := by
  simp [Guarded]

-- Distinct bags cannot hide a failed running-intersection check by tying ranks.
example : ¬OrderedBags [(0, [0]), (0, [1])] := by
  simp [OrderedBags]

-- The last bag meets two earlier bags, neither of which contains both shared labels.
example : ¬OrderedBags [(0, [0]), (1, [1]), (2, [0, 1])] := by
  simp [OrderedBags]

-- One parent can support both branches.
example : OrderedBags [(0, [0, 1]), (1, [0]), (2, [1])] := by
  simp [OrderedBags]

end MetaMathlibExt.Complexity.NPComplete.GeneralizedHypertreeWidthThree
