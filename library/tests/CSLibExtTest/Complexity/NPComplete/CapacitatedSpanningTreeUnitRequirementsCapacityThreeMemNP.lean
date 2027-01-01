/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.CapacitatedSpanningTreeUnitRequirementsCapacityThreeMemNP

/-! # Tests of the capacity-three certificate -/

namespace MetaMathlibExt.Complexity.NPComplete.CapacitatedSpanningTreeUnitRequirementsCapacityThree

open MetaMathlibExt.BitstringEncoding (bitEncode)

example : capacitatedSpanningTreeUnitRequirementsCapacityThreeDec ∈ Cslib.Complexity.NP :=
  capacitatedSpanningTreeUnitRequirementsCapacityThree_mem_NP

-- The root's requirement is arbitrary. The sole branch saturates capacity, and two edges
-- are written in the opposite direction from the parent pointers.
private abbrev chain (bound : ℕ) : Inst :=
  (4, [(3, 2, 3, 15), (1, 2, 3, 1), (1, 0, 3, 0)], 3, [1, 1, 1, 77], bound)

example : check (chain 16) [1, 2, 3, 3] = true := by decide

example : capacitatedSpanningTreeUnitRequirementsCapacityThreeDec (bitEncode (chain 16)) = true := by
  simp only [capacitatedSpanningTreeUnitRequirementsCapacityThreeDec,
    BitstringEncoding.bitDecode_bitEncode, decide_eq_true_eq]
  exact check_sound _ [1, 2, 3, 3] (by decide)

-- A missing edge, a cycle, a root with another parent, a parent out of range and an undersized
-- budget all fail.
example : check (chain 16) [2, 2, 3, 3] = false := by decide

example : check (chain 16) [1, 0, 3, 3] = false := by decide

example : check (chain 16) [1, 2, 3, 2] = false := by decide

example : check (chain 16) [1, 2, 4, 3] = false := by decide

example : check (chain 15) [1, 2, 3, 3] = false := by decide

-- Four vertices below one edge are too many, as a path and as a star.
example : check (5, [(0, 1, 3, 0), (1, 2, 3, 0), (2, 3, 3, 0), (3, 4, 3, 0)], 4,
    [1, 1, 1, 1, 1], 0) [1, 2, 3, 4, 4] = false := by decide

example : check (5, [(0, 3, 3, 0), (1, 3, 3, 0), (2, 3, 3, 0), (3, 4, 3, 0)], 4,
    [1, 1, 1, 1, 1], 0) [3, 3, 3, 4, 4] = false := by decide

-- A capacity other than 3 and a requirement other than 1 outside the root fail.
example : check (2, [(0, 1, 4, 0)], 1, [1, 1], 0) [1, 1] = false := by decide

example : check (2, [(0, 1, 3, 0)], 1, [2, 1], 0) [1, 1] = false := by decide

-- The one-vertex case has no edges.
example : check (1, [], 0, [5], 0) [0] = true := by decide

-- An incomplete instance frame is a no-instance.
example : capacitatedSpanningTreeUnitRequirementsCapacityThreeDec [true] = false := rfl

end MetaMathlibExt.Complexity.NPComplete.CapacitatedSpanningTreeUnitRequirementsCapacityThree
