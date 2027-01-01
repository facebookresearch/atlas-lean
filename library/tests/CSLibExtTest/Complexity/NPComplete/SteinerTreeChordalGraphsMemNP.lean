/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.SteinerTreeChordalGraphsMemNP

/-! # Tests for unit-weight Steiner tree on chordal graphs belonging to NP -/

namespace CSLibExtTest.Complexity.NPComplete.SteinerTreeChordalGraphsMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete
open SteinerTree (SteinerTreeInstance)
open ChordalEdgeDeletion (ChordalEdgeDeletionInstance)
open SteinerTreeChordalGraphs

-- A unit-weight instance with a vertex and a positive bound keeps its vertices and its edges,
-- without the weights, and gets the bound `0`.
example : toDeletion ((4, [(0, 1, 1), (1, 2, 1), (2, 3, 1)], [0, 3], 3) : SteinerTreeInstance) =
    (4, [(0, 1), (1, 2), (2, 3)], 0) := by decide

-- An edge of weight `2`, no vertex, or the bound `0` gives the instance with a loop.
example : toDeletion ((2, [(0, 1, 2)], [], 1) : SteinerTreeInstance) = (1, [(0, 0)], 0) := by
  decide

example : toDeletion ((0, [], [], 1) : SteinerTreeInstance) = (1, [(0, 0)], 0) := by decide

example : toDeletion ((2, [(0, 1, 1)], [0], 0) : SteinerTreeInstance) = (1, [(0, 0)], 0) := by
  decide

-- The instance with a loop is malformed.
example : ¬ ChordalEdgeDeletion.WellFormed (1, [(0, 0)], 0) := by
  simp [ChordalEdgeDeletion.WellFormed]

-- The map on bit strings reads the instance off its encoding.
example :
    toDeletionBits (bitEncode ((3, [(0, 1, 1), (1, 2, 1)], [0, 2], 2) : SteinerTreeInstance)) =
      bitEncode ((3, [(0, 1), (1, 2)], 0) : ChordalEdgeDeletionInstance) := by
  decide +kernel

-- A bit string that decodes to no instance is rejected.
example : steinerTreeChordalGraphsDec [true] = false := by
  have h : bitDecode (α := SteinerTreeInstance) [true] = none := rfl
  simp [steinerTreeChordalGraphsDec, h]

example : steinerTreeChordalGraphsDec ∈ Cslib.Complexity.NP := steinerTreeChordalGraphs_mem_NP

end CSLibExtTest.Complexity.NPComplete.SteinerTreeChordalGraphsMemNP
