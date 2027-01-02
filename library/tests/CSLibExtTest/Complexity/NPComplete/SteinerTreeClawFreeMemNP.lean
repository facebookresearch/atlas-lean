/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.SteinerTreeClawFreeMemNP

/-!
# Tests for the restrictions on unit-weight Steiner tree
-/

namespace CSLibExtTest.Complexity.NPComplete.SteinerTreeClawFreeMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete
open SteinerTree (SteinerTreeInstance)
open SteinerTreeClawFree

-- A claw with mixed edge orientations is forbidden even with no terminals. Adding one
-- edge between leaves destroys the induced claw. The other vertices are isolated.
private def spokes : List (ℕ × ℕ × ℕ) := [(1, 0, 1), (0, 2, 1), (3, 0, 1)]

example : sideCheck (bitEncode ((1000, spokes, [], 1) : SteinerTreeInstance)) = false := by
  decide +kernel

example : sideCheck (bitEncode ((1000, (2, 1, 1) :: spokes, [], 1) : SteinerTreeInstance)) =
    true := by decide +kernel

-- The centre `2` has two encodings. Compare decoded endpoints, not raw frames.
private def mixed : List Bool :=
  delimit (delimit [false] ++ bitEncode ((0, 1) : ℕ × ℕ)) ++
    bitEncode ([(1, 2, 1), (2, 3, 1)] : List (ℕ × ℕ × ℕ))

example : bitDecode mixed = some ([(2, 0, 1), (1, 2, 1), (2, 3, 1)] : List (ℕ × ℕ × ℕ)) := by
  decide +kernel

example : hasClaw mixed = true := by decide +kernel

example : sideCheck (bitEncode ((2, [(0, 1, 2)], [], 2) : SteinerTreeInstance)) = false := by
  decide +kernel

example : sideCheck (bitEncode ((1, [], [0], 0) : SteinerTreeInstance)) = false := by
  decide +kernel

example : steinerTreeClawFreeDec (bitEncode ((1, [], [0], 1) : SteinerTreeInstance)) = true := by
  rw [restrict_iff]
  constructor
  · classical
    simp [SteinerTree.steinerTreeDec, SteinerTree.WellFormed, SteinerTree.SteinerTreeFeasible]
    rintro _ rfl _ rfl
    exact .refl _
  · decide +kernel

example : steinerTreeClawFreeDec [true] = false := by
  have h : bitDecode (α := SteinerTreeInstance) [true] = none := rfl
  simp [steinerTreeClawFreeDec, h]

example : steinerTreeClawFreeDec (bitEncode ((2, [(0, 2, 1)], [], 1) : SteinerTreeInstance)) =
    false := by simp [steinerTreeClawFreeDec, WellFormed, SteinerTree.WellFormed]

end CSLibExtTest.Complexity.NPComplete.SteinerTreeClawFreeMemNP
