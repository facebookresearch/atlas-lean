/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.EdgeMatchingPuzzleDefs

namespace MetaMathlibExt.Complexity.NPComplete.EdgeMatchingPuzzle

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : EdgeMatchingPuzzleInstance) :
    edgeMatchingPuzzleDec (bitEncode i) = true ↔ WellFormed i ∧ EdgeMatchingPuzzleFeasible i := by
  simp [edgeMatchingPuzzleDec, bitDecode_bitEncode]

/-- A quarter turn moves the left color to the top. -/
example : rotate (1, 2, 3, 4) = (4, 1, 2, 3) := rfl

/-- Four quarter turns are the identity. -/
example : rotate^[4] (1, 2, 3, 4) = (1, 2, 3, 4) := rfl

/-- Two tiles for a `1 × 2` rectangle: the first shows `1` on its top, the second on its left. -/
private abbrev turned : EdgeMatchingPuzzleInstance := ([(1, 0, 0, 0), (0, 0, 0, 1)], 1, 2)

/-- One quarter turn of the first tile puts its `1` on the right, next to the second tile's left
`1`. -/
private theorem turned_feasible : EdgeMatchingPuzzleFeasible turned :=
  ⟨fun p => Fin.cast rfl p.2, by decide, fun p => if (p.2 : ℕ) = 0 then 1 else 0,
    by unfold placed rotate; decide, by decide⟩

/-- Without the turn the colors do not match: the first tile's right color is `0`. -/
example : (placed turned (fun p => Fin.cast rfl p.2) (fun _ => 0) (0, 0)).2.1 ≠
    (placed turned (fun p => Fin.cast rfl p.2) (fun _ => 0) (0, 1)).2.2.2 := by
  decide

/-- An all-`0` tile and an all-`1` tile: whatever the placement and the turns, the shared edge
has the colors `0` and `1`. -/
private abbrev clash : EdgeMatchingPuzzleInstance := ([(0, 0, 0, 0), (1, 1, 1, 1)], 1, 2)

/-- No placement of `clash` matches. -/
private theorem clash_infeasible : ¬ EdgeMatchingPuzzleFeasible clash := by
  unfold EdgeMatchingPuzzleFeasible placed rotate
  decide

/-- The decision problem accepts the encoding of `turned`. -/
example : edgeMatchingPuzzleDec (bitEncode turned) = true := by
  have hw : WellFormed turned := by unfold WellFormed; decide
  simp [edgeMatchingPuzzleDec, bitDecode_bitEncode, hw, turned_feasible]

/-- It rejects the encoding of the well-formed instance `clash`. -/
example : WellFormed clash ∧ edgeMatchingPuzzleDec (bitEncode clash) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [edgeMatchingPuzzleDec, bitDecode_bitEncode, clash_infeasible]

/-- Every tile is used exactly once: one tile does not fill a `1 × 2` rectangle. -/
example : ¬ EdgeMatchingPuzzleFeasible (([(0, 0, 0, 0)], 1, 2) : EdgeMatchingPuzzleInstance) := by
  rintro ⟨place, hb, -⟩
  have := Fintype.card_le_of_injective place hb.1
  simp at this

/-- Malformed: an empty rectangle with no tiles. The empty placement is a bijection, so the
feasibility predicate alone accepts the instance. -/
example : EdgeMatchingPuzzleFeasible (([], 0, 1) : EdgeMatchingPuzzleInstance) ∧
    ¬ WellFormed (([], 0, 1) : EdgeMatchingPuzzleInstance) :=
  ⟨⟨fun p => p.1.elim0, ⟨fun p => p.1.elim0, fun t => t.elim0⟩, fun p => p.1.elim0,
    fun y => y.elim0, fun y => y.elim0⟩, by unfold WellFormed; decide⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : edgeMatchingPuzzleDec [true] = false := by
  have h : bitDecode (α := EdgeMatchingPuzzleInstance) [true] = none := rfl
  simp [edgeMatchingPuzzleDec, h]

end MetaMathlibExt.Complexity.NPComplete.EdgeMatchingPuzzle
