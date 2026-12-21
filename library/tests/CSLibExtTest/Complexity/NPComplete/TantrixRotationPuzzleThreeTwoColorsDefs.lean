/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TantrixRotationPuzzleThreeTwoColorsDefs
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.TantrixRotationPuzzleThreeTwoColors

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.TantrixRotationPuzzle

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : TantrixRotationPuzzleInstance) :
    threeColorDec (bitEncode i) = true ↔ WellFormedThree i ∧ TantrixRotationPuzzleFeasible i := by
  simp [threeColorDec, bitDecode_bitEncode]

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : TantrixRotationPuzzleInstance) :
    twoColorDec (bitEncode i) = true ↔ WellFormedTwo i ∧ TantrixRotationPuzzleFeasible i := by
  simp [twoColorDec, bitDecode_bitEncode]

/-- Only the rotation modulo `6` matters. -/
private theorem colorAt_mod (s : List ℕ) (r e : ℕ) : colorAt s r e = colorAt s (r % 6) e := by
  unfold colorAt
  rw [Nat.add_mod e r, Nat.add_mod e (r % 6), Nat.mod_mod]

/-- A lone tile in red, yellow and blue is accepted by 3-TRP. -/
example : threeColorDec (bitEncode [((0, 0), [0, 0, 1, 1, 2, 2])]) = true := by
  have hw : WellFormedThree [((0, 0), [0, 0, 1, 1, 2, 2])] := by
    unfold WellFormedThree WellFormed IsTantrixTile; decide
  have hf : TantrixRotationPuzzleFeasible [((0, 0), [0, 0, 1, 1, 2, 2])] := ⟨fun _ => 0, by decide⟩
  simp [threeColorDec, bitDecode_bitEncode, hw, hf]

/-- Four tiles in red, yellow and blue around `(1, 1)`. -/
private abbrev quad : TantrixRotationPuzzleInstance :=
  [((1, 1), [0, 0, 1, 1, 2, 2]), ((2, 2), [0, 0, 1, 2, 2, 1]),
    ((2, 1), [0, 0, 2, 1, 1, 2]), ((1, 0), [0, 1, 1, 0, 2, 2])]

/-- No rotations of the four tiles match all five shared edges. -/
private theorem quad_not_feasible : ¬ TantrixRotationPuzzleFeasible quad := by
  rintro ⟨rot, h⟩
  have c0 := h 0 (by decide) 1 (by decide) 0 (by decide) (by decide) (by decide)
  rw [colorAt_mod _ (rot 0), colorAt_mod _ (rot 1)] at c0
  have c1 := h 0 (by decide) 2 (by decide) 1 (by decide) (by decide) (by decide)
  rw [colorAt_mod _ (rot 0), colorAt_mod _ (rot 2)] at c1
  have c2 := h 0 (by decide) 3 (by decide) 2 (by decide) (by decide) (by decide)
  rw [colorAt_mod _ (rot 0), colorAt_mod _ (rot 3)] at c2
  have c3 := h 1 (by decide) 2 (by decide) 2 (by decide) (by decide) (by decide)
  rw [colorAt_mod _ (rot 1), colorAt_mod _ (rot 2)] at c3
  have c4 := h 2 (by decide) 3 (by decide) 3 (by decide) (by decide) (by decide)
  rw [colorAt_mod _ (rot 2), colorAt_mod _ (rot 3)] at c4
  have key : ∀ a b c d : Fin 6, ¬ (colorAt [0, 0, 1, 1, 2, 2] a 0 = colorAt [0, 0, 1, 2, 2, 1] b 3 ∧
        colorAt [0, 0, 1, 1, 2, 2] a 1 = colorAt [0, 0, 2, 1, 1, 2] c 4 ∧
        colorAt [0, 0, 1, 1, 2, 2] a 2 = colorAt [0, 1, 1, 0, 2, 2] d 5 ∧
        colorAt [0, 0, 1, 2, 2, 1] b 2 = colorAt [0, 0, 2, 1, 1, 2] c 5 ∧
        colorAt [0, 0, 2, 1, 1, 2] c 3 = colorAt [0, 1, 1, 0, 2, 2] d 0) := by decide
  exact key ⟨rot 0 % 6, Nat.mod_lt _ (by decide)⟩ ⟨rot 1 % 6,
      Nat.mod_lt _ (by decide)⟩ ⟨rot 2 % 6, Nat.mod_lt _ (by decide)⟩ ⟨rot 3 % 6,
          Nat.mod_lt _ (by decide)⟩ ⟨c0, c1, c2, c3, c4⟩

/-- The four tiles use only three colors, but no rotation matches: 3-TRP rejects them. -/
example : WellFormedThree quad ∧ threeColorDec (bitEncode quad) = false :=
  ⟨by unfold WellFormedThree WellFormed IsTantrixTile; decide,
    by simp [threeColorDec, bitDecode_bitEncode, quad_not_feasible]⟩

/-- A Tantrix tile using the fourth color `3` is well formed for the base puzzle, but not for
3-TRP. -/
example : WellFormed [((0, 0), [0, 0, 1, 1, 3, 3])] ∧
    TantrixRotationPuzzleFeasible [((0, 0), [0, 0, 1, 1, 3, 3])] ∧
    threeColorDec (bitEncode [((0, 0), [0, 0, 1, 1, 3, 3])]) = false := by
  have hw : ¬ WellFormedThree [((0, 0), [0, 0, 1, 1, 3, 3])] := by
    unfold WellFormedThree WellFormed IsTantrixTile; decide
  exact ⟨by unfold WellFormed IsTantrixTile; decide, ⟨fun _ => 0, by decide⟩,
    by simp [threeColorDec, bitDecode_bitEncode, hw]⟩

/-- The all-blue tile is a tile of `T₂` (though not a Tantrix tile): 2-TRP accepts it alone. -/
example : ¬ IsTantrixTile [2, 2, 2, 2, 2, 2] ∧ twoColorDec (bitEncode [((0, 0), [2, 2, 2, 2, 2,
    2])]) = true := by
  have hw : WellFormedTwo [((0, 0), [2, 2, 2, 2, 2, 2])] :=
      by unfold WellFormedTwo tileSetTwo; decide
  have hf : TantrixRotationPuzzleFeasible [((0, 0), [2, 2, 2, 2, 2, 2])] := ⟨fun _ => 0, by decide⟩
  exact ⟨by unfold IsTantrixTile; decide, by simp [twoColorDec, bitDecode_bitEncode, hw, hf]⟩

/-- A rotated color sequence of a `T₂` tile is accepted as that tile. -/
example : WellFormedTwo [((0, 0), [2, 0, 0, 0, 0, 2])] := by unfold WellFormedTwo tileSetTwo; decide

/-- The all-blue and all-red tiles facing each other never match: 2-TRP rejects them. -/
example : WellFormedTwo [((0, 0), [2, 2, 2, 2, 2, 2]), ((1, 1), [0, 0, 0, 0, 0, 0])] ∧
    twoColorDec (bitEncode [((0, 0), [2, 2, 2, 2, 2, 2]), ((1, 1), [0, 0, 0, 0, 0,
        0])]) = false := by
  have hf : ¬ TantrixRotationPuzzleFeasible [((0, 0), [2, 2, 2, 2, 2, 2]), ((1, 1), [0, 0, 0, 0,
      0, 0])] := by
    rintro ⟨rot, h⟩
    have c := h 0 (by decide) 1 (by decide) 0 (by decide) (by decide) (by decide)
    rw [colorAt_mod _ (rot 0), colorAt_mod _ (rot 1)] at c
    have key : ∀ a b : Fin 6, colorAt [2, 2, 2, 2, 2, 2] a 0 ≠ colorAt [0, 0, 0, 0, 0, 0] b 3 :=
        by decide
    exact key ⟨rot 0 % 6, Nat.mod_lt _ (by decide)⟩ ⟨rot 1 % 6, Nat.mod_lt _ (by decide)⟩ c
  exact ⟨by unfold WellFormedTwo tileSetTwo; decide, by simp [twoColorDec, bitDecode_bitEncode, hf]⟩

/-- A Tantrix tile outside `T₂` is malformed for 2-TRP, though alone it has nothing to match. -/
example : TantrixRotationPuzzleFeasible [((0, 0), [0, 0, 1, 1, 2, 2])] ∧
    twoColorDec (bitEncode [((0, 0), [0, 0, 1, 1, 2, 2])]) = false := by
  have hw : ¬ WellFormedTwo [((0, 0), [0, 0, 1, 1, 2, 2])] :=
      by unfold WellFormedTwo tileSetTwo; decide
  exact ⟨⟨fun _ => 0, by decide⟩, by simp [twoColorDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : threeColorDec [true] = false := by
  have h : bitDecode (α := TantrixRotationPuzzleInstance) [true] = none := rfl
  simp [threeColorDec, h]

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : twoColorDec [true] = false := by
  have h : bitDecode (α := TantrixRotationPuzzleInstance) [true] = none := rfl
  simp [twoColorDec, h]

end MetaMathlibExt.Complexity.NPComplete.TantrixRotationPuzzleThreeTwoColors
