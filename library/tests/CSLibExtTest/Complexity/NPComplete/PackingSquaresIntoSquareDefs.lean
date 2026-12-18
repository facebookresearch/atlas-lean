/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PackingSquaresIntoSquareDefs

namespace MetaMathlibExt.Complexity.NPComplete.PackingSquaresIntoSquare

open StripPacking (StripPackingFeasible)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : PackingSquaresIntoSquareInstance) :
    packingSquaresIntoSquareDec (bitEncode i) = true ↔
      WellFormed i ∧ PackingSquaresIntoSquareFeasible i := by
  simp [packingSquaresIntoSquareDec, bitDecode_bitEncode]

/-- Two unit squares fit side by side in a `2 × 2` square. -/
private theorem ones_feasible : PackingSquaresIntoSquareFeasible ([1, 1], 2) :=
  ⟨[(0, 0), (1, 0)], rfl, by unfold toStripPacking; decide, by unfold toStripPacking; decide⟩

/-- Two `2 × 2` squares in a `3 × 3` square both start at coordinates at most `1`, so no
vertical or horizontal line separates them. -/
private theorem twos_infeasible : ¬ PackingSquaresIntoSquareFeasible ([2, 2], 3) := by
  rintro ⟨pl, -, hb, hs⟩
  have b0 := hb 0 (by decide)
  have b1 := hb 1 (by decide)
  have s := hs 0 (by decide) 1 (by decide) (by decide)
  simp [toStripPacking] at b0 b1 s
  omega

/-- The decision problem accepts the encoding of `([1, 1], 2)`. -/
example : packingSquaresIntoSquareDec
    (bitEncode (([1, 1], 2) : PackingSquaresIntoSquareInstance)) = true := by
  have hw : WellFormed (([1, 1], 2) : PackingSquaresIntoSquareInstance) := by
    unfold WellFormed; decide
  simp [packingSquaresIntoSquareDec, bitDecode_bitEncode, hw, ones_feasible]

/-- It rejects the encoding of the well-formed instance `([2, 2], 3)`. -/
example : WellFormed (([2, 2], 3) : PackingSquaresIntoSquareInstance) ∧
    packingSquaresIntoSquareDec (bitEncode (([2, 2], 3) : PackingSquaresIntoSquareInstance)) =
      false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [packingSquaresIntoSquareDec, bitDecode_bitEncode, twos_infeasible]

/-- The STRIP PACKING instance of the squares. -/
example : toStripPacking ([1, 2], 3) = ([(1, 1), (2, 2)], 3, 3) := rfl

/-- Malformed: a square of side `0`. The feasibility predicate alone accepts it. -/
example : PackingSquaresIntoSquareFeasible ([0], 1) ∧
    ¬ WellFormed (([0], 1) : PackingSquaresIntoSquareInstance) ∧
    packingSquaresIntoSquareDec (bitEncode (([0], 1) : PackingSquaresIntoSquareInstance)) =
      false := by
  have hw : ¬ WellFormed (([0], 1) : PackingSquaresIntoSquareInstance) := by
    unfold WellFormed; decide
  exact ⟨⟨[(0, 0)], rfl, by unfold toStripPacking; decide, by unfold toStripPacking; decide⟩,
    hw, by simp [packingSquaresIntoSquareDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: the container side `0`. -/
example : ¬ WellFormed (([], 0) : PackingSquaresIntoSquareInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : packingSquaresIntoSquareDec [true] = false := by
  have h : bitDecode (α := PackingSquaresIntoSquareInstance) [true] = none := rfl
  simp [packingSquaresIntoSquareDec, h]

end MetaMathlibExt.Complexity.NPComplete.PackingSquaresIntoSquare
