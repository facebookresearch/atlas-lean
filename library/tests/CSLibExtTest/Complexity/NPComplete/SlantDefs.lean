/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SlantDefs

/-!
# Tests for the definitions of SLANT

The shape of a board, its clues, the diagonals of a filling, and the bitstrings that are rejected
because they do not decode to a well-formed board.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Slant

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-! ### Boards -/

/-- A board with one row of two squares, numbered `2` at the vertex `(0, 1)`. -/
private def strip : SlantInstance :=
  [[(false, 0), (true, 2), (false, 0)], [(false, 0), (false, 0), (false, 0)]]

example : height strip = 1 := rfl

example : width strip = 2 := rfl

example : clue strip 0 1 = (true, 2) := rfl

/-- Outside the board there is no number. -/
example : clue strip 5 7 = (false, 0) := rfl

example : WellFormed strip := by simp [WellFormed, strip]

/-! ### The diagonals -/

/-- The two diagonals of a square join opposite corners. -/
example : (diagGraph 1 1 fun _ _ => true).Adj (0, 0) (1, 1) :=
  (SimpleGraph.fromRel_adj _ _ _).mpr ⟨by simp, Or.inl ⟨0, one_pos, 0, one_pos, by simp⟩⟩

example : (diagGraph 1 1 fun _ _ => false).Adj (0, 1) (1, 0) :=
  (SimpleGraph.fromRel_adj _ _ _).mpr ⟨by simp, Or.inl ⟨0, one_pos, 0, one_pos, by simp⟩⟩

/-- Squares outside the board have no diagonal. -/
example : ¬ (diagGraph 1 1 fun _ _ => true).Adj (1, 1) (2, 2) := by
  rw [diagGraph, SimpleGraph.fromRel_adj]
  rintro ⟨-, ⟨r, hr, c, hc, h⟩ | ⟨r, hr, c, hc, h⟩⟩ <;> simp at h <;> omega

/-! ### Rejected bitstrings -/

/-- A bitstring that does not decode is rejected. -/
example : slantDec [true] = false := by
  have h : bitDecode (α := SlantInstance) [true] = none := rfl
  simp [slantDec, h]

private theorem slantDec_of_not_wellFormed {i : SlantInstance} (h : ¬ WellFormed i) :
    slantDec (bitEncode i) = false := by
  simp [slantDec, bitDecode_bitEncode, h]

/-- The empty board, a single row of vertices and rows of different lengths are malformed. -/
example : slantDec (bitEncode ([] : SlantInstance)) = false :=
  slantDec_of_not_wellFormed (by simp [WellFormed])

example : slantDec (bitEncode ([[(false, 0), (false, 0)]] : SlantInstance)) = false :=
  slantDec_of_not_wellFormed (by simp [WellFormed])

example : slantDec (bitEncode ([[(false, 0), (false, 0)], [(false, 0)]] : SlantInstance)) =
    false :=
  slantDec_of_not_wellFormed (by simp [WellFormed])

/-- The number `5` and a number on an unnumbered vertex are malformed. -/
example : slantDec (bitEncode ([[(true, 5), (false, 0)], [(false, 0), (false, 0)]] :
    SlantInstance)) = false :=
  slantDec_of_not_wellFormed (by simp [WellFormed])

example : slantDec (bitEncode ([[(false, 1), (false, 0)], [(false, 0), (false, 0)]] :
    SlantInstance)) = false :=
  slantDec_of_not_wellFormed (by simp [WellFormed])

end MetaMathlibExt.Complexity.NPComplete.Slant
