/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.BinaryInteriorSquare

/-! # Tests for the strict interior square language -/

open Cslib.Language MetaMathlibExt

-- Unfold the language back to three nonempty witnesses; neither margin can be omitted.
example (z : List Bool) : z ∈ binaryInteriorSquare ↔
    ∃ x w y : List Bool, x ≠ [] ∧ w ≠ [] ∧ y ≠ [] ∧ z = x ++ w ++ w ++ y := by
  constructor
  · rintro ⟨x, _, y, hx, ⟨w, hw, rfl⟩, hy, rfl⟩
    exact ⟨x, w, y, hx, hw, hy, by simp [List.append_assoc]⟩
  · rintro ⟨x, w, y, hx, hw, hy, rfl⟩
    exact ⟨x, w ++ w, y, hx, ⟨w, hw, rfl⟩, hy, by simp [List.append_assoc]⟩

-- These two length-four words have a doubled letter at only one end.
example : [false, false, true, false] ∉ binaryInteriorSquare := by
  rw [mem_binaryInteriorSquare_iff]; decide

example : [false, true, false, false] ∉ binaryInteriorSquare := by
  rw [mem_binaryInteriorSquare_iff]; decide

-- Moving the pair inside is enough, even at length four.
example : [true, false, false, true] ∈ binaryInteriorSquare := by
  rw [mem_binaryInteriorSquare_iff]; decide

-- Sharpness at five, even with repetitions at both ends.
example : [false, false, true, false, false] ∉ binaryInteriorSquare := by
  rw [mem_binaryInteriorSquare_iff]; decide

-- Four alternating interior letters have no constant pair but still suffice.
example : [true, false, true, false, true, false] ∈ binaryInteriorSquare := by
  rw [mem_binaryInteriorSquare_iff]; decide

example : ([] : List Bool) ∉ binaryInteriorSquare := by rw [mem_binaryInteriorSquare_iff]; decide

example : IsSquareFreeWord [true, false, true] := by rw [isSquareFreeWord_bool_iff]; decide

-- The four-letter obstruction is binary: three symbols allow a square-free word of length four.
example : IsSquareFreeWord ([0, 2, 1, 0] : List (Fin 3)) := by
  rw [isSquareFreeWord_iff_inits_tails]; decide

#print axioms MetaMathlibExt.exists_short_square_infix_bool
#print axioms MetaMathlibExt.isSquareFreeWord_bool_iff
#print axioms Cslib.Language.mem_binaryInteriorSquare_iff
#print axioms Cslib.Language.binaryInteriorSquare_sharp_threshold
#print axioms Cslib.Language.isRegular_binaryInteriorSquare
