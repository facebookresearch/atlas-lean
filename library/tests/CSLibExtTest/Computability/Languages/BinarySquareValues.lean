/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.BinarySquareValues
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith

open Language

-- At the same width, a positive square and its successor give opposite answers.
example (width r : ℕ) (hr : 0 < r) (fits : r ^ 2 + 1 < 2 ^ width) :
    Nat.toBitsBE width (r ^ 2) ∈ binarySquareValues ∧
      Nat.toBitsBE width (r ^ 2 + 1) ∉ binarySquareValues := by
  change IsSquare (Nat.ofBitsBE _) ∧ ¬ IsSquare (Nat.ofBitsBE _)
  rw [Nat.ofBitsBE_toBitsBE_of_lt (by omega : r ^ 2 < 2 ^ width), Nat.ofBitsBE_toBitsBE_of_lt fits]
  refine ⟨⟨r, pow_two r⟩, fun h ↦ ?_⟩
  obtain ⟨s, hs⟩ := h.exists_sq
  exact Nat.not_exists_sq' (m := r) (by omega) (by nlinarith) ⟨s, hs.symm⟩

-- A high zero preserves unrestricted membership but makes every nonempty word noncanonical.
example (w : List Bool) : false :: w ∈ binarySquareValues ↔ w ∈ binarySquareValues := by
  change IsSquare (Nat.ofBitsBE (false :: w)) ↔ IsSquare (Nat.ofBitsBE w)
  simp [Nat.ofBitsBE_cons]

example (b : Bool) (w : List Bool) : false :: b :: w ∉ canonicalBinarySquareValues := by
  rintro ⟨_, heq | heq⟩ <;> cases heq

example : [] ∈ binarySquareValues ∧ [] ∉ canonicalBinarySquareValues ∧
    [false] ∈ canonicalBinarySquareValues := by
  have hz : IsSquare (0 : ℕ) := ⟨0, rfl⟩
  refine ⟨hz, ?_, hz, Or.inl rfl⟩
  rintro ⟨_, heq | heq⟩ <;> cases heq

-- Instantiate the canonical result for an arbitrary finite transition table.
example (n : ℕ) (M : DFA Bool (Fin n)) : M.accepts ≠ canonicalBinarySquareValues := by
  intro h
  exact not_isRegular_canonicalBinarySquareValues ⟨Fin n, inferInstance, M, h⟩
