/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.LongChoice

/-!
# Tests for LONG CHOICE in TFNP

In dimension `1` there are no circuits, and any two distinct bit strings of length `1` form a
solution, while a repeated bit string does not. The instance of dimension `0` is not valid, and
its only answer is the empty bit string.
-/

namespace CSLibExtTest.Computability.Complexity.LongChoice

open MetaMathlibExt.BitstringEncoding Cslib.LongChoiceWanted Cslib.SearchProblemsWanted

example (p : Polynomial ℕ) : longChoice p ∈ TFNP := long_choice_tfnp_wanted p

-- In dimension `1`, the two bit strings of length `1` form a solution.
example (p : Polynomial ℕ) :
    longChoice p (bitEncode (([false], []) : LongChoiceInstance))
      (bitEncode ([[false], [true]] : List (List Bool))) = true := by
  have hv : ValidInstance p (([false], []) : LongChoiceInstance) := by
    simp [ValidInstance]
  simp only [longChoice, bitDecode_bitEncode, hv, ↓reduceIte, decide_eq_true_eq]
  refine ⟨trivial, rfl, by simp, by simp, fun i hi => ?_⟩
  simp at hi

-- A repeated bit string is not a solution.
example (p : Polynomial ℕ) :
    longChoice p (bitEncode (([false], []) : LongChoiceInstance))
      (bitEncode ([[false], [false]] : List (List Bool))) = false := by
  have hv : ValidInstance p (([false], []) : LongChoiceInstance) := by
    simp [ValidInstance]
  simp [longChoice, bitDecode_bitEncode, hv, IsSolution]

-- The instance of dimension `0` is not valid: the empty bit string is an answer, and nothing else.
example (p : Polynomial ℕ) :
    longChoice p (bitEncode (([], []) : LongChoiceInstance)) [] = true ∧
      longChoice p (bitEncode (([], []) : LongChoiceInstance))
        (bitEncode ([[]] : List (List Bool))) = false := by
  have hv : ¬ ValidInstance p (([], []) : LongChoiceInstance) := by
    simp [ValidInstance]
  have hne : bitEncode ([[]] : List (List Bool)) ≠ [] := by decide
  simp [longChoice, bitDecode_bitEncode, hv, hne]

end CSLibExtTest.Computability.Complexity.LongChoice
