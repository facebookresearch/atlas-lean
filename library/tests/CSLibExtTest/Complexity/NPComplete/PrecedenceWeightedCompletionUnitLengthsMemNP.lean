/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PrecedenceWeightedCompletionUnitLengthsMemNP

/-! # Boundary cases for the unit-time scheduling verifier -/

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.PrecedenceWeightedCompletion
open MetaMathlibExt.Complexity.NPComplete.PrecedenceWeightedCompletionUnitLengths

-- With no jobs the empty schedule works, but even one precedence pair is out of range.
example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime V ∧
    ∀ P : List (ℕ × ℕ),
      let x := bitEncode (([], P, 1) : PrecedenceWeightedCompletionInstance)
      P = [] ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧ V (x, w) = true := by
  obtain ⟨p, V, hV, h⟩ := precedenceWeightedCompletionUnitLengths_mem_NP
  refine ⟨p, V, hV, fun P => ?_⟩
  dsimp only
  rw [← h]
  simp only [precedenceWeightedCompletionUnitLengthsDec, bitDecode_bitEncode, decide_eq_true_eq]
  constructor
  · rintro rfl
    exact ⟨by simp [RestrictedWellFormed, WellFormed], [], by simp, by simp, by decide⟩
  · rintro ⟨⟨hw, -⟩, -⟩
    cases P with
    | nil => rfl
    | cons a P => exact False.elim (Nat.not_lt_zero _ (hw a List.mem_cons_self).1)
