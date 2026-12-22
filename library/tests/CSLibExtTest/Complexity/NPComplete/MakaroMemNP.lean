/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MakaroMemNP

/-! # A short witness for a singleton room and rejection of a truncated input -/

namespace CSLibExtTest.Complexity.NPComplete.MakaroMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.Makaro

private abbrev single : MakaroInstance := ([[1]], [[0]])

private theorem singleAccepted : makaroDec (bitEncode single) = true := by
  simp only [makaroDec, bitDecode_bitEncode, decide_eq_true_eq]
  let _ : Subsingleton (Cell single) := inferInstanceAs (Subsingleton (Fin 1 × Fin 1))
  have cell (p : Cell single) : p = (0, (0 : Fin 1)) := Subsingleton.elim _ _
  refine ⟨⟨⟨by decide, by decide, by decide, ?_⟩, by decide, by decide, by decide, ?_⟩,
    fun _ => 1, ?_, ?_, ?_, ?_⟩
  · intro p q _ _
    rw [cell p, cell q]
    exact .rfl
  · intro p _
    rw [cell p]
    rfl
  · intro p _
    rw [cell p]
    unfold roomSize
    decide
  · intro p q _ _ h
    exact (h (Subsingleton.elim _ _)).elim
  · intro p hp
    rw [cell p] at hp
    contradiction
  · intro p q ha
    exact (ha.ne (Subsingleton.elim _ _)).elim

example : ∃ (p : Polynomial ℕ) (v : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime v ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode single).length ∧
      v (bitEncode single, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval 1 → v ([true], w) ≠ true) := by
  obtain ⟨p, v, hv, h⟩ := makaro_mem_NP
  refine ⟨p, v, hv, (h _).mp singleAccepted, fun w hw he => ?_⟩
  have bad := (h [true]).mpr ⟨w, hw, he⟩
  exact Bool.noConfusion (show false = true from bad)

end CSLibExtTest.Complexity.NPComplete.MakaroMemNP
