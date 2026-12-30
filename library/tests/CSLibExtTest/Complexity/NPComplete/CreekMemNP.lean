/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CreekMemNP

/-!
# Testing CREEK membership on one square

The tests cover a one-square board with a clue of zero, one or any larger natural number
at the lower right.
-/

namespace CSLibExtTest.Complexity.NPComplete.CreekMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.Creek

private abbrev single (k : ℕ) : CreekInstance := [[0, 0], [0, k + 1]]

private theorem single_iff (k : ℕ) : creekDec (bitEncode (single k)) = true ↔ k = 0 := by
  simp only [creekDec, bitDecode_bitEncode, decide_eq_true_eq]
  constructor
  · rintro ⟨-, B, hc, hg⟩
    obtain ⟨⟨x, hx⟩⟩ := hg.nonempty
    have hB : B = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro y hy
      have he : y = x := Subsingleton.elim (α := Fin 1 × Fin 1) _ _
      exact hx (he ▸ hy)
    have h := hc 1 (by simp [single]) 1 (by simp [single]) (Nat.succ_ne_zero k)
    rw [hB, Finset.filter_empty, Finset.card_empty] at h
    exact h.symm
  · rintro rfl
    refine ⟨by unfold WellFormed; decide, ∅, by decide, ?_⟩
    rw [SimpleGraph.connected_iff]
    refine ⟨fun u v => ?_, ⟨⟨((0, 0) : Fin 1 × Fin 1), Finset.notMem_empty _⟩⟩⟩
    have he : u = v := Subtype.ext (Subsingleton.elim (α := Fin 1 × Fin 1) _ _)
    rw [he]

-- The same verifier and polynomial must work for every clue, including malformed ones.
example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime V ∧ ∀ k : ℕ,
      (k = 0 ↔ ∃ w : List Bool, w.length ≤ p.eval (bitEncode (single k)).length ∧
        V (bitEncode (single k), w) = true) := by
  obtain ⟨p, V, hV, h⟩ := creek_mem_NP
  exact ⟨p, V, hV, fun k => (single_iff k).symm.trans (h _)⟩

end CSLibExtTest.Complexity.NPComplete.CreekMemNP
