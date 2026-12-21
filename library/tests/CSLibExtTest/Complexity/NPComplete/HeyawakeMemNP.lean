/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.HeyawakeMemNP

/-!
# HEYAWAKE verifier tests

A single white cell is connected, but an empty white region is not. Test the verifier
on both sides of that boundary, and check that the language rejects a ragged board.
-/

namespace CSLibExtTest.Complexity.NPComplete.HeyawakeMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.Heyawake

private abbrev single (n : ℕ) : HeyawakeInstance := ([[0]], [(true, n)])

private theorem white : heyawakeDec (bitEncode (single 0)) = true := by
  simp only [heyawakeDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨?_, fun _ _ => false, ?_, ?_, ?_, ?_, ?_⟩
  · simp [WellFormed, rows, cols, roomOf]
  · simp
  · rw [SimpleGraph.connected_iff]
    refine ⟨fun x y => ?_, ⟨⟨(⟨0, by decide⟩, ⟨0, by decide⟩), rfl⟩⟩⟩
    have e : x = y := Subtype.ext (Subsingleton.elim (α := Fin 1 × Fin 1) _ _)
    subst y
    exact .refl _
  · simp [single]
  · intro _ _ _ _ c _ h hc
    have : c < 1 := hc
    omega
  · intro _ _ _ _ r _ h hr
    have : r < 1 := hr
    omega

private theorem painted : heyawakeDec (bitEncode (single 1)) = false := by
  simp only [heyawakeDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, p, -, conn, count, -⟩
  obtain ⟨⟨⟨r, c⟩, h⟩⟩ := conn.nonempty
  have hr : r.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (show r.val < 1 from r.isLt))
  have hc : c.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (show c.val < 1 from c.isLt))
  change p r.val c.val = false at h
  rw [hr, hc] at h
  have e := count 0 (by decide) (by decide)
  simp [single, rows, cols, Finset.filter_singleton, h] at e

example : ∃ (b : Polynomial ℕ) (f : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    (∃ w : List Bool, w.length ≤ b.eval (bitEncode (single 0)).length ∧
      f (bitEncode (single 0), w) = true) ∧
    (∀ w : List Bool, w.length ≤ b.eval (bitEncode (single 1)).length →
      f (bitEncode (single 1), w) = false) := by
  obtain ⟨b, f, hf, e⟩ := heyawake_mem_NP
  refine ⟨b, f, hf, (e _).mp white, fun w hw => Bool.eq_false_iff.mpr fun h => ?_⟩
  exact Bool.false_ne_true (painted.symm.trans ((e _).mpr ⟨w, hw, h⟩))

example : heyawakeDec (bitEncode (([[0], []], [(false, 7)]) : HeyawakeInstance)) = false := by
  simp [heyawakeDec, WellFormed, cols]

end CSLibExtTest.Complexity.NPComplete.HeyawakeMemNP
