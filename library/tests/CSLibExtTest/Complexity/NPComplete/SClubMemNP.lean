/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.SClubMemNP

/-!
# Tests for s-CLUB membership in NP

An isolated vertex suffices at threshold one even when the binary vertex count is large.
The same verifier must reject threshold zero and inputs that do not decode.
-/

namespace CSLibExtTest.Complexity.NPComplete.SClubMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.SClub

private def sparse (k : ℕ) : List Bool := bitEncode ((2 ^ 40, [], k) : SClubInstance)

example (s : ℕ) (hs : 2 ≤ s) :
    ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
      MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
      (∃ w, w.length ≤ p.eval (sparse 1).length ∧ R (sparse 1, w) = true) ∧
      (∀ x ∈ [sparse 0, [true]], ∀ w : List Bool, w.length ≤ p.eval x.length →
        R (x, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := sClub_mem_NP s hs
  refine ⟨p, R, hR, (h _).mp ?_, ?_⟩
  · simp only [sparse, sClubDec, bitDecode_bitEncode, decide_eq_true_eq]
    refine ⟨by simp [WellFormed], {(0 : Fin (2 ^ 40))}, by simp, ?_⟩
    rw [Finset.coe_singleton, SimpleGraph.ediam_eq_zero_of_subsingleton]
    exact bot_le
  · intro x hx w hw
    have hn : sClubDec s x = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · simp [sparse, sClubDec, WellFormed]
      · have hd : bitDecode (α := SClubInstance) [true] = none := rfl
        simp [sClubDec, hd]
    exact Bool.eq_false_iff.mpr fun hr => Bool.false_ne_true (hn.symm.trans
      ((h x).mpr ⟨w, hw, hr⟩))

end CSLibExtTest.Complexity.NPComplete.SClubMemNP
