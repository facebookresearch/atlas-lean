/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MinimumBroadcastTimeSingleOriginatorMemNP

/-! # Boundary tests for single-originator broadcast certificates -/

namespace CSLibExtTest.MinimumBroadcastTimeSingleOriginator

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MinimumBroadcastTimeSingleOriginator
open MetaMathlibExt.Complexity.NPComplete.MinimumBroadcastTime (MinimumBroadcastTimeInstance baseSet)

-- The only vertex is informed throughout, even for a large binary deadline.
private abbrev idle : MinimumBroadcastTimeInstance := (1, [], [0], 2 ^ 100)

private theorem idle_yes : minimumBroadcastTimeSingleOriginatorDec (bitEncode idle) = true := by
  simp only [minimumBroadcastTimeSingleOriginatorDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed MetaMathlibExt.Complexity.NPComplete.MinimumBroadcastTime.WellFormed
             decide, fun _ => Set.univ, fun _ => ∅, ?_, rfl, ?_⟩
  · ext v
    have : v = (0 : Fin 1) := Subsingleton.elim _ _
    simp [this, baseSet, idle]
  · intro j _ _
    simp [MetaMathlibExt.Complexity.NPComplete.MinimumBroadcastTime.BroadcastStep]

-- Both leaves are adjacent to the originator, but it cannot inform both in the same round.
private abbrev clash : MinimumBroadcastTimeInstance := (3, [(0, 1), (0, 2)], [0], 1)

private theorem clash_no : minimumBroadcastTimeSingleOriginatorDec (bitEncode clash) = false := by
  classical
  simp only [minimumBroadcastTimeSingleOriginatorDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, V, E, h₀, h₁, hs⟩
  obtain ⟨-, hor, hmatch, hnew⟩ := hs 1 le_rfl le_rfl
  rw [Nat.sub_self, h₀] at hor hnew
  have sent (v : Fin 3) (hv : v.val ≠ 0) : s(0, v) ∈ E 1 := by
    have h : v ∈ V 1 := by rw [show V 1 = Set.univ from h₁]; trivial
    rw [hnew] at h
    obtain ⟨u, hu⟩ := h.resolve_left (fun h => hv (List.mem_singleton.mp h))
    obtain ⟨a, b, he, ha, -⟩ := hor _ hu
    have ha' : a.val = 0 := List.mem_singleton.mp ha
    rcases Sym2.eq_iff.mp he with ⟨rfl, -⟩ | ⟨-, rfl⟩
    · rwa [show u = 0 from Fin.ext ha'] at hu
    · contradiction
  exact hmatch _ (sent 1 (by decide)) _ (sent 2 (by decide)) (by decide) 0
    (Sym2.mem_iff.mpr (.inl rfl)) (Sym2.mem_iff.mpr (.inl rfl))

-- The same polynomial-time verifier must handle both extremes and a failed decode.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode idle).length ∧ R (bitEncode idle, w) = true) ∧
    ∀ x ∈ [bitEncode clash, []], ∀ w : List Bool, w.length ≤ p.eval x.length → R (x, w) = false := by
  obtain ⟨p, R, hR, spec⟩ := minimumBroadcastTimeSingleOriginator_mem_NP
  refine ⟨p, R, hR, (spec _).mp idle_yes, fun x hx w hw => ?_⟩
  have no : minimumBroadcastTimeSingleOriginatorDec x = false := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact clash_no
    · rfl
  exact Bool.eq_false_iff.mpr fun h => Bool.false_ne_true (no.symm.trans ((spec x).mpr ⟨w, hw, h⟩))

end CSLibExtTest.MinimumBroadcastTimeSingleOriginator
