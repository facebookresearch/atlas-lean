/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MinimumBroadcastTimeFixedKMemNP

/-!
# Fixed-time broadcast certificates at the lower endpoint

One transmission against the listed orientation followed by three idle steps suffices.
Repeating the origin in the base list instead makes the instance malformed.
-/

namespace CSLibExtTest.Complexity.NPComplete.MinimumBroadcastTimeFixedKMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MinimumBroadcastTimeFixedK
open MetaMathlibExt.Complexity.NPComplete.MinimumBroadcastTime

example :
    let input := fun A : List ℕ => bitEncode ((2, [(1, 0)], A) : MinimumBroadcastTimeFixedKInstance)
    ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
      MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
        (∃ w : List Bool, w.length ≤ p.eval (input [0]).length ∧ R (input [0], w) = true) ∧
        (∀ w : List Bool, w.length ≤ p.eval (input [0, 0]).length → R (input [0, 0], w) = false) := by
  dsimp only
  obtain ⟨p, R, hR, hs⟩ := minimumBroadcastTimeFixedK_mem_NP 4 le_rfl
  refine ⟨p, R, hR, (hs _).mp ?_, fun w hw => ?_⟩
  · simp only [minimumBroadcastTimeFixedKDec, bitDecode_bitEncode, decide_eq_true_eq]
    unfold withBound
    refine ⟨by unfold WellFormed; decide, fun j => if j = 0 then {0} else Set.univ,
      fun j => if j = 1 then {s(0, 1)} else ∅, ?_, rfl, ?_⟩
    · ext v
      change v = (0 : Fin 2) ↔ v.val ∈ [0]
      rw [List.mem_singleton]
      exact Fin.ext_iff
    · intro j hj _
      by_cases h : j = 1
      · subst j
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp [Graph, Cslib.Complexity.Karp.edgeGraph]
        · simp only [↓reduceIte, Set.mem_singleton_iff]
          rintro e rfl
          exact ⟨0, 1, rfl, rfl, by decide⟩
        · simp
        · ext v
          change Fin 2 at v
          fin_cases v
          · exact ⟨fun _ => Or.inl rfl, fun _ => trivial⟩
          · exact ⟨fun _ => Or.inr ⟨0, rfl⟩, fun _ => trivial⟩
      · simp [h, BroadcastStep, show j - 1 ≠ 0 by omega, show j ≠ 0 by omega]
  · apply Bool.eq_false_iff.mpr
    intro h
    have he := (hs _).mpr ⟨w, hw, h⟩
    simp [minimumBroadcastTimeFixedKDec, bitDecode_bitEncode, WellFormed, withBound] at he

end CSLibExtTest.Complexity.NPComplete.MinimumBroadcastTimeFixedKMemNP
