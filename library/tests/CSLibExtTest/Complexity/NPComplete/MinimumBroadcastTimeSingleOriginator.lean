/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MinimumBroadcastTimeFixedK
import CSLibExt.Complexity.NPComplete.MinimumBroadcastTimeSingleOriginator

/-!
# Tests for the SAT reduction to single-originator broadcast
-/

namespace CSLibExtTest.Complexity.NPComplete.MinimumBroadcastTimeSingleOriginator

open Cslib.CookLevin
open MetaMathlibExt.Complexity.NPComplete.MinimumBroadcastTimeSingleOriginator
open MetaMathlibExt.Complexity.NPComplete.MinimumBroadcastTimeFixedK

/-- The root cannot call both the path successor and a branch in the first round. -/
example {K : ℕ} {adj : Fin 3 → Fin 3 → Prop} (s : TimedCalls adj {0} K) : 2 ≤ K := by
  by_contra h
  have first (v : Fin 3) (hv : v ≠ 0) : s.time v = 1 ∧ s.sender v = 0 := by
    have hp : s.time v ≠ 0 := fun he => hv ((s.time_zero v).mp he)
    have := s.time_le v
    have := (s.call v (Nat.pos_of_ne_zero hp)).2
    exact ⟨by omega, (s.time_zero _).mp (by omega)⟩
  obtain ⟨ht, hs⟩ := first 1 (by decide)
  obtain ⟨ht', hs'⟩ := first 2 (by decide)
  exact (by decide : (1 : Fin 3) ≠ 2) (s.unique _ _ (by omega) (ht.trans ht'.symm)
    (hs.trans hs'.symm))

/-- The same reduction accepts the empty formula, rejects an empty clause, and rejects a
truncated encoding. -/
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    minimumBroadcastTimeSingleOriginatorDec (f (encodeCNF [])) = true ∧
    minimumBroadcastTimeSingleOriginatorDec (f (encodeCNF [[]])) = false ∧
    minimumBroadcastTimeSingleOriginatorDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_minimumBroadcastTimeSingleOriginator
  refine ⟨f, hf, ?_, ?_, ?_⟩ <;> rw [← h]
  · have hs : IsSATEncoded (encodeCNF []) := ⟨[], rfl, fun _ => false, by simp⟩
    simp [satDec, SATLang, hs]
  · have hn : ¬IsSATEncoded (encodeCNF [[]]) := by
      rintro ⟨φ, he, a, ha⟩
      obtain rfl := encodeCNF_injective he
      simpa using ha [] (by simp)
    simp [satDec, SATLang, hn]
  · have hn : ¬IsSATEncoded [] := by
      rintro ⟨φ, he, _⟩
      have hl := encodeCNF_length φ
      rw [he, List.length_nil] at hl
      omega
    simp [satDec, SATLang, hn]

end CSLibExtTest.Complexity.NPComplete.MinimumBroadcastTimeSingleOriginator
