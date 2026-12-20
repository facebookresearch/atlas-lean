/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Foundations.Semantics.LTS.CSPFailuresDivergences

/-! Tests for the CSP failures-divergences model. -/

namespace Cslib.LTS

variable {Event State : Type*} (P : CSPFailuresDivergences Event)

/- Even the least element cannot record events after termination. -/
example (a : Event) (X : Set (Option Event)) :
    ([some a, none], X) ∈ (⊥ : CSPFailuresDivergences Event).failures :=
  ⟨[a], .inr rfl⟩

example (a : Event) : [none, some a] ∉ (⊥ : CSPFailuresDivergences Event).divergences := by
  rintro ⟨u, hu | hu⟩ <;> cases u <;> simp at hu

/- A final divergent tick can be removed and replaced by any admissible continuation. -/
example (u : List Event) (a : Event) (X : Set (Option Event))
    (h : u.map some ++ [none] ∈ P.divergences) :
    (u.map some ++ [some a, none], X) ∈ P.failures :=
  P.d2 (P.d1 (P.d3 h) ⟨[a], .inr rfl⟩)

/- Termination permits the joint refusal of all ordinary events, even on an infinite alphabet. -/
example {s : List (Option Event)} (X : Set (Option Event)) (hx : none ∉ X)
    (h : s ++ [none] ∈ cspFailureTraces P.failures) : (s, X) ∈ P.failures := by
  apply P.f2 (P.f4 h)
  rintro (_ | a) ha
  · exact (hx ha).elim
  · exact ⟨a, rfl⟩

/- After termination F3 allows every refusal, including termination itself. -/
example (h : [none] ∈ cspFailureTraces P.failures) : ([none], Set.univ) ∈ P.failures := by
  obtain ⟨X, hX⟩ := h
  have disabled : ∀ a ∈ (Set.univ : Set (Option Event)), [none] ++ [a] ∉
      cspFailureTraces P.failures := by
    intro a _ ha
    obtain ⟨u, hu | hu⟩ := P.admissible ha <;> cases u <;> simp at hu
  simpa using P.f3 hX disabled

/- The representation takes flooded failures, not just the failures before flooding. -/
example (lts : LTS State (Option (Option Event))) (p : State) :
    (lts.cspFailuresDivergences p).failures = (lts.cspObservations p).2.2.2 ∧
    (lts.cspFailuresDivergences p).divergences = (lts.cspObservations p).2.1 := ⟨rfl, rfl⟩

private def deadlock : LTS Unit (Option (Option Empty)) where
  Tr _ _ _ := False

/- With no ordinary events, deadlock is still a strict refinement of the least element. -/
example : ⊥ < deadlock.cspFailuresDivergences () := by
  refine lt_of_le_not_ge bot_le fun h => ?_
  have hd := (CSPFailuresDivergences.le_iff.mp h).2
    (show [] ∈ (⊥ : CSPFailuresDivergences Empty).divergences from ⟨[], .inl rfl⟩)
  obtain ⟨_, _, _, _, _, _, _, _, run, _⟩ := mem_csp_divergences_iff.mp hd
  exact run 0

end Cslib.LTS
