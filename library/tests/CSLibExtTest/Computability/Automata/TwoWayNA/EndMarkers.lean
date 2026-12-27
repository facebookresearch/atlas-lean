/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Automata.TwoWayNA.EndMarkers

namespace Cslib.Automata.TwoWayNA.EndMarkersTest

open BlindAlternatingFiniteAutomataWanted (markedInput)

-- On an empty alphabet the head can bounce between the two markers forever.
private def bounce : TwoWayNA (Fin 1) (Fin 0 ⊕ Fin 2) where
  Tr _ a s _ := (a = .inr 0 ∧ s = .pos) ∨ (a = .inr 1 ∧ s = .neg)
  start := {0}
  accept := {0}

example : bounce.IsEndMarked := by
  rw [isEndMarked_iff]
  refine ⟨⟨0, rfl⟩, fun p q => ?_⟩
  simp [bounce]

example : ¬ ({ bounce with Tr := fun _ _ s _ => s = .pos } :
    TwoWayNA (Fin 1) (Fin 0 ⊕ Fin 2)).IsEndMarked := by
  intro h
  rw [isEndMarked_iff] at h
  exact (h.2 0 0).2.2 rfl

-- The first visit to the right marker suffices; no halt or exit is needed.
example : [] ∈ bounce.markedLanguage := by
  rw [mem_markedLanguage_iff]
  let w := markedInput ([] : List (Fin 0))
  refine ⟨⟨w, 0, 0⟩, ⟨rfl, rfl, rfl⟩, ⟨w, 0, ⟨1, by decide⟩⟩,
    [(.inr 0, .pos)], .stepL ?_ .refl, rfl, rfl⟩
  exact ⟨rfl, rfl, Or.inl ⟨rfl, rfl⟩, rfl⟩

example : bounce.markedCode =
    [false, true, false, true, true, false, true, true, false] := by
  simp [markedCode_def, tableHeader_def, bounce, markedInput, List.finRange]

-- A one-letter alphabet and a self-loop: one transition bit, no marker columns.
example : oneWayCode (k := 1) (n := 1) ⟨fun _ _ => {0}, {0}, ∅⟩ =
    [true, false, true, false, true, false, true] := by
  simp [oneWayCode_def, tableHeader_def, List.finRange]

end Cslib.Automata.TwoWayNA.EndMarkersTest
