/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Automata.Transducers.TapeAutomaton

/-! # Tests for empty contributions, multiple starts and synchronous complementation -/

namespace Cslib.Automata.TapeAutomaton

private def three : TapeAutomaton Bool 3 where
  State := Unit
  machine := {
    start := Set.univ
    accept := Set.univ
    Tr _ c _ := c = ![none, some true, some false] ∨ c = ![some false, some false, none] }

example : three.Reads ![[false], [true, false], [false]] := by
  refine ⟨[![none, some true, some false], ![some false, some false, none]],
    ⟨(), trivial, (), trivial, .stepL (s2 := ()) (Or.inl rfl) (.stepL (Or.inr rfl) .refl)⟩, ?_⟩
  decide

-- Two possible starts. Only one accepts the empty trace; a transition may erase its input.
private def erase : TapeAutomaton Bool 2 where
  State := Bool
  machine := {
    start := Set.univ
    accept := {true}
    Tr p c q := p = false ∧ c = ![some true, none] ∧ q = true }

example : ¬ erase.LengthPreserving := by
  intro h
  obtain ⟨a, ha⟩ := h false ![some true, none] true ⟨rfl, rfl, rfl⟩ 1
  cases ha

example : Transducer.Translates erase.wordTransducer [true] [] := by
  rw [translates_iff]
  exact ⟨[![some true, none]], ⟨false, trivial, true, rfl, .stepL ⟨rfl, rfl, rfl⟩ .refl⟩,
    Fin.forall_fin_two.mpr ⟨rfl, rfl⟩⟩

example : ¬ Acceptor.Accepts erase.machine.complement [] := by
  rw [NA.FinAcc.accepts_complement_iff, not_not]
  exact ⟨true, trivial, true, rfl, .refl⟩

example : Transducer.Translates (diagonal Bool).syncCompl.wordTransducer [false] [true] := by
  rw [translates_syncCompl_iff diagonal_lengthPreserving, translates_diagonal_iff]
  decide

example : ¬ Transducer.Translates (diagonal Bool).syncCompl.wordTransducer [true] [] := by
  rw [translates_syncCompl_iff diagonal_lengthPreserving, translates_diagonal_iff]
  decide

end Cslib.Automata.TapeAutomaton
