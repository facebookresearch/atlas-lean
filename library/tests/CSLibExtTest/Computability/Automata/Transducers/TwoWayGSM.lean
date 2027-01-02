/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Automata.Transducers.TwoWayGSM

/-! # Tests for two-way generalized sequential machines

* `silent` (no instruction; its initial state is final) translates every word to the empty word, and
  `{p | p.2 = []}` is in $\mathrm{2DGSM}$.
* `stamp` (on the left end-marker, write `true` and go to the final state) translates every word to
  `[true]`, also through the upstream `Transducer` interface.
* `fallOff` (its only instruction moves left from the left end-marker) translates no word.
* `twoChoices` (two instructions in one state) is not deterministic.
* The transduction $w \mapsto ww$ over `Bool` is in $\mathrm{2DGSM}$. -/

namespace Cslib.Automata.TwoWayGSM.Tests

/-- No instruction; the initial state is final. -/
private def silent : TwoWayGSM Unit Bool Bool where
  instructions := ∅
  initial := ()
  final := ()
  source_ne_final := by simp

-- The empty computation translates every word to the empty word.
example (w : List Bool) : silent.Translates w [] := by
  rw [translates_iff]
  exact ⟨0, .refl⟩

-- `{p | p.2 = []}` is in `2DGSM`, realized by the deterministic `silent`.
example : IsTwoWayDGSMTransduction {p : List Bool × List Bool | p.2 = []} := by
  have hdet : silent.IsDeterministic := by
    rw [isDeterministic_iff]
    simp [silent]
  have hnil (w : List Bool) : silent.Translates w [] := by
    rw [translates_iff]
    exact ⟨0, .refl⟩
  refine (isTwoWayDGSMTransduction_iff _).mpr ⟨Unit, inferInstance, silent, hdet, ?_⟩
  ext ⟨w, z⟩
  rw [mem_transduction]
  exact ⟨fun h => hdet.functional h (hnil w), fun (h : z = []) => h ▸ hnil w⟩

/-- On the left end-marker, write `true` and go to the final state. -/
private def stamp : TwoWayGSM Bool Bool Bool where
  instructions := {⟨false, .leftEnd, true, [true], 0, true, [], 0⟩}
  initial := false
  final := true
  source_ne_final := by simp

-- `stamp` translates every word to `[true]`.
example (w : List Bool) : stamp.Translates w [true] := by
  rw [translates_iff]
  refine ⟨0, .single ?_⟩
  rw [step_iff]
  refine ⟨⟨false, .leftEnd, true, [true], 0, true, [], 0⟩, by simp [stamp], rfl, .leftEnd,
    MultiHeadAutomaton.getElem?_tape_zero w, Or.inl ⟨rfl, rfl, by simp, rfl⟩, Nat.zero_le _⟩

-- The translation is also the one of the upstream transducer interface.
example (w : List Bool) : Transducer.Translates stamp w [true] := by
  rw [translates_iff_transducer, translates_iff]
  refine ⟨0, .single ?_⟩
  rw [step_iff]
  exact ⟨⟨false, .leftEnd, true, [true], 0, true, [], 0⟩, by simp [stamp], rfl, .leftEnd,
    MultiHeadAutomaton.getElem?_tape_zero _, Or.inl ⟨rfl, rfl, by simp, rfl⟩, Nat.zero_le _⟩

/-- Its only instruction moves left from the start, off the tape. -/
private def fallOff : TwoWayGSM Bool Bool Bool where
  instructions := {⟨false, .leftEnd, true, [], -1, true, [], -1⟩}
  initial := false
  final := true
  source_ne_final := by simp

-- `fallOff` translates no word.
example (w z : List Bool) : ¬ fallOff.Translates w z := by
  rw [translates_iff]
  rintro ⟨i, h⟩
  rcases h.cases_head with h | ⟨d, hd, -⟩
  · simp [fallOff] at h
  · rw [step_iff] at hd
    obtain ⟨ι, hι, -, s, -, hb, -⟩ := hd
    simp only [fallOff, Finset.mem_singleton] at hι
    subst hι
    rcases hb with ⟨-, -, h, -⟩ | ⟨-, -, h, -⟩ <;> simp at h

/-- Two instructions start in the state `false`. -/
private def twoChoices : TwoWayGSM Bool Bool Bool where
  instructions := {⟨false, .leftEnd, true, [], 0, true, [], 0⟩,
    ⟨false, .leftEnd, true, [true], 0, true, [], 0⟩}
  initial := false
  final := true
  source_ne_final := by simp

-- `twoChoices` is not deterministic.
example : ¬ twoChoices.IsDeterministic := by
  rw [isDeterministic_iff]
  intro h
  have := h ⟨false, .leftEnd, true, [], 0, true, [], 0⟩ (by simp [twoChoices])
    ⟨false, .leftEnd, true, [true], 0, true, [], 0⟩ (by simp [twoChoices]) rfl
  simp at this

-- Over `Bool`, the transduction `w ↦ ww` is realized by a deterministic 2gsm.
example : IsTwoWayDGSMTransduction {p : List Bool × List Bool | p.2 = p.1 ++ p.1} :=
  isTwoWayDGSMTransduction_append_self

end Cslib.Automata.TwoWayGSM.Tests
