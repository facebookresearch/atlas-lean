/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Automata.BuchiCounterAutomata

/-! # Tests for Büchi counter automata and real-time Büchi one-counter automata -/

open Cslib Cslib.CounterAutomata Filter

namespace CSLibExtTest.Computability.Automata.BuchiCounterAutomata

/- A one-counter machine over `Bool` with one state and one transition: reading `true` with the
counter zero, it increments the counter. -/
private def incOnce : KCounterMachine Unit Bool 1 where
  init := ()
  trans := {((), some true, fun _ => 0, (), fun _ => 1)}
  change_ne_neg_one := by
    rintro q b i q' j h m -
    simp only [Set.mem_singleton_iff, Prod.mk.injEq] at h
    obtain ⟨-, -, -, -, rfl⟩ := h
    exact (by decide : (1 : SignType) ≠ -1)

-- From counter `0`, reading `true` steps to counter `1`.
example : incOnce.Step (some true) ((), fun _ => 0) ((), fun _ => 1) :=
  ⟨fun _ => 0, fun _ => 1, rfl, by simp, by simp⟩

-- The only transition needs the counter to be zero, so no step reading `true` leaves counter `1`.
example (y : Cslib.CounterMachine.Configuration Unit 1) :
    ¬incOnce.Step (some true) ((), fun _ => 1) y := by
  rintro ⟨i, j, h, hz, -⟩
  simp only [incOnce, Set.mem_singleton_iff, Prod.mk.injEq] at h
  obtain ⟨-, -, rfl, -, -⟩ := h
  simpa using hz 0

-- The machine has no transition reading the empty word.
example : incOnce.IsRealTime := by
  intro q i q' j h
  simp [incOnce] at h

/- A Büchi one-counter automaton over `Bool` with one accepting state, whose transitions read
every letter, test the counter either way and never change it. -/
private def loopAll : BuchiCounterAutomaton Unit Bool 1 where
  init := ()
  trans := {τ | τ.2.1 ≠ none ∧ τ.2.2.2.2 = 0}
  change_ne_neg_one := by
    rintro q b i q' j ⟨-, hj⟩ m -
    dsimp only at hj
    subst hj
    exact (by decide : (0 : SignType) ≠ -1)
  accept := Set.univ

/-- Reading the letters of an infinite word one per step, the labels spell that word. -/
private theorem spells_letters {α : Type*} (σ : ωSequence α) :
    (ωSequence.mk fun n => (some (σ n)).toList).Spells σ := by
  have h : ∀ n, ((ωSequence.mk fun n => (some (σ n)).toList).take n).flatten = σ.take n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [ωSequence.take_succ', ωSequence.take_succ', List.flatten_append, ih]
      simp
  refine ⟨fun n => ?_, fun k => ⟨k, ?_⟩⟩
  · rw [h n, ωSequence.length_take]
  · rw [h k, ωSequence.length_take]

/-- Every infinite word over `Bool` is in the ω-language of `loopAll`. -/
private theorem loopAll_language : loopAll.language = ⊤ := by
  -- The run keeps the counter at `0` and reads one letter per step; the accepting state occurs at
  -- every position.
  refine eq_top_iff.mpr ((ωLanguage.le_def _ _).mpr fun σ _ => ?_)
  refine ⟨fun _ => ((), 0), ⟨rfl, fun n => some (σ n), fun n => ⟨0, 0, ?_, by simp, by simp⟩,
    spells_letters σ⟩, (), trivial, Frequently.of_forall fun _ => rfl⟩
  exact ⟨by simp, rfl⟩

-- A pushdown automaton with stack alphabet `Bool` accepts, with Büchi acceptance, every infinite
-- word over `Bool`: the one that `exists_pda_buchiLanguage_eq` gives for `loopAll`.
example : ∃ P : Cslib.Automata.PDA Bool Unit Bool, P.buchiLanguage loopAll.accept = ⊤ := by
  obtain ⟨P, -, -, -, -, hP⟩ := loopAll.exists_pda_buchiLanguage_eq
  exact ⟨P, hP.trans loopAll_language⟩

-- The automaton is deterministic: for each state, label and zero test, the only transition
-- returns to the single state without changing the counter, and no transition reads the empty
-- word.
example : loopAll.IsDeterministic := by
  refine ⟨fun q b i q₁ j₁ q₂ j₂ h₁ h₂ => ⟨rfl, h₁.2.trans h₂.2.symm⟩, ?_⟩
  rintro q i q₁ j₁ a q₂ j₂ ⟨h, -⟩
  exact absurd rfl h

/- A Büchi one-counter automaton over `Bool` with no transitions. -/
private def noMoves : BuchiCounterAutomaton Unit Bool 1 where
  init := ()
  trans := ∅
  change_ne_neg_one := by simp
  accept := Set.univ

-- With no transitions there is no run, so the ω-language is empty.
example : noMoves.language = ⊥ := by
  refine eq_bot_iff.mpr ((ωLanguage.le_def _ _).mpr ?_)
  rintro σ ⟨x, ⟨-, b, hstep, -⟩, -⟩
  obtain ⟨i, j, h, -⟩ := hstep 0
  exact absurd h (Set.notMem_empty _)

-- With no runs at all, the automaton has at most one accepting run on each infinite word.
example : noMoves.IsUnambiguous := by
  rintro σ x ⟨⟨-, b, hstep, -⟩, -⟩
  obtain ⟨i, j, h, -⟩ := hstep 0
  exact absurd h (Set.notMem_empty _)

/- A Büchi one-counter automaton over `Unit` with states `false` and `true`: a transition reading
the empty word goes from `false` to `true`, one reading the letter goes back, both need the counter
to be zero and leave it unchanged, and `true` is accepting. -/
private def lamAlt : BuchiCounterAutomaton Bool Unit 1 where
  init := false
  trans := {(false, none, fun _ => 0, true, fun _ => 0),
    (true, some (), fun _ => 0, false, fun _ => 0)}
  change_ne_neg_one := by
    rintro q b i q' j h m -
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h
    rcases h with ⟨-, -, -, -, rfl⟩ | ⟨-, -, -, -, rfl⟩ <;> exact (by decide : (0 : SignType) ≠ -1)
  accept := {true}

/-- The labels `none, some (), none, some (), …` spell every infinite word over `Unit`. -/
private theorem spells_alternating (σ : ωSequence Unit) :
    (ωSequence.mk fun n => (if n % 2 = 0 then (none : Option Unit) else some ()).toList).Spells
      σ := by
  have hlen : ∀ n, ((ωSequence.mk fun n =>
      (if n % 2 = 0 then (none : Option Unit) else some ()).toList).take n).flatten.length =
        n / 2 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [ωSequence.take_succ', List.flatten_append, List.length_append, ih]
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h] <;> omega
  refine ⟨fun n => List.ext_getElem (by simp [ωSequence.length_take])
    (fun _ _ _ => Subsingleton.elim _ _), fun k => ⟨2 * k, ?_⟩⟩
  rw [hlen]
  omega

-- On any infinite word over `Unit`, the configurations alternating between `false` and `true`, with
-- the counter at `0`, form an accepting run of `lamAlt` whose steps alternate between the empty
-- word and the letter.
example (σ : ωSequence Unit) : lamAlt.IsAcceptingRun σ (fun n => (decide (n % 2 = 1), 0)) := by
  refine ⟨⟨rfl, fun n => if n % 2 = 0 then none else some (), fun n => ?_,
    spells_alternating σ⟩, true, rfl, ?_⟩
  · rcases Nat.mod_two_eq_zero_or_one n with h | h
    · refine ⟨fun _ => 0, fun _ => 0, ?_, fun m => by simp, fun m => by simp⟩
      have h1 : (n + 1) % 2 = 1 := by omega
      simp [lamAlt, h, h1]
    · refine ⟨fun _ => 0, fun _ => 0, ?_, fun m => by simp, fun m => by simp⟩
      have h1 : (n + 1) % 2 = 0 := by omega
      simp [lamAlt, h, h1]
  · exact frequently_atTop.mpr fun a =>
      ⟨2 * a + 1, by omega, by simp only [decide_eq_true_eq]; omega⟩

/- A Büchi one-counter automaton over `Unit` whose only transition reads the empty word. -/
private def lamOnly : BuchiCounterAutomaton Unit Unit 1 where
  init := ()
  trans := {((), none, fun _ => 0, (), fun _ => 0)}
  change_ne_neg_one := by
    rintro q b i q' j h m -
    simp only [Set.mem_singleton_iff, Prod.mk.injEq] at h
    obtain ⟨-, -, -, -, rfl⟩ := h
    exact (by decide : (0 : SignType) ≠ -1)
  accept := Set.univ

-- `lamOnly` has no run on any infinite word: its steps read only the empty word, so their labels
-- spell no infinite word.
example (σ : ωSequence Unit) (x : ℕ → Cslib.CounterMachine.Configuration Unit 1) :
    ¬lamOnly.IsRun σ x := by
  rintro ⟨-, b, hstep, hspell⟩
  have hb : ∀ n, b n = none := by
    intro n
    obtain ⟨i, j, h, -⟩ := hstep n
    simp only [lamOnly, Set.mem_singleton_iff, Prod.mk.injEq] at h
    exact h.2.1
  have hconst : (ωSequence.mk fun n => (b n).toList) = ωSequence.const [] :=
    ωSequence.ext fun n => by simp [hb n, ωSequence.const]
  exact ωSequence.not_spells_empty σ (hconst ▸ hspell)

-- Every automaton of the enumeration is real time.
example (z : ℕ) : (realTimeOneCounter z).2.IsRealTime := by
  unfold realTimeOneCounter
  split
  · rintro q i q' j ⟨q, ℓ, t, q', e, -, -, h⟩
    simp at h
  · rintro q i q' j h
    exact absurd h (Set.notMem_empty _)

end CSLibExtTest.Computability.Automata.BuchiCounterAutomata
