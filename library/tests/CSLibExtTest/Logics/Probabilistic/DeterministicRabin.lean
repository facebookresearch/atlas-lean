/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Probabilistic.DeterministicRabin

/-! # Deterministic Rabin acceptance on one-state machines -/

open Cslib Cslib.Automata Cslib.Automata.ωAcceptor

-- No pairs: the run still exists, but it cannot be accepting.
example (w : ωSequence Bool) :
    let a : DA.Rabin Unit Bool := { start := (), tr _ _ := (), accept := ∅ }
    (∃! s, a.toNARabin.Run w s) ∧ w ∉ language a := by
  intro a
  refine ⟨a.existsUnique_run w, ?_⟩
  rw [DA.Rabin.mem_language_iff]
  simp [a]

-- One good pair suffices. Swapping the two components here would reject every word.
example (w : ωSequence Bool) :
    w ∈ language ({
      start := ()
      tr _ _ := ()
      accept := {(∅, ∅), (∅, Set.univ)} } : DA.Rabin Unit Bool) := by
  rw [DA.Rabin.mem_language_iff]
  refine ⟨(∅, Set.univ), by simp, Filter.Eventually.of_forall fun _ => by simp, ?_⟩
  exact (Filter.Eventually.of_forall fun _ => Set.mem_univ _).frequently

-- The two requirements cannot be met by different pairs.
example (w : ωSequence Bool) :
    w ∉ language ({
      start := ()
      tr _ _ := ()
      accept := {(∅, ∅), (Set.univ, Set.univ)} } : DA.Rabin Unit Bool) := by
  rw [DA.Rabin.mem_language_iff]
  rintro ⟨p, hp, hL, hK⟩
  obtain ⟨n, hnK, hnL⟩ := (hK.and_eventually hL).exists
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl
  · exact hnK
  · exact hnL (Set.mem_univ _)
