/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.TreeAcceptanceGame

/-!
# Tests for the acceptance game of a tree

A tree automaton without transitions rejects the constant tree, and Automaton has no winning
strategy from the initial position of its acceptance game. The one-state Büchi tree automaton
with every transition and every state accepting accepts the constant tree, and so does its
Muller tree automaton. The success conditions of Rabin, Streett and parity tree automata are
those of their Muller tree automata.
-/

namespace CSLibExtTest.Logics.TreeAcceptanceGame

open Cslib.Logic.S2S Cslib.Logic.TreeAutomata

-- The Muller tree automaton with one state and no transitions.
private def stuck : MullerTreeAutomaton Unit Unit := ⟨(), ∅, Set.univ⟩

-- It has no run on the constant tree.
example : (fun _ => ()) ∉ stuck.language := by
  rintro ⟨ρ, ⟨-, h⟩, -⟩
  exact h []

-- Automaton has no move but the move into the sink, and loses.
example : acceptanceStart stuck.trans (fun _ => ()) stuck.initial ∉
    Cslib.Games.Arena.winningRegion (acceptanceWinning stuck.trans (fun _ => ()) stuck.accept)
      .even :=
  acceptanceStart_not_mem_winningRegion (fun τ hτ => absurd hτ (by simp [stuck])) _

-- The one-state Büchi tree automaton with every transition and every state accepting.
private def everything : BuchiTreeAutomaton Unit Unit := ⟨(), Set.univ, Set.univ⟩

-- Its Muller tree automaton accepts the constant tree, with the constant run.
example : (fun _ => ()) ∈ everything.toMuller.language := by
  rw [BuchiTreeAutomaton.language_toMuller]
  exact ⟨fun _ => (), ⟨rfl, fun _ => trivial⟩,
    fun _ => ⟨(), Filter.Frequently.of_forall fun _ => rfl, trivial⟩⟩

example {Q A : Type*} [Finite Q] [Finite A] (R : RabinTreeAutomaton Q A) (ρ : Node → Q) :
    R.IsSuccessful ρ ↔ R.toMuller.IsSuccessful ρ :=
  (R.isSuccessful_iff ρ).trans (R.toMuller.isSuccessful_iff ρ).symm

example {Q A : Type*} [Finite Q] [Finite A] (S : StreettTreeAutomaton Q A) (ρ : Node → Q) :
    S.IsSuccessful ρ ↔ S.toMuller.IsSuccessful ρ :=
  (S.isSuccessful_iff ρ).trans (S.toMuller.isSuccessful_iff ρ).symm

example {Q A : Type*} [Finite Q] [Finite A] (P : ParityTreeAutomaton Q A) (ρ : Node → Q) :
    P.IsSuccessful ρ ↔ P.toMuller.IsSuccessful ρ :=
  (P.isSuccessful_iff ρ).trans (P.toMuller.isSuccessful_iff ρ).symm

end CSLibExtTest.Logics.TreeAcceptanceGame
