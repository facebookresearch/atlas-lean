/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Automata.NA.MichelUnaryWitness

open Cslib Cslib.Automata Cslib.Automata.NA Cslib.Automata.NA.Buchi
open Michel ωAcceptor

example : Fintype.card (CodeState 1) = 6 := card_codeState 1

-- Count up to the second letter, then count down to verify it.
example : (ternary 2).MTr (.inl .hub)
    (code (some (1 : Fin 2)) ++ code (some (1 : Fin 2))) (.inl .hub) := by
  rw [LTS.MTr.append_iff]
  exact ⟨.inl (.hold 1), (ternary_code _ _ _).mpr ⟨_, rfl, rfl⟩,
    (ternary_code _ _ _).mpr ⟨_, rfl, rfl⟩⟩

-- A shorter code cannot complete the downward count.
example : ¬ (ternary 2).MTr (.inl (.hold 1)) (code (some (0 : Fin 2))) (.inl .hub) := by
  rw [ternary_code]
  simp [automaton]

example : (ternary 1).MTr (.inl .hub) (code (n := 1) none) (.inl .sink) :=
  (ternary_code _ _ _).mpr ⟨_, rfl, rfl⟩

example {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    encodeWord (permutationWord σ) ∉ language (ternary n) :=
  fun h => permutationWord_not_mem σ ((encodeWord_mem_iff _).mp h)
