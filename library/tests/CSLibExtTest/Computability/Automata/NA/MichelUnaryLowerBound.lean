/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Automata.NA.MichelUnaryLowerBound

open Cslib Cslib.Automata Cslib.Automata.NA Cslib.Automata.NA.Buchi
open Michel ωAcceptor ωSequence

-- The single numbered letter repeated forever gives a recurring loop.
example : (const [some false, some true]).flatten ∈ language (ternary 1) := by
  have cycle : RecurringPair (const (some (0 : Fin 1))) 0 0 :=
    Filter.Frequently.of_forall fun _ => ⟨rfl, rfl⟩
  have accepted := (encodeWord_mem_iff _).mpr
    (mem_language_iff_recurringCycle.mpr ⟨_, .single cycle⟩)
  rw [encodeWord, map_const] at accepted
  exact accepted

-- Inserting the delimiter after each occurrence gives the rejected permutation word.
example : (const [some false, some true, none]).flatten ∉ language (ternary 1) := by
  have h := (fixedAlphabet_lower_bound 1 le_rfl).2.2.2.1 (Equiv.refl _)
  rw [← encodeWord_mem_iff, permutationWord, encodeWord_repeat (by simp [permutationBlock])] at h
  exact h

example {R : Type} [Fintype R] (B : Buchi R (Option Bool))
    (h : language B = (language (ternary 3))ᶜ) : 6 ≤ Fintype.card R :=
  (fixedAlphabet_lower_bound 3 (by decide)).2.2.2.2.2.2 R B h
