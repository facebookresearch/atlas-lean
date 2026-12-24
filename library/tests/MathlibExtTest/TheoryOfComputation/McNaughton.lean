/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.TheoryOfComputation.McNaughton

/-! # Tests for McNaughton's theorem -/

namespace Cslib.McNaughtonWanted

open Automata.ωAcceptor Filter

/-- The automaton can guess the start of an all-zero suffix. -/
private def eventuallyZero : Automata.NA.Buchi (Fin 2) (Fin 2) where
  start := {0}
  accept := {1}
  Tr q x r := q = 1 → x = 0 ∧ r = 1

private def oneThenZero : ωSequence (Fin 2) :=
  ωSequence.cons 1 (ωSequence.const 0)

private lemma accepts_oneThenZero : oneThenZero ∈ language eventuallyZero := by
  let ss := ωSequence.cons (0 : Fin 2) (ωSequence.const 1)
  refine ⟨ss, ⟨rfl, ?_⟩, ?_⟩
  · intro j
    cases j with
    | zero => exact fun h => ((by decide : (0 : Fin 2) ≠ 1) h).elim
    | succ j => exact fun _ => ⟨rfl, rfl⟩
  · apply Eventually.frequently
    exact (eventually_ge_atTop 1).mono (fun j hj => by
      cases j with
      | zero => omega
      | succ j => rfl)

private lemma rejects_constantOne : (ωSequence.const (1 : Fin 2)) ∉ language eventuallyZero := by
  rintro ⟨ss, hrun, hacc⟩
  obtain ⟨j, hj⟩ := hacc.exists
  exact (by decide : (1 : Fin 2) ≠ 0) ((hrun.trans j hj).1)

example : ∃ (m : ℕ) (d : Automata.DA.Muller (Fin m) (Fin 2)),
    oneThenZero ∈ language d ∧ (ωSequence.const (1 : Fin 2)) ∉ language d := by
  obtain ⟨m, d, hd⟩ := mcNaughton_wanted 2 2 eventuallyZero
  exact ⟨m, d, hd.symm ▸ accepts_oneThenZero, hd.symm ▸ rejects_constantOne⟩

end Cslib.McNaughtonWanted
