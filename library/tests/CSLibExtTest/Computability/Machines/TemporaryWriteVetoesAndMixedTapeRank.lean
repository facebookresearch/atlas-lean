/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.TemporaryWriteVetoesAndMixedTapeRank
public meta import CSLibExt.Computability.Machines.TemporaryWriteVetoesAndMixedTapeRank

import Mathlib.Tactic
open VetoWrites Finset

example (old new : Fin 4 → Fin 4 → ZMod 2) : seen (ZMod 2) old new univ =
    Submodule.span (ZMod 2) (Set.range new) := by simp [seen]

example : let I := Fin 2 × Bool; let old := Pi.basisFun (ZMod 2) I
    ∃ flip : I → I, Function.Involutive flip ∧ ∀ S : Finset I, S.card = 2 →
      Disjoint S (S.image flip) →
      Module.finrank (ZMod 2) (seen (ZMod 2) old (fun i => old (flip i)) S) ≤ 2 := by
  obtain ⟨flip,inv,_,_,_,lose⟩ := force 1; exact ⟨flip,inv,lose⟩
