/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.DominatingSetLocallyConnectedSatDecPolyManyOneRedDominatingSetLocallyConnected

/-! # The same polynomial reduction accepts a unit clause and rejects conflicting units. -/

open Cslib.CookLevin
open MetaMathlibExt.Complexity.NPComplete.DominatingSetLocallyConnected

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    dominatingSetLocallyConnectedDec (f (encodeCNF [[(3, true)]])) = true ∧
    dominatingSetLocallyConnectedDec (f (encodeCNF [[(3, true)], [(3, false)]])) = false ∧
    dominatingSetLocallyConnectedDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_dominatingSetLocallyConnected
  refine ⟨f, hf, ?_⟩
  rw [← h, ← h, ← h]
  have inj : Function.Injective encodeCNF :=
    fun _ _ e => Option.some.inj (by simpa using congrArg decodeCNF e)
  have yes : CNFSat [[(3, true)]] := by
    exact ⟨fun _ => true, by simp⟩
  have no : ¬CNFSat [[(3, true)], [(3, false)]] := by
    rintro ⟨v, hv⟩
    simp at hv
  have bad (φ : CNF) : encodeCNF φ ≠ [] := by simp [encodeCNF]
  unfold satDec
  refine ⟨if_pos ⟨_, rfl, yes⟩, if_neg ?_, if_neg ?_⟩
  · rintro ⟨φ, he, hs⟩
    exact no (inj he ▸ hs)
  · rintro ⟨φ, he, _⟩
    exact bad φ he
