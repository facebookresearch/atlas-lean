/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.QuadraticEquationsOverGF2SatDecPolyManyOneRedQuadraticEquationsOverGF2

/-!
# Testing the reduction on unit clauses and an invalid encoding
-/

open Cslib.CookLevin MetaMathlibExt.Complexity.NPComplete.QuadraticEquationsOverGF2

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    quadraticEquationsOverGF2Dec (f (encodeCNF [[(4, true)]])) = true ∧
    quadraticEquationsOverGF2Dec (f (encodeCNF [[(4, true)], [(4, false)]])) = false ∧
    quadraticEquationsOverGF2Dec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_quadraticEquationsOverGF2
  refine ⟨f, hf, ?_⟩
  have yes : encodeCNF [[(4, true)]] ∈ SATLang :=
    ⟨_, rfl, fun _ => true, by simp⟩
  have no : encodeCNF [[(4, true)], [(4, false)]] ∉ SATLang := by
    rintro ⟨φ, he, v, hv⟩
    obtain rfl := encodeCNF_injective he
    have hp := hv [(4, true)] (by simp)
    have hn := hv [(4, false)] (by simp)
    simp at hp hn
    simp [hp] at hn
  have bad : [] ∉ SATLang := by
    rintro ⟨φ, he, _⟩
    simp [encodeCNF] at he
  rw [← h, ← h, ← h]
  simp [satDec, yes, no, bad]
