/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.BetweennessSatDecPolyManyOneRedBetweenness

/-!
# Tests for SAT reduction to BETWEENNESS
-/

open MetaMathlibExt.Complexity.NPComplete.Betweenness Cslib.CookLevin

-- The same polynomial-time map must handle all three inputs.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    betweennessDec (f (encodeCNF [[(2, true), (5, false)], [(5, true)]])) = true ∧
    betweennessDec (f (encodeCNF [[(2, true)], [(2, false)]])) = false ∧
    betweennessDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_betweenness
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · have yes : encodeCNF [[(2, true), (5, false)], [(5, true)]] ∈ SATLang :=
      ⟨[[(2, true), (5, false)], [(5, true)]], rfl, fun _ => true, by simp⟩
    rw [← h]
    simp only [satDec, yes, ↓reduceIte]
  · have no : encodeCNF [[(2, true)], [(2, false)]] ∉ SATLang := by
      rintro ⟨φ, he, v, hv⟩
      obtain rfl := encodeCNF_injective he
      have a := hv [(2, true)] (by simp)
      have b := hv [(2, false)] (by simp)
      simp at a b
      simp [a] at b
    rw [← h]
    simp only [satDec, no, ↓reduceIte]
  · have bad : [true] ∉ SATLang := by
      rintro ⟨φ, he, _⟩
      have hd : decodeCNF [true] = none := rfl
      rw [← he, decodeCNF_encodeCNF] at hd
      contradiction
    rw [← h]
    simp only [satDec, bad, ↓reduceIte]
