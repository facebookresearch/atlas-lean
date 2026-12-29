/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.DecisionTreeSatDecPolyManyOneRedDecisionTree

/-!
# Testing the reduction on two formulas and a truncated encoding
-/

open MetaMathlibExt.Complexity.NPComplete.DecisionTree Cslib.CookLevin

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    decisionTreeDec (f (encodeCNF [[(2, true)], [(2, true), (3, false)]])) = true ∧
    decisionTreeDec (f (encodeCNF [[(2, true)], [(2, false)]])) = false ∧
    decisionTreeDec (f [true, false, true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_decisionTree
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec, ite_eq_left]
    refine ⟨_, rfl, fun _ => true, ?_⟩
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> exact ⟨2, true, by simp, rfl⟩
  · rw [← h, satDec, ite_eq_right]
    rintro ⟨φ, he, v, hv⟩
    obtain rfl := encodeCNF_injective he
    have hp := hv [(2, true)] (by simp)
    have hn := hv [(2, false)] (by simp)
    simp at hp hn
    simp [hp] at hn
  · rw [← h, satDec, ite_eq_right]
    rintro ⟨φ, he, _⟩
    have hd : decodeCNF [true, false, true] = none := rfl
    rw [← he, decodeCNF_encodeCNF] at hd
    contradiction
