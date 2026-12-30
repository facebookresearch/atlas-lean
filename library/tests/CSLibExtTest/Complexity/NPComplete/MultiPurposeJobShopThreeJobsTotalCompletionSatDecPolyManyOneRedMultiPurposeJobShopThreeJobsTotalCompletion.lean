/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MultiPurposeJobShopThreeJobsTotalCompletionSatDecPolyManyOneRedMultiPurposeJobShopThreeJobsTotalCompletion
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# SAT reduction tests for three-job multipurpose job shop scheduling

A single reduction witness accepts a satisfiable formula and rejects both a contradictory
formula and a truncated encoding.
-/

namespace CSLibExtTest.Complexity.NPComplete.MultiPurposeJobShopThreeJobsTotalCompletionSatDecPolyManyOneRedMultiPurposeJobShopThreeJobsTotalCompletion

open Cslib.CookLevin
open MetaMathlibExt.Complexity.NPComplete.MultiPurposeJobShopThreeJobsTotalCompletion

private def satisfiable : CNF := [[(0, true), (1, true)], [(0, false)]]

private def contradictory : CNF := [[(0, true), (1, true)], [(0, false)], [(1, false)]]

private theorem satisfiable_sat : CNFSat satisfiable := by
  refine ⟨fun x => decide (x = 1), fun c hc => ?_⟩
  simp only [satisfiable, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨1, true, by simp, rfl⟩
  · exact ⟨0, false, by simp, rfl⟩

private theorem contradictory_unsat : ¬ CNFSat contradictory := by
  rintro ⟨a, h⟩
  obtain ⟨x, b, hm, hb⟩ := h [(0, false)] (by simp [contradictory])
  simp only [List.mem_singleton, Prod.mk.injEq] at hm
  obtain ⟨rfl, rfl⟩ := hm
  obtain ⟨y, d, hm, hd⟩ := h [(1, false)] (by simp [contradictory])
  simp only [List.mem_singleton, Prod.mk.injEq] at hm
  obtain ⟨rfl, rfl⟩ := hm
  obtain ⟨v, p, hm, hp⟩ := h [(0, true), (1, true)] (by simp [contradictory])
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [hb] at hp
    contradiction
  · rw [hd] at hp
    contradiction

example : ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    multiPurposeJobShopThreeJobsTotalCompletionDec (f (encodeCNF satisfiable)) = true ∧
    multiPurposeJobShopThreeJobsTotalCompletionDec (f (encodeCNF contradictory)) = false ∧
    multiPurposeJobShopThreeJobsTotalCompletionDec (f [true]) = false := by
  obtain ⟨f, hf, hr⟩ := satDec_polyManyOneRed_multiPurposeJobShopThreeJobsTotalCompletion
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← hr, Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF]
    exact satisfiable_sat
  · rw [← hr, ← Bool.not_eq_true, Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF]
    exact contradictory_unsat
  · rw [← hr]
    have hn : ¬ IsSATEncoded [true] := by
      rintro ⟨φ, h, _⟩
      have he := decodeCNF_encodeCNF φ
      rw [h] at he
      cases he
    simp [satDec, SATLang, hn]

end CSLibExtTest.Complexity.NPComplete.MultiPurposeJobShopThreeJobsTotalCompletionSatDecPolyManyOneRedMultiPurposeJobShopThreeJobsTotalCompletion
