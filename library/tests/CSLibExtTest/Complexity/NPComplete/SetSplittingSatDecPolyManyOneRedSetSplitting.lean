/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.SetSplittingSatDecPolyManyOneRedSetSplitting

/-!
# Tests for the SAT reduction to SET SPLITTING
-/

namespace MetaMathlibExt.Complexity.NPComplete.SetSplitting

open Cslib.CookLevin

private def satisfiable : CNF := [[(5, true), (5, true), (4, false)], [(5, false)]]

private def contradictory : CNF := [[(5, true)], [(5, false)]]

private theorem decision_encode (φ : CNF) : satDec (encodeCNF φ) = true ↔ CNFSat φ := by
  classical
  have he : encodeCNF φ ∈ SATLang ↔ CNFSat φ := by
    exact ⟨fun ⟨ψ, h, hs⟩ => encodeCNF_injective h ▸ hs, fun h => ⟨φ, rfl, h⟩⟩
  unfold satDec
  by_cases h : encodeCNF φ ∈ SATLang
  · simp [h, he.mp h]
  · have hs : ¬CNFSat φ := mt he.mpr h
    simp [h, hs]

private theorem sat_yes : satDec (encodeCNF satisfiable) = true := by
  apply (decision_encode _).mpr
  refine ⟨fun _ => false, ?_⟩
  intro c hc
  simp only [satisfiable, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨4, false, by decide, rfl⟩
  · exact ⟨5, false, by decide, rfl⟩

private theorem sat_no : satDec (encodeCNF contradictory) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨v, hv⟩ := (decision_encode contradictory).mp h
  obtain ⟨x, b, hm, hb⟩ := hv [(5, true)] (by simp [contradictory])
  obtain ⟨y, d, hn, hd⟩ := hv [(5, false)] (by simp [contradictory])
  simp only [List.mem_singleton, Prod.mk.injEq] at hm hn
  rcases hm with ⟨rfl, rfl⟩
  rcases hn with ⟨rfl, rfl⟩
  have htf : true = false := hb.symm.trans hd
  cases htf

private theorem sat_malformed : satDec [true] = false := by
  classical
  have h : decodeCNF [true] = none := by decide
  have hn : [true] ∉ SATLang := by
    rintro ⟨φ, hφ, _⟩
    rw [← hφ, decodeCNF_encodeCNF] at h
    cases h
  unfold satDec
  rw [ite_eq_right hn]

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    setSplittingDec (f (encodeCNF satisfiable)) = true ∧
    setSplittingDec (f (encodeCNF contradictory)) = false ∧
    setSplittingDec (f [true]) = false := by
  obtain ⟨f, hpoly, hcorrect⟩ := satDec_polyManyOneRed_setSplitting
  exact ⟨f, hpoly, (hcorrect _).symm.trans sat_yes, (hcorrect _).symm.trans sat_no,
    (hcorrect _).symm.trans sat_malformed⟩

end MetaMathlibExt.Complexity.NPComplete.SetSplitting
