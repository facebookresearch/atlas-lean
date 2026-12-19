/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.UnitDedicatedProcessorCompletionTimeSatDecPolyManyOneRedUnitDedicatedProcessorCompletionTime

/-!
# Tests for the SAT reduction to dedicated-processor scheduling

The same polynomial-time map must separate a satisfiable formula from contradictory
unit clauses and reject undecodable input.
-/

open Cslib.CookLevin
open MetaMathlibExt.Complexity.NPComplete.UnitDedicatedProcessorCompletionTime

private theorem sat_encoded (φ : CNF) : satDec (encodeCNF φ) = true ↔ CNFSat φ := by
  classical
  simp only [satDec, ite_eq_left_iff, Bool.false_eq_true, imp_false, not_not]
  change (∃ ψ, encodeCNF ψ = encodeCNF φ ∧ CNFSat ψ) ↔ CNFSat φ
  constructor
  · rintro ⟨ψ, h, hs⟩
    have he := congrArg decodeCNF h
    simp only [decodeCNF_encodeCNF, Option.some.injEq] at he
    exact he ▸ hs
  · exact fun h => ⟨φ, rfl, h⟩

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    unitDedicatedProcessorCompletionTimeDec
      (f (encodeCNF [[(3, true), (7, true)], [(3, false)]])) = true ∧
    unitDedicatedProcessorCompletionTimeDec
      (f (encodeCNF [[(3, true)], [(3, false)]])) = false ∧
    unitDedicatedProcessorCompletionTimeDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_unitDedicatedProcessorCompletionTime
  refine ⟨f, hf, ?_⟩
  rw [← h, ← h, ← h, sat_encoded]
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun x => decide (x = 7), ?_⟩
    intro C hC
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl
    · exact ⟨7, true, by simp, rfl⟩
    · exact ⟨3, false, by simp, rfl⟩
  · rw [← Bool.not_eq_true, sat_encoded]
    rintro ⟨v, hv⟩
    have hp := hv [(3, true)] (by simp)
    have hn := hv [(3, false)] (by simp)
    simp at hp hn
    simp [hp] at hn
  · classical
    have hn : [] ∉ SATLang := by
      rintro ⟨φ, he, _⟩
      have hd := congrArg decodeCNF he
      rw [decodeCNF_encodeCNF, show decodeCNF [] = none from rfl] at hd
      contradiction
    simp [satDec, hn]
