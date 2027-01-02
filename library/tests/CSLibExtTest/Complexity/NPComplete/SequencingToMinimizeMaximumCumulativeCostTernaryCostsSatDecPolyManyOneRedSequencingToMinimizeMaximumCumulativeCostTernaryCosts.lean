/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.SequencingToMinimizeMaximumCumulativeCostTernaryCostsSatDecPolyManyOneRedSequencingToMinimizeMaximumCumulativeCostTernaryCosts

/-! # Tests for the reduction to sequencing with ternary costs -/

namespace CSLibExtTest.Complexity.NPComplete.SequencingToMinimizeMaximumCumulativeCostTernaryCosts

open Cslib.CookLevin
open Cslib.Complexity
open MetaMathlibExt.Complexity.NPComplete.SequencingToMinimizeMaximumCumulativeCostTernaryCosts

private def satisfiableFormula : CNF := [[(0, true), (1, false)], [(0, false)]]
private def contradictoryFormula : CNF := [[(0, true)], [(0, false)]]

private theorem sat_encoded (φ : CNF) : satDec (encodeCNF φ) = true ↔ CNFSat φ := by
  classical
  have hsat : encodeCNF φ ∈ SATLang ↔ CNFSat φ := by
    change (∃ ψ : CNF, encodeCNF ψ = encodeCNF φ ∧ CNFSat ψ) ↔ CNFSat φ
    constructor
    · rintro ⟨ψ, h, hs⟩
      rwa [encodeCNF_injective h] at hs
    · exact fun h => ⟨φ, rfl, h⟩
  by_cases h : encodeCNF φ ∈ SATLang
  · simp [satDec, h, hsat.mp h]
  · have hneg : ¬CNFSat φ := fun hp => h (hsat.mpr hp)
    simp [satDec, h, hneg]

private theorem sat_example : CNFSat satisfiableFormula := by
  refine ⟨fun _ => false, ?_⟩
  intro C hC
  simp only [satisfiableFormula, List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl
  · exact ⟨1, false, by simp, rfl⟩
  · exact ⟨0, false, by simp, rfl⟩

private theorem unsat_example : ¬CNFSat contradictoryFormula := by
  rintro ⟨v, hv⟩
  have h₁ := hv [(0, true)] (by simp [contradictoryFormula])
  have h₂ := hv [(0, false)] (by simp [contradictoryFormula])
  simp only [List.mem_singleton, Prod.mk.injEq] at h₁ h₂
  obtain ⟨a, b, ⟨rfl, rfl⟩, htrue⟩ := h₁
  obtain ⟨a, b, ⟨rfl, rfl⟩, hfalse⟩ := h₂
  simp [htrue] at hfalse

example : ∃ reduce : List Bool → List Bool, IsPolyTime reduce ∧
    sequencingToMinimizeMaximumCumulativeCostTernaryCostsDec
      (reduce (encodeCNF satisfiableFormula)) = true ∧
    sequencingToMinimizeMaximumCumulativeCostTernaryCostsDec
      (reduce (encodeCNF contradictoryFormula)) = false ∧
    sequencingToMinimizeMaximumCumulativeCostTernaryCostsDec (reduce (encodeCNF [])) = true ∧
    sequencingToMinimizeMaximumCumulativeCostTernaryCostsDec (reduce [true]) = false := by
  obtain ⟨reduce, hpoly, hreduce⟩ :=
    satDec_polyManyOneRed_sequencingToMinimizeMaximumCumulativeCostTernaryCosts
  refine ⟨reduce, hpoly, ?_, ?_, ?_, ?_⟩
  · rw [← hreduce]
    exact (sat_encoded _).mpr sat_example
  · rw [← hreduce]
    exact Bool.eq_false_iff.mpr fun h => unsat_example ((sat_encoded _).mp h)
  · rw [← hreduce, sat_encoded]
    exact ⟨fun _ => false, by simp⟩
  · rw [← hreduce]
    classical
    have h : [true] ∉ SATLang := by
      rintro ⟨φ, h, _⟩
      have hd := congrArg decodeCNF h
      rw [decodeCNF_encodeCNF] at hd
      have hn : decodeCNF [true] = none := by decide
      rw [hn] at hd
      cases hd
    simp [satDec, h]

end CSLibExtTest.Complexity.NPComplete.SequencingToMinimizeMaximumCumulativeCostTernaryCosts
