/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.UnitFlowShopTransportationDelaysReleaseTimesHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-!
# Tests for the SAT reduction to `F2|p_ij=1;t_i;r_i|∑ C_i`

Checks the exported reduction theorem against satisfiable, unsatisfiable, and malformed SAT inputs,
and verifies the implied NP-hardness of `unitFlowShopTransportationDelaysReleaseTimesDec`.
-/

namespace CSLibExtTest.Complexity.NPComplete.UnitFlowShopTransportationDelaysReleaseTimesHardness

open MetaMathlibExt.Complexity.NPComplete.UnitFlowShopTransportationDelaysReleaseTimes
open Cslib.CookLevin

private def satFormula : CNF := [[(0, true), (1, false)], [(0, false), (1, true)]]

private def unsatFormula : CNF := [[(0, true)], [(0, false)]]

private theorem satFormula_sat : CNFSat satFormula := by
  refine ⟨fun _ => true, fun c hc => ?_⟩
  simp only [satFormula, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨0, true, by simp, rfl⟩
  · exact ⟨1, true, by simp, rfl⟩

private theorem unsatFormula_unsat : ¬ CNFSat unsatFormula := by
  rintro ⟨v, hv⟩
  obtain ⟨_, _, h1, ht⟩ := hv [(0, true)] (by simp [unsatFormula])
  obtain ⟨_, _, h2, hf⟩ := hv [(0, false)] (by simp [unsatFormula])
  simp only [List.mem_singleton, Prod.mk.injEq] at h1 h2
  rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨rfl, rfl⟩
  simp_all

example : Cslib.Complexity.NPHard unitFlowShopTransportationDelaysReleaseTimesDec :=
  Cslib.Complexity.NPHard.of_polyManyOneRed
    Cslib.Complexity.CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_unitFlowShopTransportationDelaysReleaseTimes

example :
    ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
      unitFlowShopTransportationDelaysReleaseTimesDec (f (encodeCNF satFormula)) = true ∧
      unitFlowShopTransportationDelaysReleaseTimesDec (f (encodeCNF unsatFormula)) = false ∧
      unitFlowShopTransportationDelaysReleaseTimesDec (f []) = false := by
  classical
  obtain ⟨f, hf, hred⟩ := satDec_polyManyOneRed_unitFlowShopTransportationDelaysReleaseTimes
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← hred]
    have hx : encodeCNF satFormula ∈ SATLang := ⟨satFormula, rfl, satFormula_sat⟩
    simp only [satDec, ite_eq_left hx]
  · rw [← hred]
    have hnot : ¬ IsSATEncoded (encodeCNF unsatFormula) := by
      rintro ⟨φ, he, hφ⟩
      exact unsatFormula_unsat (encodeCNF_injective he ▸ hφ)
    simp [satDec, SATLang, hnot]
  · rw [← hred]
    have hnot : ¬ IsSATEncoded [] := by
      rintro ⟨φ, he, _⟩
      have hd := decodeCNF_encodeCNF φ
      rw [he] at hd
      simp [decodeCNF, decodeCNFAux, readUnaryLength] at hd
    simp [satDec, SATLang, hnot]

end CSLibExtTest.Complexity.NPComplete.UnitFlowShopTransportationDelaysReleaseTimesHardness
