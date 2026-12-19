/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.SteinerProblemInPhylogenySatDecPolyManyOneRedSteinerProblemInPhylogeny

/-!
# Tests for the SAT reduction to the Steiner problem in phylogeny
-/

namespace MetaMathlibExt.Complexity.NPComplete.SteinerProblemInPhylogeny

open Cslib.CookLevin

private def satisfiableFormula : CNF :=
  [[(2, true), (5, false)], [(2, false), (5, true)]]

private def contradictoryFormula : CNF := [[(2, true)], [(2, false)]]

private theorem satisfiable_accepted : satDec (encodeCNF satisfiableFormula) = true := by
  classical
  have hs : CNFSat satisfiableFormula := by
    refine ⟨fun _ => true, ?_⟩
    intro c hc
    simp only [satisfiableFormula, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨2, true, by simp, rfl⟩
    · exact ⟨5, true, by simp, rfl⟩
  have hm : encodeCNF satisfiableFormula ∈ SATLang := ⟨_, rfl, hs⟩
  simp [satDec, hm]

private theorem contradictory_rejected : satDec (encodeCNF contradictoryFormula) = false := by
  classical
  have hm : ¬ IsSATEncoded (encodeCNF contradictoryFormula) := by
    rintro ⟨φ, hφ, v, hv⟩
    have he := encodeCNF_injective hφ
    subst φ
    have h₁ := hv [(2, true)] (by simp [contradictoryFormula])
    have h₂ := hv [(2, false)] (by simp [contradictoryFormula])
    simp only [List.mem_singleton, Prod.mk.injEq] at h₁ h₂
    obtain ⟨_, _, ⟨rfl, rfl⟩, h₁⟩ := h₁
    obtain ⟨_, _, ⟨rfl, rfl⟩, h₂⟩ := h₂
    simp_all
  simp [satDec, SATLang, hm]

private theorem undecodable_rejected : satDec [] = false := by
  classical
  have hm : ¬ IsSATEncoded [] := by
    rintro ⟨φ, hφ, _⟩
    have h := decodeCNF_encodeCNF φ
    rw [hφ] at h
    simp [decodeCNF, decodeCNFAux, readUnaryLength] at h
  simp [satDec, SATLang, hm]

private theorem empty_formula_accepted : satDec (encodeCNF []) = true := by
  classical
  have h : encodeCNF [] ∈ SATLang := ⟨[], rfl, fun _ => false, by simp⟩
  simp [satDec, h]

private theorem empty_clause_rejected : satDec (encodeCNF [[]]) = false := by
  classical
  have h : ¬ IsSATEncoded (encodeCNF [[]]) := by
    rintro ⟨φ, he, v, hv⟩
    have hφ := encodeCNF_injective he
    subst φ
    simpa using hv [] (by simp)
  simp [satDec, SATLang, h]

example :
    ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
      steinerProblemInPhylogenyDec (f (encodeCNF satisfiableFormula)) = true ∧
      steinerProblemInPhylogenyDec (f (encodeCNF contradictoryFormula)) = false ∧
      steinerProblemInPhylogenyDec (f (encodeCNF [])) = true ∧
      steinerProblemInPhylogenyDec (f (encodeCNF [[]])) = false ∧
      steinerProblemInPhylogenyDec (f []) = false := by
  obtain ⟨f, hf, hcorrect⟩ := satDec_polyManyOneRed_steinerProblemInPhylogeny
  exact ⟨f, hf, (hcorrect _).symm.trans satisfiable_accepted,
    (hcorrect _).symm.trans contradictory_rejected, (hcorrect _).symm.trans empty_formula_accepted,
    (hcorrect _).symm.trans empty_clause_rejected, (hcorrect _).symm.trans undecodable_rejected⟩

end MetaMathlibExt.Complexity.NPComplete.SteinerProblemInPhylogeny
