/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ConjunctiveQueryFoldabilitySatDecPolyManyOneRedConjunctiveQueryFoldability

/-!
# Tests for the SAT reduction to conjunctive query foldability

A corollary of the reduction distinguishes satisfiable and unsatisfiable CNF encodings and
malformed SAT input.

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [SR30] CONJUNCTIVE QUERY
FOLDABILITY, p. 233 (not read; unverified);
A. K. Chandra and P. M. Merlin, "Optimal implementation of conjunctive queries in relational
data bases", Proceedings of the 9th Annual ACM Symposium on Theory of Computing (STOC 1977),
77-90, doi:10.1145/800105.803397 (not read; unverified).
-/

namespace CSLibExtTest.Complexity.NPComplete.ConjunctiveQueryFoldabilitySatDecPolyManyOneRedConjunctiveQueryFoldability

open MetaMathlibExt.Complexity.NPComplete.ConjunctiveQueryFoldability
open Cslib.CookLevin

private def satFormula : CNF := [[(3, true), (4, false)], [(3, false), (4, true)]]

private def unsatFormula : CNF := [[(3, true)], [(3, false)]]

private theorem satFormula_satisfiable : CNFSat satFormula := by
  refine ⟨fun _ => true, ?_⟩
  intro c hc
  simp only [satFormula, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨3, true, by simp, rfl⟩
  · exact ⟨4, true, by simp, rfl⟩

private theorem unsatFormula_unsatisfiable : ¬ CNFSat unsatFormula := by
  rintro ⟨v, hv⟩
  have ht := hv [(3, true)] (by simp [unsatFormula])
  have hf := hv [(3, false)] (by simp [unsatFormula])
  simp only [List.mem_singleton, Prod.mk.injEq] at ht hf
  obtain ⟨_, _, ⟨rfl, rfl⟩, ht⟩ := ht
  obtain ⟨_, _, ⟨rfl, rfl⟩, hf⟩ := hf
  simp_all

private theorem sat_encoded_accepted : satDec (encodeCNF satFormula) = true := by
  classical
  have hx : encodeCNF satFormula ∈ SATLang := ⟨satFormula, rfl, satFormula_satisfiable⟩
  simp only [satDec, ite_eq_left hx]

private theorem unsat_encoded_rejected : satDec (encodeCNF unsatFormula) = false := by
  classical
  have hnot : ¬ IsSATEncoded (encodeCNF unsatFormula) := by
    rintro ⟨φ, he, hφ⟩
    exact unsatFormula_unsatisfiable (encodeCNF_injective he ▸ hφ)
  simp [satDec, SATLang, hnot]

private theorem sat_undecodable_rejected : satDec [] = false := by
  classical
  have hnot : ¬ IsSATEncoded [] := by
    rintro ⟨φ, he, _⟩
    have hd := decodeCNF_encodeCNF φ
    rw [he] at hd
    simp [decodeCNF, decodeCNFAux, readUnaryLength] at hd
  simp [satDec, SATLang, hnot]

private theorem reduction_distinguishes_inputs :
    ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
      conjunctiveQueryFoldabilityDec (f (encodeCNF satFormula)) = true ∧
      conjunctiveQueryFoldabilityDec (f (encodeCNF unsatFormula)) = false ∧
      conjunctiveQueryFoldabilityDec (f []) = false := by
  obtain ⟨f, hf, hcorrect⟩ := satDec_polyManyOneRed_conjunctiveQueryFoldability
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← hcorrect]
    exact sat_encoded_accepted
  · rw [← hcorrect]
    exact unsat_encoded_rejected
  · rw [← hcorrect]
    exact sat_undecodable_rejected

end CSLibExtTest.Complexity.NPComplete.ConjunctiveQueryFoldabilitySatDecPolyManyOneRedConjunctiveQueryFoldability
