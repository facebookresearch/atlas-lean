/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ConnectedDominatingSetBipartiteSatDecPolyManyOneRedConnectedDominatingSetBipartite
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import Mathlib.Tactic.FinCases

/-!
# Tests for the SAT reduction to connected domination on bipartite graphs

Checks an accepted path instance, a well-formed instance without a small connected dominating
set, a zero bound and undecodable input. Corollaries of the reduction distinguish satisfiable and
unsatisfiable CNF encodings and malformed SAT input, and give NP-hardness.
-/

namespace CSLibExtTest.Complexity.NPComplete.ConnectedDominatingSetBipartiteSatDecPolyManyOneRedConnectedDominatingSetBipartite

open MetaMathlibExt.Complexity.NPComplete.ConnectedDominatingSetBipartite
open MetaMathlibExt.Complexity.NPComplete.ConnectedDominatingSet
  (ConnectedDominatingSetInstance Graph ConnectedDominatingSetFeasible)
open MetaMathlibExt.BitstringEncoding Cslib.CookLevin

/-- The path `0 - 1 - 2` with bound `1`. -/
private abbrev path : ConnectedDominatingSetInstance := (3, [(0, 1), (1, 2)], 1)

private theorem path_adj (u v : Fin 3) : (Graph path).Adj u v ↔
    (u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0) ∨ (u.val = 1 ∧ v.val = 2) ∨
      (u.val = 2 ∧ v.val = 1) := by
  fin_cases u <;> fin_cases v <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph, path]

private theorem path_wellFormed : WellFormed path := by
  refine ⟨⟨by decide, by decide⟩, ⟨SimpleGraph.Coloring.mk
    (fun v => ⟨v.val % 2, Nat.mod_lt _ (by norm_num)⟩) ?_⟩, by decide, by decide⟩
  intro u v h
  rw [path_adj] at h
  fin_cases u <;> fin_cases v <;> simp_all

private theorem path_feasible : ConnectedDominatingSetFeasible path := by
  refine ⟨{1}, by simp [path], fun v => ?_, ?_⟩
  · fin_cases v <;> simp [path_adj]
  · have : Nonempty ↥(↑({1} : Finset (Fin 3)) : Set (Fin 3)) := ⟨⟨1, by simp⟩⟩
    refine ⟨fun u v => ?_⟩
    obtain ⟨u, hu⟩ := u
    obtain ⟨v, hv⟩ := v
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hu hv
    subst hu hv
    rfl

private theorem path_accepted :
    connectedDominatingSetBipartiteDec (bitEncode path) = true := by
  classical
  simp [connectedDominatingSetBipartiteDec, path_wellFormed, path_feasible]

/-- Two isolated vertices with bound `1`: both vertices must be chosen. -/
private abbrev pair : ConnectedDominatingSetInstance := (2, [], 1)

private theorem pair_wellFormed : WellFormed pair := by
  refine ⟨⟨by decide, by decide⟩, ⟨SimpleGraph.Coloring.mk (fun _ => 0) ?_⟩, by decide, by decide⟩
  intro u v h
  simp [Graph, Cslib.Complexity.Karp.edgeGraph, pair, SimpleGraph.fromRel_adj] at h

private theorem pair_infeasible : ¬ ConnectedDominatingSetFeasible pair := by
  rintro ⟨S, hS, hdom, -⟩
  have hadj (u v : Fin 2) : ¬ (Graph pair).Adj u v := by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph, pair, SimpleGraph.fromRel_adj]
  have h0 : (0 : Fin 2) ∈ S := (hdom 0).resolve_right fun ⟨u, _, h⟩ => hadj u 0 h
  have h1 : (1 : Fin 2) ∈ S := (hdom 1).resolve_right fun ⟨u, _, h⟩ => hadj u 1 h
  have hsub : ({0, 1} : Finset (Fin 2)) ⊆ S := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact h0
    · rw [Finset.mem_singleton] at hx
      exact hx ▸ h1
  have hc := Finset.card_le_card hsub
  rw [Finset.card_pair (by decide)] at hc
  change S.card ≤ 1 at hS
  omega

private theorem pair_rejected :
    connectedDominatingSetBipartiteDec (bitEncode pair) = false := by
  classical
  simp [connectedDominatingSetBipartiteDec, pair_infeasible]

private theorem zero_bound_rejected : connectedDominatingSetBipartiteDec
    (bitEncode ((1, [], 0) : ConnectedDominatingSetInstance)) = false := by
  classical
  simp [connectedDominatingSetBipartiteDec, WellFormed]

private theorem undecodable_rejected : connectedDominatingSetBipartiteDec [] = false := rfl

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
      connectedDominatingSetBipartiteDec (f (encodeCNF satFormula)) = true ∧
      connectedDominatingSetBipartiteDec (f (encodeCNF unsatFormula)) = false ∧
      connectedDominatingSetBipartiteDec (f []) = false := by
  obtain ⟨f, hf, hcorrect⟩ := satDec_polyManyOneRed_connectedDominatingSetBipartite
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← hcorrect]
    exact sat_encoded_accepted
  · rw [← hcorrect]
    exact unsat_encoded_rejected
  · rw [← hcorrect]
    exact sat_undecodable_rejected

/-- CONNECTED DOMINATING SET on bipartite graphs is NP-hard. -/
private theorem connectedDominatingSetBipartiteDec_npHard :
    Cslib.Complexity.NPHard connectedDominatingSetBipartiteDec :=
  Cslib.Complexity.NPHard.of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_connectedDominatingSetBipartite

end CSLibExtTest.Complexity.NPComplete.ConnectedDominatingSetBipartiteSatDecPolyManyOneRedConnectedDominatingSetBipartite
