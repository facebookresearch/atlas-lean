/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Complexity.NPComplete.MaximumRootedTripletsConsistencySatDecPolyManyOneRedMaximumRootedTripletsConsistency

/-!
# Tests for the SAT reduction to maximum rooted triplets consistency

Checks a feasible instance, an infeasible instance whose two triplets conflict, a malformed
instance and an undecodable input. A corollary of the reduction distinguishes satisfiable and
unsatisfiable CNF encodings and malformed SAT input.

Source:
J. Jansson, "On the complexity of inferring rooted evolutionary trees", Electronic Notes in
Discrete Mathematics 7 (2001), 50-53, doi:10.1016/S1571-0653(04)00222-7.
-/

namespace CSLibExtTest.Complexity.NPComplete.MaximumRootedTripletsConsistencySatDecPolyManyOneRedMaximumRootedTripletsConsistency

open MetaMathlibExt.Complexity.NPComplete.MaximumRootedTripletsConsistency
open MetaMathlibExt.BitstringEncoding Cslib.Bioinformatics.Phylogenetics.Splits
open Cslib.CookLevin

/-- Three species and the single triplet `01|2`, which the tree `((0,1),2)` displays. -/
private def positive : MaximumRootedTripletsConsistencyInstance := (3, [(0, 1, 2)], 1)

private theorem positive_wellFormed : WellFormed positive := by
  simp [WellFormed, positive]

private theorem positive_feasible : MaximumRootedTripletsConsistencyFeasible positive := by
  refine ⟨{{0, 1, 2}, {0, 1}, {0}, {1}, {2}}, ?_, [(0, 1, 2)], List.Sublist.refl _, le_rfl, ?_⟩
  · refine ⟨by decide, by decide, by decide, by decide⟩
  · intro t ht
    simp only [List.mem_singleton] at ht
    subst ht
    exact ⟨{0, 1}, by decide, by decide, by decide, by decide⟩

private theorem positive_accepted :
    maximumRootedTripletsConsistencyDec (bitEncode positive) = true := by
  classical
  simp [maximumRootedTripletsConsistencyDec, positive_wellFormed, positive_feasible]

/-- The triplets `01|2` and `02|1` cannot both be displayed, so `K = 2` is out of reach. -/
private def negative : MaximumRootedTripletsConsistencyInstance :=
  (3, [(0, 1, 2), (0, 2, 1)], 2)

private theorem negative_infeasible : ¬ MaximumRootedTripletsConsistencyFeasible negative := by
  rintro ⟨H, hH, R, hR, hlen, hdisp⟩
  have hReq : R = [(0, 1, 2), (0, 2, 1)] := hR.eq_of_length_le hlen
  subst hReq
  obtain ⟨C, hC, h0C, h1C, h2C⟩ := hdisp (0, 1, 2) (by simp)
  obtain ⟨D, hD, h0D, h2D, h1D⟩ := hdisp (0, 2, 1) (by simp)
  rcases hH.2.2.2 C hC D hD with hCD | hDC | hdis
  · exact h1D (hCD h1C)
  · exact h2C (hDC h2D)
  · exact Finset.disjoint_left.mp hdis h0C h0D

private theorem negative_rejected :
    maximumRootedTripletsConsistencyDec (bitEncode negative) = false := by
  classical
  simp [maximumRootedTripletsConsistencyDec, negative_infeasible]

/-- The triplet `10|2` is listed with `a > b`, so the instance is malformed. -/
private theorem unordered_rejected : maximumRootedTripletsConsistencyDec
    (bitEncode ((3, [(1, 0, 2)], 0) : MaximumRootedTripletsConsistencyInstance)) = false := by
  classical
  simp [maximumRootedTripletsConsistencyDec, WellFormed]

/-- There is no rooted tree with an empty leaf set. -/
private theorem no_species_rejected : maximumRootedTripletsConsistencyDec
    (bitEncode ((0, [], 0) : MaximumRootedTripletsConsistencyInstance)) = false := by
  classical
  simp [maximumRootedTripletsConsistencyDec, WellFormed]

private theorem undecodable_rejected : maximumRootedTripletsConsistencyDec [] = false := rfl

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

/-- The reduction maps a satisfiable formula to a yes-instance, and an unsatisfiable formula and
malformed SAT input to no-instances. -/
private theorem reduction_distinguishes_inputs :
    ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
      maximumRootedTripletsConsistencyDec (f (encodeCNF satFormula)) = true ∧
      maximumRootedTripletsConsistencyDec (f (encodeCNF unsatFormula)) = false ∧
      maximumRootedTripletsConsistencyDec (f []) = false := by
  obtain ⟨f, hf, hcorrect⟩ := satDec_polyManyOneRed_maximumRootedTripletsConsistency
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← hcorrect]
    exact sat_encoded_accepted
  · rw [← hcorrect]
    exact unsat_encoded_rejected
  · rw [← hcorrect]
    exact sat_undecodable_rejected

/-- Composing with the reduction carries any problem that reduces to SAT over to this one. -/
example {L : MetaMathlibExt.ComplexityTheory.DecisionProblem}
    (h : Cslib.Complexity.PolyManyOneRed L satDec) :
    Cslib.Complexity.PolyManyOneRed L maximumRootedTripletsConsistencyDec :=
  h.trans satDec_polyManyOneRed_maximumRootedTripletsConsistency

end CSLibExtTest.Complexity.NPComplete.MaximumRootedTripletsConsistencySatDecPolyManyOneRedMaximumRootedTripletsConsistency
