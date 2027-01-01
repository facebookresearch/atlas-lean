/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.OptimalBlocksWorldPlanningHardness
import CSLibExt.Complexity.NPComplete.OptimalBlocksWorldPlanningOptimalBlocksWorldPlanningMemNP
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# Tests for the reduction from SAT to optimal blocks-world planning
-/

namespace CSLibExtTest.Complexity.NPComplete.OptimalBlocksWorldPlanningHardness

open MetaMathlibExt.BitstringEncoding Cslib.CookLevin
open Cslib.Complexity.Karp hiding satDec_of_decodeCNF_eq_none
open Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.OptimalBlocksWorldPlanning

example : Cslib.Complexity.PolyManyOneRed satDec optimalBlocksWorldPlanningDec :=
  satDec_polyManyOneRed_optimalBlocksWorldPlanning

-- Two vertices joined by an edge give 18 blocks; block `(t, u, v)` has the number `6t + 3u + v`.
private abbrev initial : List ℕ := [2, 3, 0, 5, 6, 0, 0, 0, 15, 0, 0, 18, 7, 10, 1, 8, 11, 4]
private abbrev goal : List ℕ := [0, 0, 15, 0, 0, 18, 8, 9, 0, 11, 12, 0, 0, 2, 7, 4, 0, 10]

private theorem target_edge (k : ℕ) : target 2 [(0, 1)] k = (initial, goal, 18 + k) := by
  rw [target, show (triples 2).map (initialEntry 2) = initial by decide,
    show (triples 2).map (goalEntry [(0, 1)] 2) = goal by decide]

-- One vertex covers the edge: with one block that moves twice there is a plan.
example : optimalBlocksWorldPlanningDec
    (bitEncode ((initial, goal, 19) : OptimalBlocksWorldPlanningInstance)) = true := by
  rw [← target_edge 1, target_correct (by decide)]
  exact ⟨{0}, le_rfl, by decide⟩

-- Without such a block there is none, although 18 moves are enough to move every block once.
example : optimalBlocksWorldPlanningDec
    (bitEncode ((initial, goal, 18) : OptimalBlocksWorldPlanningInstance)) = false := by
  rw [← target_edge 0, Bool.eq_false_iff, ne_eq, target_correct (by decide)]
  rintro ⟨S, hS, hc⟩
  have h := hc 0 1 (by decide)
  simp [Finset.card_eq_zero.mp (Nat.le_zero.mp hS)] at h

-- One map from VERTEX COVER handles a graph without vertices, a cover with more vertices than the
-- graph, a missing and a superfluous edge bit, and a string that does not encode a graph.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    optimalBlocksWorldPlanningDec (f (encodeKG 0 0 [])) = true ∧
    optimalBlocksWorldPlanningDec (f (encodeKG 2 1 [])) = false ∧
    optimalBlocksWorldPlanningDec (f (encodeKG 1 2 [])) = false ∧
    optimalBlocksWorldPlanningDec (f (encodeKG 0 1 [false])) = false ∧
    optimalBlocksWorldPlanningDec (f [true, false, true]) = false := by
  obtain ⟨f, hf, h⟩ := vertexCoverDec_polyManyOneRed
  refine ⟨f, hf, ?_⟩
  simp only [← h, Bool.eq_false_iff, ne_eq, vertexCoverDec_eq_true_iff (le_refl _)]
  refine ⟨⟨rfl, le_rfl, ∅, by simp, by simp⟩, fun h => absurd h.2.1 (by decide),
    fun h => absurd h.1 (by decide), fun h => absurd h.1 (by decide), ?_⟩
  rw [vertexCoverDec, kgDec_of_decodeKG_eq_none (by decide)]
  exact Bool.false_ne_true

-- One map from SAT handles the empty conjunction, an empty clause and a string that encodes no
-- formula.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    optimalBlocksWorldPlanningDec (f (encodeCNF [])) = true ∧
    optimalBlocksWorldPlanningDec (f (encodeCNF [[]])) = false ∧
    optimalBlocksWorldPlanningDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_optimalBlocksWorldPlanning
  refine ⟨f, hf, ?_⟩
  rw [← h, ← h, ← h, satDec_encodeCNF, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
  refine ⟨⟨fun _ => false, by simp⟩, ?_, satDec_of_decodeCNF_eq_none rfl⟩
  rintro ⟨v, hv⟩
  simpa using hv [] (by simp)

-- With membership in NP the problem is NP-complete.
example : Cslib.Complexity.NPComplete optimalBlocksWorldPlanningDec :=
  ⟨optimalBlocksWorldPlanning_mem_NP, .of_polyManyOneRed
    Cslib.Complexity.CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_optimalBlocksWorldPlanning⟩

#print axioms satDec_polyManyOneRed_optimalBlocksWorldPlanning

end CSLibExtTest.Complexity.NPComplete.OptimalBlocksWorldPlanningHardness
