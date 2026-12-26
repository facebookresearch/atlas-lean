/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MatchingWithConflictPairsDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.MatchingWithConflictPairs

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : MatchingWithConflictPairsInstance) :
    matchingWithConflictPairsDec (bitEncode i) = true ↔ WellFormed i ∧ MatchingWithConflictPairsFeasible i := by
  simp [matchingWithConflictPairsDec, bitDecode_bitEncode]

/-- The edge `0 - 1` with no conflict pair, asking for one edge. -/
private abbrev one : MatchingWithConflictPairsInstance := (2, [(0, 1)], [], 1)

/-- The disjoint edges `0 - 1` and `2 - 3` in conflict, asking for two edges. -/
private abbrev clash : MatchingWithConflictPairsInstance :=
  (4, [(0, 1), (2, 3)], [((0, 1), (2, 3))], 2)

/-- The single-edge subgraph of an edge is a matching with one edge. -/
private theorem edge_matching {i : MatchingWithConflictPairsInstance} {a b : Fin i.1}
    (h : (Graph i).Adj a b) :
    ((Graph i).subgraphOfAdj h).IsMatching ∧ ((Graph i).subgraphOfAdj h).edgeSet.ncard = 1 :=
  ⟨SimpleGraph.Subgraph.IsMatching.subgraphOfAdj h, by
    rw [SimpleGraph.edgeSet_subgraphOfAdj, Set.ncard_singleton]⟩

/-- The single edge is a matching with one edge and no conflict. -/
private theorem one_feasible : MatchingWithConflictPairsFeasible one := by
  have h : (Graph one).Adj 0 1 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  exact ⟨_, (edge_matching h).1, (edge_matching h).2.ge, fun c hc => by simp at hc⟩

/-- A matching with two edges of `clash` uses both edges, which conflict. -/
private theorem clash_not_feasible : ¬ MatchingWithConflictPairsFeasible clash := by
  rintro ⟨M, -, hcard, hconf⟩
  have hsub : M.edgeSet ⊆ {s(0, 1), s(2, 3)} := by
    intro e he
    induction e using Sym2.ind with
    | mk a b =>
      have hab : (Graph clash).Adj a b := M.adj_sub he
      revert hab
      fin_cases a <;> fin_cases b <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph, Sym2.eq_swap]
  have hpair : ({s(0, 1), s(2, 3)} : Set (Sym2 (Fin clash.1))).ncard = 2 :=
    Set.ncard_pair (by decide)
  have heq := Set.eq_of_subset_of_ncard_le hsub (by change 2 ≤ _ at hcard; omega)
    (Set.toFinite _)
  apply hconf ((0, 1), (2, 3)) (by simp)
  rw [heq]
  exact ⟨⟨s(0, 1), by simp, rfl⟩, ⟨s(2, 3), by simp, rfl⟩⟩

/-- The decision problem accepts the single edge. -/
example : matchingWithConflictPairsDec (bitEncode one) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, one_feasible⟩

/-- It rejects two disjoint edges in conflict when both are needed, a well-formed instance. -/
example : WellFormed clash ∧ matchingWithConflictPairsDec (bitEncode clash) = false :=
  ⟨by unfold WellFormed; decide, by
    simp [matchingWithConflictPairsDec, bitDecode_bitEncode, clash_not_feasible]⟩

/-- It rejects a malformed feasible instance: a conflict pair names the unlisted edge `5 - 6`,
which no matching uses, and only the requirement that conflicts name listed edges rejects it. -/
example : MatchingWithConflictPairsFeasible
      ((2, [(0, 1)], [((0, 1), (5, 6))], 1) : MatchingWithConflictPairsInstance) ∧
    matchingWithConflictPairsDec
      (bitEncode ((2, [(0, 1)], [((0, 1), (5, 6))], 1) : MatchingWithConflictPairsInstance)) =
        false := by
  have hw : ¬ WellFormed ((2, [(0, 1)], [((0, 1), (5, 6))], 1) :
      MatchingWithConflictPairsInstance) := by
    unfold WellFormed; decide
  have h : (Graph ((2, [(0, 1)], [((0, 1), (5, 6))], 1) : MatchingWithConflictPairsInstance)).Adj
      0 1 := by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  refine ⟨⟨_, (edge_matching h).1, (edge_matching h).2.ge, fun c hc => ?_⟩, by
    simp [matchingWithConflictPairsDec, bitDecode_bitEncode, hw]⟩
  simp only [List.mem_singleton] at hc
  subst hc
  rintro ⟨-, e, he, hmap⟩
  rw [SimpleGraph.edgeSet_subgraphOfAdj, Set.mem_singleton_iff] at he
  subst he
  simp at hmap

/-- Malformed: a conflict pair repeats one edge. -/
example :
    ¬ WellFormed ((2, [(0, 1)], [((0, 1), (0, 1))], 1) : MatchingWithConflictPairsInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : matchingWithConflictPairsDec [true] = false := by
  have h : bitDecode (α := MatchingWithConflictPairsInstance) [true] = none := rfl
  simp [matchingWithConflictPairsDec, h]

end MetaMathlibExt.Complexity.NPComplete.MatchingWithConflictPairs
