/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ShortestTotalPathLengthSpanningTreeDefs
import Mathlib.Algebra.BigOperators.Fin

namespace MetaMathlibExt.Complexity.NPComplete.ShortestTotalPathLengthSpanningTree

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : ShortestTotalPathLengthSpanningTreeInstance) :
    shortestTotalPathLengthSpanningTreeDec (bitEncode i) = true ↔
      WellFormed i ∧ ShortestTotalPathLengthSpanningTreeFeasible i := by
  simp [shortestTotalPathLengthSpanningTreeDec, bitDecode_bitEncode]

/-- The single edge `0 - 1` is a tree. -/
private theorem edge_isTree : (Graph (2, [(0, 1)], 1)).IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  have hadj : (Graph (2, [(0, 1)], 1)).Adj 0 1 := by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have hset : (Graph (2, [(0, 1)], 1)).edgeSet = {s(0, 1)} := by
    ext e
    induction e using Sym2.ind with
    | _ a b => fin_cases a <;> fin_cases b <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  refine ⟨⟨fun u v => ?_⟩, ?_⟩
  · fin_cases u <;> fin_cases v
    · rfl
    · exact hadj.reachable
    · exact hadj.symm.reachable
    · rfl
  · rw [hset]
    simp

/-- Each unordered pair is counted once: the single edge has total path length one. -/
private theorem edge_totalPathLength : totalPathLength (Graph (2, [(0, 1)], 1)) = 1 := by
  have hadj : (Graph (2, [(0, 1)], 1)).Adj 0 1 := by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have h0 : (Finset.univ.filter fun v : Fin 2 => 0 < v) = {1} := by decide
  have h1 : (Finset.univ.filter fun v : Fin 2 => 1 < v) = ∅ := by decide
  simp only [totalPathLength, Fin.sum_univ_two, h0, h1, Finset.sum_singleton,
    Finset.sum_empty, add_zero]
  exact SimpleGraph.dist_eq_one_iff_adj.mpr hadj

/-- The single edge `0 - 1` with bound one. -/
private abbrev yes : ShortestTotalPathLengthSpanningTreeInstance := (2, [(0, 1)], 1)

/-- The single-edge instance is well formed. -/
private theorem yes_wellFormed : WellFormed yes := by unfold WellFormed; decide

/-- The edge is its own spanning tree, of total path length one. -/
private theorem yes_feasible : ShortestTotalPathLengthSpanningTreeFeasible yes :=
  ⟨Graph yes, le_rfl, edge_isTree, edge_totalPathLength.le⟩

/-- The single-edge instance is accepted. -/
example : shortestTotalPathLengthSpanningTreeDec (bitEncode yes) = true := by
  simp [shortestTotalPathLengthSpanningTreeDec, bitDecode_bitEncode, yes_wellFormed, yes_feasible]

/-- Two vertices and no edge, with bound one. -/
private abbrev no : ShortestTotalPathLengthSpanningTreeInstance := (2, [], 1)

/-- The edgeless two-vertex instance is well formed. -/
private theorem no_wellFormed : WellFormed no := by unfold WellFormed; decide

/-- A disconnected graph has no spanning tree. -/
private theorem no_not_feasible : ¬ ShortestTotalPathLengthSpanningTreeFeasible no := by
  rintro ⟨T, hle, ht, -⟩
  obtain ⟨p⟩ := ht.1.preconnected 0 1
  cases p with
  | cons h _ => simpa [Graph, Cslib.Complexity.Karp.edgeGraph] using hle h

/-- The edgeless instance is rejected although it is well formed. -/
example : shortestTotalPathLengthSpanningTreeDec (bitEncode no) = false := by
  simp [shortestTotalPathLengthSpanningTreeDec, bitDecode_bitEncode, no_not_feasible]

/-- The one-vertex graph is its own spanning tree, of total path length zero. -/
private theorem point_feasible : ShortestTotalPathLengthSpanningTreeFeasible (1, [], 0) :=
  ⟨⊥, bot_le, ⟨⟨fun u v => by rw [Subsingleton.elim u v]⟩, SimpleGraph.isAcyclic_bot⟩,
    by simp [totalPathLength]⟩

/-- The bound zero is malformed, although the one-vertex instance is feasible. -/
example : ShortestTotalPathLengthSpanningTreeFeasible (1, [], 0) ∧ ¬ WellFormed (1, [], 0) :=
  ⟨point_feasible, by unfold WellFormed; decide⟩

/-- Malformed: an edge listed in both directions. -/
example : ¬ WellFormed (2, [(0, 1), (1, 0)], 1) := by unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : shortestTotalPathLengthSpanningTreeDec [true] = false := by
  have h : bitDecode (α := ShortestTotalPathLengthSpanningTreeInstance) [true] = none := rfl
  simp [shortestTotalPathLengthSpanningTreeDec, h]

end MetaMathlibExt.Complexity.NPComplete.ShortestTotalPathLengthSpanningTree
