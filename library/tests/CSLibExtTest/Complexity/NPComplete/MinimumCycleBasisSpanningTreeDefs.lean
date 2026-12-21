/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MinimumCycleBasisSpanningTreeDefs
import Mathlib.Algebra.BigOperators.Fin

namespace MetaMathlibExt.Complexity.NPComplete.MinimumCycleBasisSpanningTree

open ShortestTotalPathLengthSpanningTree (ShortestTotalPathLengthSpanningTreeInstance Graph
  WellFormed)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : ShortestTotalPathLengthSpanningTreeInstance) :
    minimumCycleBasisSpanningTreeDec (bitEncode i) = true ↔
      WellFormed i ∧ MinimumCycleBasisSpanningTreeFeasible i := by
  simp [minimumCycleBasisSpanningTreeDec, bitDecode_bitEncode]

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

/-- With the edgeless `T`, the edge `0 - 1` is a non-tree edge whose term is `T.dist 0 1 + 1`,
and `T.dist` is `0` between vertices `T` does not connect. -/
example : fundamentalCycleLength (Graph (2, [(0, 1)], 1)) ⊥ = 1 := by
  classical
  have hd : (⊥ : SimpleGraph (Fin 2)).dist 0 1 = 0 :=
    SimpleGraph.dist_eq_zero_of_not_reachable (by simp [SimpleGraph.reachable_bot])
  unfold fundamentalCycleLength
  rw [Fin.sum_univ_two, Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [Graph, Cslib.Complexity.Karp.edgeGraph, hd]

/-- The single edge `0 - 1` with bound one. -/
private abbrev yes : ShortestTotalPathLengthSpanningTreeInstance := (2, [(0, 1)], 1)

/-- The single-edge instance is well formed. -/
private theorem yes_wellFormed : WellFormed yes := by unfold WellFormed; decide

open Classical in
/-- Taking the edge as its tree leaves no non-tree edge, so the cycle basis is empty. -/
private theorem yes_feasible : MinimumCycleBasisSpanningTreeFeasible yes := by
  refine ⟨Graph yes, le_rfl, edge_isTree, ?_⟩
  rw [show fundamentalCycleLength (Graph yes) (Graph yes) = 0 from
    Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v hv =>
      absurd (Finset.mem_filter.mp hv).2.2.1 (Finset.mem_filter.mp hv).2.2.2]
  exact Nat.zero_le _

/-- The single-edge instance is accepted. -/
example : minimumCycleBasisSpanningTreeDec (bitEncode yes) = true := by
  simp [minimumCycleBasisSpanningTreeDec, bitDecode_bitEncode, yes_wellFormed, yes_feasible]

/-- Two vertices and no edge, with bound one. -/
private abbrev no : ShortestTotalPathLengthSpanningTreeInstance := (2, [], 1)

/-- The edgeless two-vertex instance is well formed. -/
private theorem no_wellFormed : WellFormed no := by unfold WellFormed; decide

/-- A disconnected graph has no spanning tree. -/
private theorem no_not_feasible : ¬ MinimumCycleBasisSpanningTreeFeasible no := by
  rintro ⟨T, hle, ht, -⟩
  obtain ⟨p⟩ := ht.1.preconnected 0 1
  cases p with
  | cons h _ => simpa [Graph, Cslib.Complexity.Karp.edgeGraph] using hle h

/-- The edgeless instance is rejected although it is well formed. -/
example : minimumCycleBasisSpanningTreeDec (bitEncode no) = false := by
  simp [minimumCycleBasisSpanningTreeDec, bitDecode_bitEncode, no_not_feasible]

/-- The one-vertex graph is its own spanning tree. -/
private theorem point_feasible : MinimumCycleBasisSpanningTreeFeasible (1, [], 0) :=
  ⟨⊥, bot_le, ⟨⟨fun u v => by rw [Subsingleton.elim u v]⟩, SimpleGraph.isAcyclic_bot⟩,
    by simp [fundamentalCycleLength]⟩

/-- The bound zero is malformed, although the one-vertex instance is feasible. -/
example : MinimumCycleBasisSpanningTreeFeasible (1, [], 0) ∧ ¬ WellFormed (1, [], 0) :=
  ⟨point_feasible, by unfold WellFormed; decide⟩

/-- Malformed: an edge listed in both directions. -/
example : ¬ WellFormed (2, [(0, 1), (1, 0)], 1) := by unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : minimumCycleBasisSpanningTreeDec [true] = false := by
  have h : bitDecode (α := ShortestTotalPathLengthSpanningTreeInstance) [true] = none := rfl
  simp [minimumCycleBasisSpanningTreeDec, h]

end MetaMathlibExt.Complexity.NPComplete.MinimumCycleBasisSpanningTree
