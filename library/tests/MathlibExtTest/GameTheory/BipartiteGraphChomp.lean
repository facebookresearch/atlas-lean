/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.BipartiteGraphChomp
import Mathlib.Tactic

/-! # Tests for the bipartite graph Chomp heap formula -/

open SimpleGraph Finset MathlibExt.GameTheory.BipartiteGraphChomp MetaMathlibExt.SpragueGrundy
open scoped Sym2

-- A four-cycle plus a pendant edge; labels 5 and 6 are isolated.
private def edges : Finset (Sym2 (Fin 7)) := {s(0,1), s(1,2), s(2,3), s(3,0), s(0,4)}
private def board := fromEdgeSet (↑edges : Set (Sym2 (Fin 7)))

private theorem edgeSet_board : board.edgeSet = ↑edges := by
  rw [board, edgeSet_fromEdgeSet, sdiff_eq_left, Set.disjoint_left]
  exact (by decide : ∀ e ∈ edges, ¬ e.IsDiag)

example : MetaMathlibExt.SpragueGrundy.Equiv (game board) (nimHeap 3) := by
  let l : Finset (Fin 7) := {0, 2}
  have hb : board.IsBipartiteWith (↑l) (↑l)ᶜ := by
    refine ⟨disjoint_compl_right, ?_⟩
    intro v w h
    exact (by decide : ∀ v w : Fin 7, s(v,w) ∈ edges ∧ v ≠ w →
      (v ∈ l ∧ w ∉ l) ∨ (v ∉ l ∧ w ∈ l)) v w ((fromEdgeSet_adj _).mp h)
  have he : board.edgeSet.ncard = 5 := by rw [edgeSet_board, Set.ncard_coe_finset]; decide
  simpa [he] using bipartite_nimber board hb.isBipartite

-- An edge move keeps even its pendant endpoint live. An isolated vertex move instead changes
-- the live set without changing the graph at all.
example : (univ, board.deleteEdges {s(0,4)}) ∈ moves univ board ∧
    (univ.erase 5, board) ∈ moves univ board := by
  classical
  simp only [moves, mem_union, mem_image]
  constructor
  · left
    refine ⟨s(0,4), ?_, by simp⟩
    rw [mem_edgeFinset, edgeSet_board]
    exact (by decide : s(0,4) ∈ edges)
  · right
    refine ⟨5, mem_univ _, Prod.ext ?_ ?_⟩
    · ext x; simp
    · change board.deleteIncidenceSet 5 = board
      apply edgeSet_inj.mp
      rw [edgeSet_deleteIncidenceSet, sdiff_eq_left, Set.disjoint_left]
      intro e he hinc
      rw [edgeSet_board] at he
      exact (by decide : ∀ e ∈ edges, (5 : Fin 7) ∉ e) e he hinc.2

-- Vertex 0 has degree three. Its removal keeps six live labels and just the two edges
-- on the opposite side of the cycle, not the pendant edge.
example : (univ.erase 0, fromEdgeSet (↑({s(1,2), s(2,3)} : Finset (Sym2 (Fin 7))))) ∈
    moves univ board := by
  classical
  simp only [moves, mem_union, mem_image]
  right
  refine ⟨0, mem_univ _, Prod.ext ?_ ?_⟩
  · ext x; simp
  · ext v w
    rw [deleteIncidenceSet_adj, board, fromEdgeSet_adj, fromEdgeSet_adj]
    exact (by decide : ∀ v w : Fin 7, (s(v,w) ∈ edges ∧ v ≠ w) ∧ v ≠ 0 ∧ w ≠ 0 ↔
      s(v,w) ∈ ({s(1,2), s(2,3)} : Finset (Sym2 (Fin 7))) ∧ v ≠ w) v w

-- For every nonempty even path the connected-component formula gives a heap of size two.
example (k : ℕ) : MetaMathlibExt.SpragueGrundy.Equiv (game (pathGraph (2 * k + 2))) (nimHeap 2) := by
  have ht : (pathGraph (2 * k + 2)).IsTree := isTree_pathGraph.mpr (by omega)
  have hc := card_connectedComponent_eq_one_iff.mpr ht.connected
  have h := forest_nimber _ ht.isAcyclic
  rw [Fintype.card_fin, hc] at h
  convert h using 2; omega
