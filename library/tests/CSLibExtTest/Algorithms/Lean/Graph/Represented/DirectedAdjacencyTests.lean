/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.Represented.DirectedAdjacency
import Mathlib.Tactic

/-!
# Tests for the directed adjacency bridge

Two things need checking beyond the correspondence theorems themselves.
The classical bridge has to be usable when the vertex type has no decidable
equality at all, which is the reason it exists in that form.  And the `Std`
bridge has to actually compute its vertex and adjacency lists, in the order
its theorems describe, including dropping a stored key that no edge touches.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.RepresentedGraph.DirectedAdjacencyTests

/-! ## A finite edge set over an arbitrary vertex type -/

-- No `DecidableEq V` and no order appear in this section.  If the bridge
-- quietly needed either one, these examples wouldn't elaborate.
section ArbitraryVertices

variable {V : Type*} {G : DGraph V} (hfin : G.Finite)
variable {a b : {v // v ∈ dVs G}} {n : ℕ}

example : (toDirectedAdjacency G hfin).Edge a b ↔ (a.1, b.1) ∈ G :=
  toDirectedAdjacency_edge_iff hfin

example : (toDirectedAdjacency G hfin).Reachable a b ↔ reachable G a.1 b.1 :=
  toDirectedAdjacency_reachable_iff hfin

example :
    DirectedAdjacency.Walk (toDirectedAdjacency G hfin) n a b ↔
      Relation.RelatesInSteps (fun u v => (u, v) ∈ G) a.1 b.1 n :=
  toDirectedAdjacency_walk_iff hfin

example : ((toDirectedAdjacency G hfin).adjacency a).Nodup :=
  toDirectedAdjacency_adjacency_nodup hfin a

-- Reachability in the bridged graph is walk existence in the original one,
-- through the graph library rather than through a restatement here.
example :
    (toDirectedAdjacency G hfin).Reachable a b ↔ ∃ p, VWalkBet G a.1 p b.1 :=
  (toDirectedAdjacency_reachable_iff hfin).trans reachable_iff_exists_vwalkBet

-- The existing directed adjacency API applies, digraph included.
example : (toDirectedAdjacency G hfin).toDigraph.Adj a b ↔ (a.1, b.1) ∈ G :=
  DirectedAdjacency.toDigraph_adj.trans (toDirectedAdjacency_edge_iff hfin)

example : a ∈ (toDirectedAdjacency G hfin).vertices :=
  (toDirectedAdjacency G hfin).vertices_complete a

end ArbitraryVertices

/-! ## An abstract represented graph -/

section Represented

variable {V AdjMap VSet : Type*} (P : PairGraphData V AdjMap VSet) {G : AdjMap}
variable (h : P.graphInv G) (hfin : P.finiteGraph G) (hvs : P.finiteVSets)
variable {a b : {v // v ∈ dVs (P.digraphAbs G)}} {n : ℕ}

example :
    (P.toDirectedAdjacency G h hfin hvs).Edge a b ↔ (a.1, b.1) ∈ P.digraphAbs G :=
  P.toDirectedAdjacency_edge_iff h hfin hvs

example :
    (P.toDirectedAdjacency G h hfin hvs).Edge a b ↔ b.1 ∈ P.vset.tSet (P.neighb G a.1) :=
  P.toDirectedAdjacency_edge_iff_mem_neighb h hfin hvs

example :
    (P.toDirectedAdjacency G h hfin hvs).Reachable a b ↔
      reachable (P.digraphAbs G) a.1 b.1 :=
  P.toDirectedAdjacency_reachable_iff h hfin hvs

example :
    DirectedAdjacency.Walk (P.toDirectedAdjacency G h hfin hvs) n a b ↔
      Relation.RelatesInSteps (fun u v => (u, v) ∈ P.digraphAbs G) a.1 b.1 n :=
  P.toDirectedAdjacency_walk_iff h hfin hvs

example : ((P.toDirectedAdjacency G h hfin hvs).adjacency a).Nodup :=
  P.toDirectedAdjacency_adjacency_nodup h hfin hvs a

end Represented

/-! ## A concrete edge set -/

private def edges : DGraph ℕ :=
  ↑({(0, 1), (0, 2), (1, 3), (2, 3), (3, 4), (5, 6)} : Finset (ℕ × ℕ))

private theorem edges_finite : edges.Finite := by
  unfold edges
  exact Finset.finite_toSet _

private theorem mem_edges_dVs {x : ℕ} (hx : x = 0 ∨ x = 1 ∨ x = 4) :
    x ∈ dVs edges := by
  rcases hx with rfl | rfl | rfl
  · exact mem_dVs_of_edge_left (show (0, 1) ∈ edges by simp [edges])
  · exact mem_dVs_of_edge_left (show (1, 3) ∈ edges by simp [edges])
  · exact mem_dVs_of_edge_right (show (3, 4) ∈ edges by simp [edges])

private abbrev e0 : {v // v ∈ dVs edges} := ⟨0, mem_edges_dVs (Or.inl rfl)⟩
private abbrev e1 : {v // v ∈ dVs edges} := ⟨1, mem_edges_dVs (Or.inr (Or.inl rfl))⟩
private abbrev e4 : {v // v ∈ dVs edges} := ⟨4, mem_edges_dVs (Or.inr (Or.inr rfl))⟩

example : (toDirectedAdjacency edges edges_finite).Edge e0 e1 := by
  rw [toDirectedAdjacency_edge_iff]
  simp [edges]

example : ¬ (toDirectedAdjacency edges edges_finite).Edge e1 e0 := by
  rw [toDirectedAdjacency_edge_iff]
  simp [edges]

-- Three edges from `0` to `4`, and no single edge does it.
example : DirectedAdjacency.Walk (toDirectedAdjacency edges edges_finite) 3 e0 e4 := by
  rw [toDirectedAdjacency_walk_iff]
  exact Relation.RelatesInSteps.tail 0 3 4 2
    (Relation.RelatesInSteps.tail 0 1 3 1
      (Relation.RelatesInSteps.single (by simp [edges])) (by simp [edges]))
    (by simp [edges])

example : ¬ DirectedAdjacency.Walk (toDirectedAdjacency edges edges_finite) 1 e0 e4 := by
  rw [DirectedAdjacency.walk_succ_iff]
  rintro ⟨next, he, hwalk⟩
  rw [DirectedAdjacency.walk_zero_iff] at hwalk
  subst hwalk
  rw [toDirectedAdjacency_edge_iff] at he
  simp [edges] at he

example : (toDirectedAdjacency edges edges_finite).Reachable e0 e4 := by
  rw [toDirectedAdjacency_reachable_iff]
  exact reachable_trans (reachable_edge (show (0, 1) ∈ edges by simp [edges]))
    (reachable_trans (reachable_edge (show (1, 3) ∈ edges by simp [edges]))
      (reachable_edge (show (3, 4) ∈ edges by simp [edges])))

-- The empty graph bridges to a graph with no vertices, because its vertex
-- subtype is empty.  That's the represented convention showing through.
example {V : Type*} :
    (toDirectedAdjacency (∅ : DGraph V) Set.finite_empty).vertices = [] := by
  cases hv : (toDirectedAdjacency (∅ : DGraph V) Set.finite_empty).vertices with
  | nil => rfl
  | cons a _ =>
      exact absurd a.2 (by simp [dVs])

/-! ## The computable `Std` bridge

These use `decide`, so the vertex and adjacency lists really do reduce in the
kernel.  The classical bridge above has no such examples, and it couldn't. -/

private def diamond : TreeAdjMap ℕ :=
  treeGraphOfEdges [(0, 1), (0, 2), (1, 3), (2, 3), (3, 4), (5, 6)]

private theorem diamond_edge_iff {a b : ℕ} :
    (a, b) ∈ (treePairGraph ℕ).digraphAbs diamond ↔
      (a, b) ∈ [(0, 1), (0, 2), (1, 3), (2, 3), (3, 4), (5, 6)] :=
  treeGraphOfEdges_mem_digraphAbs

private theorem diamond_zero_mem : 0 ∈ dVs ((treePairGraph ℕ).digraphAbs diamond) :=
  mem_dVs_of_edge_left (diamond_edge_iff.mpr (show (0, 1) ∈ _ by simp))

private theorem diamond_one_mem : 1 ∈ dVs ((treePairGraph ℕ).digraphAbs diamond) :=
  mem_dVs_of_edge_left (diamond_edge_iff.mpr (show (1, 3) ∈ _ by simp))

private theorem diamond_four_mem : 4 ∈ dVs ((treePairGraph ℕ).digraphAbs diamond) :=
  mem_dVs_of_edge_right (diamond_edge_iff.mpr (show (3, 4) ∈ _ by simp))

private abbrev v0 : {v // v ∈ dVs ((treePairGraph ℕ).digraphAbs diamond)} :=
  ⟨0, diamond_zero_mem⟩

private abbrev v1 : {v // v ∈ dVs ((treePairGraph ℕ).digraphAbs diamond)} :=
  ⟨1, diamond_one_mem⟩

private abbrev v4 : {v // v ∈ dVs ((treePairGraph ℕ).digraphAbs diamond)} :=
  ⟨4, diamond_four_mem⟩

example :
    (treeToDirectedAdjacency diamond).vertices.map Subtype.val = [0, 1, 2, 3, 4, 5, 6] := by
  decide

example : ((treeToDirectedAdjacency diamond).adjacency v0).map Subtype.val = [1, 2] := by
  decide

example : ((treeToDirectedAdjacency diamond).adjacency v4).map Subtype.val = [] := by
  decide

-- A stored sink that nothing points at isn't a represented vertex.
example :
    (treeToDirectedAdjacency (treeGraphOfAdjList [(0, [1]), (7, [])] :
      TreeAdjMap ℕ)).vertices.map Subtype.val = [0, 1] := by decide

example :
    (treeToDirectedAdjacency (∅ : TreeAdjMap ℕ)).vertices.map Subtype.val = [] := by
  decide

example : (treeToDirectedAdjacency diamond).hasEdge v0 v1 = true := by decide
example : (treeToDirectedAdjacency diamond).hasEdge v1 v0 = false := by decide

example : (treeToDirectedAdjacency diamond).adjacencyEntryCount = 6 := by decide

-- The order theorems, applied rather than evaluated.
example :
    (treeToDirectedAdjacency diamond).vertices.map Subtype.val =
      ((treeGraphEdges diamond).flatMap fun e => [e.1, e.2]).dedup :=
  treeToDirectedAdjacency_vertices_map_val diamond

example :
    ((treeToDirectedAdjacency diamond).adjacency v0).map Subtype.val =
      (treeNeighb diamond 0).toList :=
  treeToDirectedAdjacency_adjacency_map_val diamond v0

example : (treeToDirectedAdjacency diamond).Edge v0 v1 := by
  rw [treeToDirectedAdjacency_edge_iff]
  exact diamond_edge_iff.mpr (by simp)

example : (treeToDirectedAdjacency diamond).Edge v0 v1 ↔ 1 ∈ treeNeighb diamond 0 :=
  treeToDirectedAdjacency_edge_iff_mem_treeNeighb diamond

example : DirectedAdjacency.Walk (treeToDirectedAdjacency diamond) 3 v0 v4 := by
  rw [treeToDirectedAdjacency_walk_iff]
  exact Relation.RelatesInSteps.tail 0 3 4 2
    (Relation.RelatesInSteps.tail 0 1 3 1
      (Relation.RelatesInSteps.single (diamond_edge_iff.mpr (by simp)))
      (diamond_edge_iff.mpr (by simp)))
    (diamond_edge_iff.mpr (by simp))

example : (treeToDirectedAdjacency diamond).Reachable v0 v4 ↔
    ∃ p, VWalkBet ((treePairGraph ℕ).digraphAbs diamond) 0 p 4 :=
  (treeToDirectedAdjacency_reachable_iff diamond).trans
    reachable_iff_exists_vwalkBet

-- Existing directed adjacency operations work on the result.  Transposition
-- needs decidable equality on the subtype, which `ℕ` supplies.
example :
    (treeToDirectedAdjacency diamond).transpose.Edge v1 v0 ↔
      (treeToDirectedAdjacency diamond).Edge v0 v1 :=
  DirectedAdjacency.edge_transpose

example :
    (treeToDirectedAdjacency diamond).transpose.Reachable v4 v0 ↔
      (treeToDirectedAdjacency diamond).Reachable v0 v4 :=
  DirectedAdjacency.reachable_transpose_iff

-- The computable and classical bridges agree about edges, whatever their
-- orders do.
example :
    DirectedAdjacency.SemanticallyEquivalent (treeToDirectedAdjacency diamond)
      (toDirectedAdjacency ((treePairGraph ℕ).digraphAbs diamond)
        treePairGraph_digraphAbs_finite) :=
  treeToDirectedAdjacency_semanticEquivalent diamond

end Cslib.Algorithms.Lean.RepresentedGraph.DirectedAdjacencyTests
