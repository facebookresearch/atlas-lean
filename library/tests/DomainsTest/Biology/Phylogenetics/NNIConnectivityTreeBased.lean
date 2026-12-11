/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.NNIConnectivityTreeBased
import Mathlib.Data.Fintype.Powerset

/-! # Tests for the two-leaf cross-tier counterexample -/

@[expose] public section

open Domains.Biology.Phylogenetics.UnrootedNetwork

-- Both chords occur in the network and neither occurs in its specified support path.
example : twoLeafDiamond.graph.Adj (1 : Fin 6) (3 : Fin 6) ∧
    twoLeafDiamond.graph.Adj (2 : Fin 6) (4 : Fin 6) ∧
    ¬ (SimpleGraph.pathGraph 6).Adj 1 3 ∧ ¬ (SimpleGraph.pathGraph 6).Adj 2 4 := by
  unfold twoLeafDiamond
  decide

-- The parents of this witness's two leaves are not adjacent.
example : ∀ a b : Fin 6, twoLeafDiamond.graph.Adj (0 : Fin 6) a →
    twoLeafDiamond.graph.Adj (5 : Fin 6) b → ¬ twoLeafDiamond.graph.Adj a b := by
  unfold twoLeafDiamond
  decide

-- A legal NNI on the diamond: on (x,a,b,d), exchange xa and bd for xb and ad.
-- The resulting network is the diamond with the two interior vertices a,b exchanged.
example : IsNNIStep twoLeafDiamond.graph twoLeafDiamond.graph
    twoLeafDiamond.leaf twoLeafDiamond.leaf := by
  dsimp only [IsNNIStep, twoLeafDiamond]
  refine ⟨0, 1, 2, 4, by decide, by decide, by decide, by decide, ?_, ?_, by decide, by decide,
    ⟨{ toEquiv := Equiv.swap (1 : Fin 6) 2, map_rel_iff' := ?_ }, ?_⟩⟩
  · rw [SimpleGraph.ncard_neighborSet]; decide
  · rw [SimpleGraph.ncard_neighborSet]; decide
  · simp only [SimpleGraph.deleteEdges_adj, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj,
      SimpleGraph.pathGraph_adj]
    decide
  · decide

-- Expand b (vertex 2) in the diamond to the triangle on 2,3,4. In the expanded
-- graph the Hamiltonian support path still follows the numbering, now from 0 to 7.
private abbrev expandedGraph := SimpleGraph.pathGraph 8 ⊔ SimpleGraph.fromEdgeSet
  (↑({s(1, 5), s(2, 4), s(3, 6)} : Finset (Sym2 (Fin 8))) : Set (Sym2 (Fin 8)))

set_option maxRecDepth 8192 in
private def expandedDiamond : Network 2 where
  order := 8
  graph := expandedGraph
  leaf := ⟨fun i => if i = 0 then 0 else 7, by decide⟩
  two_le := le_rfl
  binary := by simp only [SimpleGraph.ncard_neighborSet]; decide
  proper := by
    have ends : ∀ x : Fin 8, x ∈ leaves expandedGraph ↔ x = 0 ∨ x = 7 := by
      simp only [leaves, SimpleGraph.degreeOneVertices, Set.mem_ofPred_eq, SimpleGraph.ncard_neighborSet]; decide
    refine isProper_of_forall_exists_adj (G := expandedGraph) ?_
    simp only [ends, Finset.nonempty_iff_ne_empty, expandedGraph, SimpleGraph.sup_adj,
      SimpleGraph.pathGraph_adj, SimpleGraph.fromEdgeSet_adj]
    decide
  treeBased := ⟨SimpleGraph.pathGraph 8, le_sup_left, SimpleGraph.isTree_pathGraph_add_one 7, by
    ext v
    revert v
    simp only [leaves, SimpleGraph.degreeOneVertices, Set.mem_ofPred_eq, SimpleGraph.ncard_neighborSet]
    decide⟩

private theorem expands : IsTriangleExpansion twoLeafDiamond.graph expandedDiamond.graph
    twoLeafDiamond.leaf expandedDiamond.leaf := by
  let q (i : Fin 8) : Fin 6 :=
    ⟨if i.val < 2 then i.val else if i.val ≤ 4 then 2 else i.val - 2, by
      split
      · omega
      · split <;> omega⟩
  dsimp only [IsTriangleExpansion, twoLeafDiamond, expandedDiamond]
  refine ⟨2, ?_, q, ?_, ?_, ?_, ?_, ?_⟩
  · rw [SimpleGraph.ncard_neighborSet]; decide
  · apply Set.ncard_eq_three.mpr
    refine ⟨2, 3, 4, by decide, by decide, by decide, ?_⟩
    apply Set.ext
    change ∀ z : Fin 8, q z = 2 ↔ z = 2 ∨ z = 3 ∨ z = 4
    dsimp only [q]
    decide
  all_goals
    simp only [q, ExistsUnique, expandedGraph, SimpleGraph.sup_adj, SimpleGraph.pathGraph_adj,
      SimpleGraph.fromEdgeSet_adj]
    decide

example : Move twoLeafDiamond expandedDiamond ∧ Move expandedDiamond twoLeafDiamond :=
  ⟨Or.inr (Or.inl expands), Or.inr (Or.inr expands)⟩

-- Zero moves really do join a network to itself (unlike the two different tiers).
example : Joined singleEdge singleEdge :=
  ⟨singleEdge, .refl, SimpleGraph.Iso.refl, fun _ => rfl⟩
