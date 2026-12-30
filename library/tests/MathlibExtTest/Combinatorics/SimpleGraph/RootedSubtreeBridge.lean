/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.RootedSubtreeBridge
import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Tests for bridges and the subtrees of a rooted spanning tree

* The criterion with "bridge" read as an edge whose deletion leaves a graph that is not connected.
* The triangle `1, 2, 3` with a pendant edge `{0, 1}` has the spanning path `0 — 1 — 2 — 3`, rooted
  at `0`. The subtree at `1` is `{1, 2, 3}`, and `{0, 1}` is the only edge leaving it, so `{0, 1}`
  is a bridge although the graph has a cycle. The subtree at `2` is `{2, 3}`, and both `{1, 2}` and
  `{1, 3}` leave it, so the tree edge `{1, 2}` is not a bridge.
-/

namespace MathlibExtTest.Combinatorics.RootedSubtreeBridge

open SimpleGraph

/-! ### Bridges as edges whose deletion disconnects the graph -/

example {V : Type*} {G T : SimpleGraph V} (hG : G.Connected) (hT : T.IsTree) (hTG : T ≤ G)
    {r u v : V} (huv : T.Adj u v) (hparent : v ∈ T.rootedSubtree r u) :
    ¬ (G.deleteEdges {s(u, v)}).Connected ↔
      (G.between (T.rootedSubtree r v) (T.rootedSubtree r v)ᶜ).edgeSet = {s(u, v)} :=
  hG.preconnected.isBridge_iff_not_connected_deleteEdges.symm.trans
    (hT.isBridge_iff_edgeSet_between_rootedSubtree_eq hTG huv hparent)

/-! ### A triangle with a pendant edge -/

-- The spanning path `0 — 1 — 2 — 3`.
private abbrev path : SimpleGraph (Fin 4) := pathGraph 4

-- The path with the further edge `{1, 3}`.
private abbrev paw : SimpleGraph (Fin 4) := path ⊔ edge 1 3

private theorem path_isTree : path.IsTree := isTree_pathGraph_add_one 3

private theorem adj₁₀ : path.Adj 1 0 := by decide

private theorem adj₂₁ : path.Adj 2 1 := by decide

private theorem adj₃₂ : path.Adj 3 2 := by decide

private def walk₁ : path.Walk 1 0 := .cons adj₁₀ .nil

private def walk₂ : path.Walk 2 0 := .cons adj₂₁ walk₁

private def walk₃ : path.Walk 3 0 := .cons adj₃₂ walk₂

private theorem mem_iff (v : Fin 4) : ∀ w, w ∈ path.rootedSubtree 0 v ↔ v ≤ w
  | 0 => (path_isTree.isAcyclic.mem_rootedSubtree_iff (p := .nil) .nil).trans
      (by revert v; decide)
  | 1 => (path_isTree.isAcyclic.mem_rootedSubtree_iff (p := walk₁) (.mk' (by decide))).trans
      (by revert v; decide)
  | 2 => (path_isTree.isAcyclic.mem_rootedSubtree_iff (p := walk₂) (.mk' (by decide))).trans
      (by revert v; decide)
  | 3 => (path_isTree.isAcyclic.mem_rootedSubtree_iff (p := walk₃) (.mk' (by decide))).trans
      (by revert v; decide)

example : path.rootedSubtree 0 0 = Set.univ :=
  path_isTree.connected.preconnected.rootedSubtree_root 0

example : path.rootedSubtree 0 2 = {2, 3} := by
  ext w
  rw [mem_iff]
  revert w
  decide

example : paw.IsBridge s(0, 1) := by
  refine (path_isTree.isBridge_iff_edgeSet_between_rootedSubtree_eq le_sup_left adj₁₀.symm
    ((mem_iff 0 1).mpr (by decide))).mpr ?_
  ext e
  induction e with
  | h x y =>
    rw [mem_edgeSet, between_adj, Set.mem_compl_iff, Set.mem_compl_iff, mem_iff, mem_iff,
      Set.mem_singleton_iff, sup_adj, edge_adj]
    revert x y
    decide

example : ¬ paw.IsBridge s(1, 2) := by
  rw [path_isTree.isBridge_iff_edgeSet_between_rootedSubtree_eq le_sup_left adj₂₁.symm
    ((mem_iff 1 2).mpr (by decide))]
  intro h
  have h₁₃ : s(1, 3) ∈
      (paw.between (path.rootedSubtree 0 2) (path.rootedSubtree 0 2)ᶜ).edgeSet := by
    rw [mem_edgeSet, between_adj, Set.mem_compl_iff, Set.mem_compl_iff, mem_iff, mem_iff,
      sup_adj, edge_adj]
    decide
  exact absurd (h.subset h₁₃) (by decide)

end MathlibExtTest.Combinatorics.RootedSubtreeBridge
