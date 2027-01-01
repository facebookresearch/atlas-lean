/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.CutsRespectingSpanningTree

/-!
# Tests for the tree-cut characterization

On the path `0 — 1 — 2`, its own spanning tree, with a multigraph state that repeats and reverses
an edge: the cut `{0}` crosses exactly the tree edge `{0, 1}`; every nontrivial cut crossing exactly
both tree edges is `{1}` or its complement; and the cut that the characterization gives for both
tree edges is `{1}`, since its `true` side is a component left after deleting both edges.

The general theorem `treeCut_characterization_of_spanningTree` also applies to a state that
`treeCut_characterization` cannot take: with the vertex list `[0, 1, 2, 2]` and no edges, the
state is not valid and does not list the path's edges, and still every nontrivial cut crossing
exactly both tree edges of the path is `{1}` or its complement.

On the triangle with the spanning path `0 — 1 — 2`: the cut `{0}` crosses the tree edge `{0, 1}`
and the non-tree edge `{0, 2}`; every nontrivial cut with tree boundary `{{0, 1}}` is `{0}` or its
complement; and every nontrivial cut crosses `{0, 1}` or `{1, 2}`.
-/

namespace CSLibExtTest.ComputerScience.CutsRespectingSpanningTree

open SimpleGraph Cslib.Algorithms.Lean.Karger
open MathlibExt.ComputerScience.CutsRespectingSpanningTreeWanted
open MathlibExt.Combinatorics.SimpleGraph.MatrixTreeWanted (IsSpanningTree)

private def leftCut (v : Fin 3) : Bool := decide (v = 0)

private def middleCut (v : Fin 3) : Bool := decide (v = 1)

/-! ### The path `0 — 1 — 2` -/

-- The path, as its own spanning tree.
private def pathTree : (pathGraph 3).Subgraph := ⊤

private theorem pathTree_spanningCoe : pathTree.spanningCoe = pathGraph 3 := rfl

private theorem pathTree_isSpanningTree : IsSpanningTree pathTree :=
  ⟨fun _ => Set.mem_univ _, (Iso.isTree_iff Subgraph.topIso).mpr (isTree_pathGraph_add_one 2)⟩

-- The edges `{0, 1}` and `{1, 2}`, with a repeated and reversed entry.
private def pathState : State (Fin 3) := ⟨[0, 1, 2], [(0, 1), (2, 1), (1, 2)]⟩

private theorem pathState_valid : pathState.Valid := by
  unfold State.Valid pathState
  decide

example : boundary pathTree.spanningCoe leftCut = {s(0, 1)} := by
  refine Finset.ext fun e => Sym2.ind (fun u v => ?_) e
  rw [mem_boundary, pathTree_spanningCoe]
  revert u v
  decide

private theorem boundary_middleCut :
    boundary pathTree.spanningCoe middleCut = {s(0, 1), s(1, 2)} := by
  refine Finset.ext fun e => Sym2.ind (fun u v => ?_) e
  rw [mem_boundary, pathTree_spanningCoe]
  revert u v
  decide

private theorem eq_middleCut_or {Y : Fin 3 → Bool} (hY : IsCut pathState Y)
    (hb : boundary pathTree.spanningCoe Y = {s(0, 1), s(1, 2)}) :
    Y = middleCut ∨ Y = fun v => !(middleCut v) :=
  ((treeCut_characterization (pathGraph 3) (isTree_pathGraph_add_one 2).connected pathTree
    pathTree_isSpanningTree pathState pathState_valid (by decide) (by decide)).2.1 Y middleCut hY
    (by decide)).mp (hb.trans boundary_middleCut.symm)

-- After deleting both tree edges, `0` is isolated, so it does not reach `2`.
private theorem not_reachable_zero_two :
    ¬(pathTree.spanningCoe.deleteEdges
      (↑({s(0, 1), s(1, 2)} : Finset (Sym2 (Fin 3))) : Set (Sym2 (Fin 3)))).Reachable 0 2 := by
  rintro ⟨p⟩
  have h := p.adj_snd (Walk.not_nil_of_ne (by decide))
  rw [deleteEdges_adj, Finset.mem_coe] at h
  generalize p.snd = w at h
  rw [pathTree_spanningCoe] at h
  revert w
  decide

example : ∃ X : Fin 3 → Bool, IsCut pathState X ∧
    boundary pathTree.spanningCoe X = {s(0, 1), s(1, 2)} ∧ X = middleCut := by
  have hF : (↑({s(0, 1), s(1, 2)} : Finset (Sym2 (Fin 3))) : Set (Sym2 (Fin 3))) ⊆
      pathTree.edgeSet := by
    intro e he
    rw [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at he
    rcases he with rfl | rfl
    · exact Subgraph.mem_edgeSet.mpr (show (pathGraph 3).Adj 0 1 by decide)
    · exact Subgraph.mem_edgeSet.mpr (show (pathGraph 3).Adj 1 2 by decide)
  obtain ⟨X, hXc, hX, -, C, hC, -⟩ := (treeCut_characterization (pathGraph 3)
    (isTree_pathGraph_add_one 2).connected pathTree pathTree_isSpanningTree pathState
    pathState_valid (by decide) (by decide)).2.2 _ hF (Or.inr rfl)
  refine ⟨X, hXc, hX, (eq_middleCut_or hXc hX).resolve_right fun h => ?_⟩
  -- The complement of `{1}` would put `0` and `2` in one component.
  have h0 : (0 : Fin 3) ∈ C.supp := by rw [← hC, h]; decide
  have h2 : (2 : Fin 3) ∈ C.supp := by rw [← hC, h]; decide
  exact not_reachable_zero_two (ConnectedComponent.exact (h0.trans h2.symm))

-- A state outside the hypotheses of `treeCut_characterization`: the vertex `2` is repeated and
-- the edge list is empty.
private def bareState : State (Fin 3) := ⟨[0, 1, 2, 2], []⟩

example : ¬bareState.Valid := by
  unfold State.Valid bareState
  decide

example : ¬∀ u v : Fin 3,
    (pathGraph 3).Adj u v ↔ (u, v) ∈ bareState.edges ∨ (v, u) ∈ bareState.edges := by
  decide

example (Y : Fin 3 → Bool) (hY : IsCut bareState Y)
    (hb : boundary pathTree.spanningCoe Y = {s(0, 1), s(1, 2)}) :
    Y = middleCut ∨ Y = fun v => !(middleCut v) :=
  ((treeCut_characterization_of_spanningTree pathTree pathTree_isSpanningTree bareState
    (by decide)).2.1 Y middleCut hY (by decide)).mp (hb.trans boundary_middleCut.symm)

/-! ### The triangle with a spanning path -/

-- The path `0 — 1 — 2` inside the triangle.
private def triTree : (⊤ : SimpleGraph (Fin 3)).Subgraph where
  verts := Set.univ
  Adj := (pathGraph 3).Adj
  adj_sub h := (top_adj _ _).mpr h.ne
  edge_vert _ := Set.mem_univ _
  symm := ⟨fun _ _ h => h.symm⟩

private theorem triTree_spanningCoe : triTree.spanningCoe = pathGraph 3 := by
  ext
  rfl

private theorem triTree_isSpanningTree : IsSpanningTree triTree :=
  ⟨fun _ => Set.mem_univ _, (Iso.isTree_iff (triTree.spanningCoeEquivCoeOfSpanning
    fun _ => Set.mem_univ _)).mp (triTree_spanningCoe ▸ isTree_pathGraph_add_one 2)⟩

-- The edges `{0, 1}`, `{1, 2}` and `{2, 0}` of the triangle.
private def triState : State (Fin 3) := ⟨[0, 1, 2], [(0, 1), (1, 2), (2, 0)]⟩

private theorem triState_valid : triState.Valid := by
  unfold State.Valid triState
  decide

private theorem boundary_triTree_leftCut : boundary triTree.spanningCoe leftCut = {s(0, 1)} := by
  refine Finset.ext fun e => Sym2.ind (fun u v => ?_) e
  rw [mem_boundary, triTree_spanningCoe]
  revert u v
  decide

example : boundary (⊤ : SimpleGraph (Fin 3)) leftCut = {s(0, 1), s(0, 2)} := by
  refine Finset.ext fun e => Sym2.ind (fun u v => ?_) e
  rw [mem_boundary]
  revert u v
  decide

example (Y : Fin 3 → Bool) (hY : IsCut triState Y)
    (hb : boundary triTree.spanningCoe Y = {s(0, 1)}) :
    Y = leftCut ∨ Y = fun v => !(leftCut v) :=
  ((treeCut_characterization (⊤ : SimpleGraph (Fin 3)) connected_top triTree
    triTree_isSpanningTree triState triState_valid (by decide) (by decide)).2.1 Y leftCut hY
    (by decide)).mp (hb.trans boundary_triTree_leftCut.symm)

example (Y : Fin 3 → Bool) (hY : IsCut triState Y) :
    s(0, 1) ∈ boundary triTree.spanningCoe Y ∨ s(1, 2) ∈ boundary triTree.spanningCoe Y := by
  obtain ⟨e, he⟩ := (treeCut_characterization (⊤ : SimpleGraph (Fin 3)) connected_top triTree
    triTree_isSpanningTree triState triState_valid (by decide) (by decide)).1 Y hY
  induction e using Sym2.ind with
  | _ u v =>
    have hedge : ∀ u v : Fin 3, (pathGraph 3).Adj u v → s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) := by
      decide
    rcases hedge u v ((mem_boundary _ _ _ _).mp he).1 with h | h
    · exact Or.inl (h ▸ he)
    · exact Or.inr (h ▸ he)

end CSLibExtTest.ComputerScience.CutsRespectingSpanningTree
