/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.MatrixTree

/-!
# Every bridge of a connected graph is an edge of every spanning tree

A spanning tree that avoided a bridge would connect the graph with the bridge deleted
(`SimpleGraph.mem_edgeSet_of_isSpanningTree_of_not_connected_deleteEdges`).
-/

@[expose] public section

namespace SimpleGraph

open MathlibExt.Combinatorics.SimpleGraph.MatrixTreeWanted (IsSpanningTree)

/-- **Every bridge of a connected graph is an edge of every spanning tree.** Let $G$ be a connected
simple graph on a nonempty finite vertex set $V$. Let $e$ be a bridge of $G$: an edge of $G$ such
that the graph $G - e$, obtained from $G$ by deleting $e$ and keeping every vertex, is not
connected. Let $T$ be a spanning tree of $G$: a subgraph of $G$ that contains every vertex of $G$
and is a tree. Then $e$ is an edge of $T$.

The proof uses neither the finiteness of $V$ nor the hypothesis that $e$ is an edge of $G$, which
follows from the other two hypotheses; both are kept from the statement of the graph page.

Source: derived here; the graph page records the statement from J. Erickson, *Algorithms*, 1st
paperback edition (2019), Chapter 6, Exercise 5(b), p. 246 (not read; unverified). -/
theorem mem_edgeSet_of_isSpanningTree_of_not_connected_deleteEdges {V : Type*} [_finite : Finite V]
    {G : SimpleGraph V} (hG : G.Connected) {e : Sym2 V} (_he : e ∈ G.edgeSet)
    (hbridge : ¬ (G.deleteEdges {e}).Connected) (T : G.Subgraph) (hT : IsSpanningTree T) :
    e ∈ T.edgeSet := by
  by_contra heT
  apply hbridge
  have hsub : ∀ ⦃a b : V⦄, T.Adj a b → (G.deleteEdges {e}).Adj a b := fun a b h => by
    rw [deleteEdges_adj, Set.mem_singleton_iff]
    refine ⟨T.adj_sub h, fun hab => heT ?_⟩
    rw [← hab]
    exact T.mem_edgeSet.mpr h
  let f : T.coe →g G.deleteEdges {e} := ⟨Subtype.val, fun h => hsub h⟩
  have hc : T.coe.Connected := hT.2.connected
  have : Nonempty V := hG.nonempty
  exact ⟨fun u v => (hc.preconnected ⟨u, hT.1 u⟩ ⟨v, hT.1 v⟩).map f⟩

end SimpleGraph
