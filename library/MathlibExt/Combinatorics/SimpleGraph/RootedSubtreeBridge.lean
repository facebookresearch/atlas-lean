/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# Bridges and the subtrees of a rooted spanning tree

Let $T$ be a spanning tree of a simple graph $G$, rooted at a vertex $r$, and let $uv$ be an edge
of $T$ in which $u$ is the parent of $v$. Then $uv$ is a bridge of $G$ if and only if it is the
only edge of $G$ with exactly one endpoint in the subtree of $T$ rooted at $v$.

## Main definitions

* `SimpleGraph.rootedSubtree T r v`: the vertices with a path to `r` in `T` that passes through
  `v`. When `T` is a tree rooted at `r`, these are `v` and its descendants.

## Main results

* `SimpleGraph.IsAcyclic.mem_rootedSubtree_iff`: in an acyclic graph, any one path from `w` to `r`
  decides whether `w` lies in the subtree rooted at `v`.
* `SimpleGraph.Preconnected.self_mem_rootedSubtree`, `SimpleGraph.Preconnected.rootedSubtree_root`:
  in a preconnected graph, `v` lies in its own subtree, and the subtree at the root contains every
  vertex.
* `SimpleGraph.Preconnected.isBridge_iff_not_connected_deleteEdges`: in a preconnected graph, the
  bridges are the pairs whose deletion leaves a graph that is not connected.
* `SimpleGraph.IsTree.isBridge_iff_edgeSet_between_rootedSubtree_eq`: the criterion for a tree
  edge to be a bridge.

## Implementation notes

A spanning tree of `G` is a graph `T` on the same vertices with `T ≤ G` and `T.IsTree`, the form of
Mathlib's `SimpleGraph.Connected.exists_isTree_le`; for spanning trees given as subgraphs of `G`,
`MathlibExt.Combinatorics.SimpleGraph.MatrixTreeWanted.spanningTreeSubgraphEquiv` passes to it.
The edges of `G` with exactly one endpoint in a set `S` are the edges of Mathlib's `G.between S Sᶜ`.
That `u` is the parent of `v` is written `T.Adj u v` together with `v ∈ T.rootedSubtree r u`. The
vertex set may be infinite.

## References

* [J. Erickson, *Algorithms*, 1st paperback edition, 2019 (Chapter 6, Exercise 5(c),
  p. 246)][erickson2019algorithms] (not read; unverified)
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} {G T : SimpleGraph V} {r u v w : V}

/-- **Subtree of a rooted tree, as a set of vertices.** Let $T$ be a simple graph on a vertex set
$V$ and let $r, v \in V$. The set $T_v$ consists of the vertices $w$ such that some path of $T$
from $w$ to $r$ passes through $v$, the ends of the path included.

When $T$ is a tree, rooted at $r$, there is exactly one path from $w$ to $r$, and $T_v$ is the
vertex set of the subtree rooted at $v$: it consists of $v$ and its descendants.

Source: derived here, after [J. Erickson, *Algorithms*, 1st paperback edition, 2019 (Chapter 6,
Exercise 5(c), p. 246)][erickson2019algorithms] (not read; unverified). -/
def rootedSubtree (T : SimpleGraph V) (r v : V) : Set V :=
  {w | ∃ p : T.Walk w r, p.IsPath ∧ v ∈ p.support}

/-- **In an acyclic graph, any one path decides membership in a subtree.** Let $T$ be an acyclic
simple graph, for example a tree, let $r$, $v$ and $w$ be vertices of $T$ and let $p$ be a path of
$T$ from $w$ to $r$, necessarily the only one. Then $w$ lies in the set $T_v$ of the vertices with
a path to $r$ in $T$ that passes through $v$ if and only if $p$ passes through $v$.

Source: derived here. -/
theorem IsAcyclic.mem_rootedSubtree_iff (hT : T.IsAcyclic) {p : T.Walk w r} (hp : p.IsPath) :
    w ∈ T.rootedSubtree r v ↔ v ∈ p.support := by
  refine ⟨?_, fun h => ⟨p, hp, h⟩⟩
  rintro ⟨q, hq, hv⟩
  rwa [Subtype.mk.inj <| (hT.subsingleton_path w r).elim ⟨p, hp⟩ ⟨q, hq⟩]

/-- **A vertex lies in its own subtree.** Let $T$ be a preconnected simple graph, for example a
tree, so that any two vertices are joined by a path, and let $r$ and $v$ be vertices of $T$. Then
$v$ lies in the set $T_v$ of the vertices with a path to $r$ in $T$ that passes through $v$.

Source: derived here. -/
theorem Preconnected.self_mem_rootedSubtree (hT : T.Preconnected) (r v : V) :
    v ∈ T.rootedSubtree r v := by
  obtain ⟨p, hp⟩ := (hT v r).exists_isPath
  exact ⟨p, hp, p.start_mem_support⟩

/-- **The subtree at the root contains every vertex.** Let $T$ be a preconnected simple graph, for
example a tree, so that any two vertices are joined by a path, and let $r$ be a vertex of $T$.
Then the set $T_r$ of the vertices with a path to $r$ in $T$ that passes through $r$ is the whole
vertex set.

Source: derived here. -/
theorem Preconnected.rootedSubtree_root (hT : T.Preconnected) (r : V) :
    T.rootedSubtree r r = Set.univ := by
  refine Set.eq_univ_of_forall fun w => ?_
  obtain ⟨p, hp⟩ := (hT w r).exists_isPath
  exact ⟨p, hp, p.end_mem_support⟩

/-- **In a preconnected graph, a bridge is an edge whose deletion disconnects the graph.** Let $G$
be a preconnected simple graph, so that any two vertices are joined by a walk, and let $e$ be an
unordered pair of vertices of $G$, for example an edge. Then $e$ is a bridge of $G$, that is, the
ends of $e$ are joined by no walk in $G$ with $e$ deleted, if and only if $G$ with $e$ deleted is
not connected.

Source: derived here, from Mathlib's
`SimpleGraph.Preconnected.connected_deleteEdges_of_not_isBridge`. -/
theorem Preconnected.isBridge_iff_not_connected_deleteEdges (hG : G.Preconnected) {e : Sym2 V} :
    G.IsBridge e ↔ ¬ (G.deleteEdges {e}).Connected := by
  refine ⟨fun h hc => ?_, fun h => by_contra fun he =>
    h (hG.connected_deleteEdges_of_not_isBridge he)⟩
  induction e with
  | h a b => exact h (hc.preconnected a b)

-- In an acyclic graph `T`, if `uv` is an edge and `u` lies on a path from `v` to `r`, then `v` lies
-- on no path from `u` to `r`.
private theorem notMem_rootedSubtree_of_mem (hT : T.IsAcyclic) (huv : T.Adj u v)
    (hparent : v ∈ T.rootedSubtree r u) : u ∉ T.rootedSubtree r v := by
  rintro ⟨q, hq, hv⟩
  obtain ⟨p, hp, hu⟩ := hparent
  exact hT.ne_mem_support_of_support_of_adj_of_isPath hp.reverse hq.reverse huv.symm
    (by simpa using hu) (by simpa using hv)

-- In an acyclic graph `T`, if `uv` is an edge and `u` lies on a path from `v` to `r`, then every
-- vertex `w` with a path to `r` through `v` is still joined to `v` once `uv` is deleted: the part
-- of that path from `w` to `v` avoids `u`.
private theorem reachable_deleteEdges_of_mem_rootedSubtree (hT : T.IsAcyclic) (huv : T.Adj u v)
    (hparent : v ∈ T.rootedSubtree r u) (hw : w ∈ T.rootedSubtree r v) :
    (T.deleteEdges {s(u, v)}).Reachable w v := by
  obtain ⟨p, hp, hv⟩ := hw
  obtain ⟨p₁, p₂, -, hp₂, rfl⟩ := hp.mem_support_iff_exists_append.mp hv
  have hu : u ∈ p₂.support := (hT.mem_rootedSubtree_iff hp₂).mp hparent
  exact reachable_deleteEdges_iff_exists_walk.mpr ⟨p₁, fun he =>
    hp.ne_of_mem_support_of_append huv.ne (p₁.fst_mem_support_of_mem_edges he) hu rfl⟩

-- In a preconnected graph `T`, a vertex `w` with no path to `r` through `v` is still joined to `r`
-- once the pair `uv` is deleted from the edges, for any vertex `u`.
private theorem reachable_deleteEdges_of_notMem_rootedSubtree (hT : T.Preconnected) (u : V)
    (hw : w ∉ T.rootedSubtree r v) : (T.deleteEdges {s(u, v)}).Reachable w r := by
  obtain ⟨p, hp⟩ := (hT w r).exists_isPath
  exact reachable_deleteEdges_iff_exists_walk.mpr
    ⟨p, fun he => hw ⟨p, hp, p.snd_mem_support_of_mem_edges he⟩⟩

/-- **A tree edge is a bridge iff it is the only edge leaving its subtree.** Let $G$ be a simple
graph on a vertex set $V$, finite or infinite, and let $T$ be a spanning tree of $G$, that is, a
tree with vertex set $V$ all of whose edges are edges of $G$. Let $r \in V$ be the root of $T$
and, for a vertex $x$, let $T_x$ be the set of the vertices whose path to $r$ in $T$ passes
through $x$, that is, $x$ and its descendants. Let $uv$ be an edge of $T$ in which $u$ is the
parent of $v$, that is, the path from $v$ to $r$ in $T$ passes through $u$. Then $uv$ is a bridge
of $G$ if and only if $uv$ is the only edge of $G$ with exactly one endpoint in $T_v$.

Here $uv$ is a bridge of $G$ if $u$ and $v$ are joined by no walk in $G$ with $uv$ deleted. As $G$
has a spanning tree, it is connected, so this says that $G$ with $uv$ deleted is not connected, by
`SimpleGraph.Preconnected.isBridge_iff_not_connected_deleteEdges`.

Source: [J. Erickson, *Algorithms*, 1st paperback edition, 2019 (Chapter 6, Exercise 5(c),
p. 246)][erickson2019algorithms] (not read; unverified), for the statement on a finite graph; the
proof, which allows an infinite vertex set, is derived here. -/
theorem IsTree.isBridge_iff_edgeSet_between_rootedSubtree_eq (hT : T.IsTree) (hTG : T ≤ G)
    (huv : T.Adj u v) (hparent : v ∈ T.rootedSubtree r u) :
    G.IsBridge s(u, v) ↔
      (G.between (T.rootedSubtree r v) (T.rootedSubtree r v)ᶜ).edgeSet = {s(u, v)} := by
  have hconn := hT.connected.preconnected
  have hv := hconn.self_mem_rootedSubtree r v
  have hu := notMem_rootedSubtree_of_mem hT.isAcyclic huv hparent
  have hle : T.deleteEdges {s(u, v)} ≤ G.deleteEdges {s(u, v)} := deleteEdges_mono hTG
  rw [isBridge_iff]
  constructor
  · intro h
    -- An edge `xy` with `x ∈ T_v`, `y ∉ T_v` and `xy ≠ uv` would join `v` to `u` without `uv`,
    -- through `x`, `y` and the root.
    have key : ∀ x ∈ T.rootedSubtree r v, ∀ y ∉ T.rootedSubtree r v, G.Adj x y →
        s(x, y) = s(u, v) := fun x hx y hy hxy => by
      by_contra hne
      have hxv := reachable_deleteEdges_of_mem_rootedSubtree hT.isAcyclic huv hparent hx
      have hyr := reachable_deleteEdges_of_notMem_rootedSubtree hconn u hy
      have hur := reachable_deleteEdges_of_notMem_rootedSubtree hconn u hu
      have hyx : (G.deleteEdges {s(u, v)}).Adj y x := (deleteEdges_adj.mpr ⟨hxy, hne⟩).symm
      exact h (((hur.trans hyr.symm).mono hle).trans (hyx.reachable.trans (hxv.mono hle)))
    ext e
    induction e with
    | h x y =>
      rw [mem_edgeSet, between_adj, Set.mem_singleton_iff]
      refine ⟨?_, fun he => ?_⟩
      · rintro ⟨hxy, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩
        · exact key x hx y hy hxy
        · exact Sym2.eq_swap.trans (key y hy x hx hxy.symm)
      · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hTG huv, Or.inr ⟨hu, hv⟩⟩
        · exact ⟨(hTG huv).symm, Or.inl ⟨hv, hu⟩⟩
  · -- A walk from `v` to `u` without `uv` leaves `T_v` by another edge.
    rintro h ⟨p⟩
    obtain ⟨d, -, hd, hd'⟩ := p.reverse.exists_boundary_dart _ hv hu
    have hadj := deleteEdges_adj.mp d.adj
    exact hadj.2 (h.subset (between_adj.mpr ⟨hadj.1, Or.inl ⟨hd, hd'⟩⟩))

end SimpleGraph
