/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.PNat.Basic

/-!
# Tree-depth by vertex removal

Bojańczyk and Klin define the graphs of tree-depth at most `k`, for integers `k ≥ 1`, by induction
on `k`: a graph has tree-depth at most `1` if it has no edges, and, for `k > 1`, tree-depth at most
`k` if it has a vertex whose removal leaves only connected components of tree-depth at most `k - 1`.
This module records that notion as the predicate
`MathlibExt.Combinatorics.Graph.HasVertexRemovalTreeDepthAtMost`, for undirected graphs without
parallel edges, loops allowed, on any vertex type, and positive integers `k : ℕ+`, with its two
defining clauses `MathlibExt.Combinatorics.Graph.hasVertexRemovalTreeDepthAtMost_one_iff` and
`MathlibExt.Combinatorics.Graph.hasVertexRemovalTreeDepthAtMost_add_one_iff`.

## Implementation notes

A graph on `V` is given by its set `E : Set (Sym2 V)` of edges, unordered pairs of vertices; the
pair `s(v, v)` is a loop at `v`. A loop is an edge: a graph with a loop does not have tree-depth at
most `1`, and each connected component is taken with all the edges of the graph between its
vertices, its loops included (the preimage of the edge set under `Sym2.map` of the inclusion).
Connected components are those of `SimpleGraph.fromEdgeSet E`, which leaves out the loops, since a
loop joins no two distinct vertices.

The vertex is removed once from the whole graph, even when the graph is disconnected. In the usual
tree-depth, the tree-depth of a disconnected graph is the maximum of the tree-depths of its
connected components, and a vertex is removed only from a connected graph ([Nešetřil and Ossona de
Mendez, *On low tree-depth decompositions* (§1, Definition 1 and TD4)][nesetril2014lowtreedepth]).
The two notions differ: in the usual sense, two disjoint edges have tree-depth `2`, the tree-depth
of a single edge, but they do not have tree-depth at most `2` in the sense recorded here. A graph
with no vertices has tree-depth at most `1` here, and not tree-depth at most `k` for any `k > 1`,
since it has no vertex to remove.

The induction runs over `k : ℕ+` with `PNat.recOn`, so that `k` ranges over the positive
integers.

## References

* [M. Bojańczyk and B. Klin, *Polyregular functions on unordered trees of bounded height*
  (§7, Definition 7.1)][bojanczyk2023polyregular]
* [J. Nešetřil and P. Ossona de Mendez, *On low tree-depth decompositions*
  (§1, Definition 1 and TD4)][nesetril2014lowtreedepth]
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Graph

universe u

/-- **Tree-depth bound by vertex removal.** Let $G$ be a graph on a set $V$ of vertices:
undirected and without parallel edges, with loops allowed, given by its set $E$ of edges, each an
unordered pair $\{u, w\}$ of vertices, a loop when $u = w$; that is, a structure with universe $V$
and one symmetric binary relation, adjacency. For integers $k \ge 1$, the property that $G$ has
*tree-depth at most $k$* is defined by induction on $k$. The graph $G$ has tree-depth at most $1$
if it has no edges, loops included. For $k > 1$, it has tree-depth at most $k$ if it has a vertex
$v$ such that, after removing $v$, every connected component of the remaining graph, with all the
edges of $G$ between its vertices, loops included, has tree-depth at most $k - 1$; two vertices
lie in the same connected component when a path of edges joins them. The vertex $v$ is chosen
once for the whole graph, even when the graph is disconnected.

Source: [M. Bojańczyk and B. Klin, *Polyregular functions on unordered trees of bounded height*
(§7, first paragraph, and Definition 7.1)][bojanczyk2023polyregular], where the graphs are
undirected and without parallel edges, and the case $k = 1$ is written as tree-depth $k = 1$. -/
def HasVertexRemovalTreeDepthAtMost {V : Type u} (E : Set (Sym2 V)) (k : ℕ+) : Prop :=
  PNat.recOn k (p := fun _ => (W : Type u) → Set (Sym2 W) → Prop)
    (fun _ F => F = ∅)
    (fun _ ih W F => ∃ v : W,
      ∀ c : (SimpleGraph.fromEdgeSet
          (Sym2.map ((↑) : ({v}ᶜ : Set W) → W) ⁻¹' F)).ConnectedComponent,
        ih c.supp (Sym2.map ((↑) : c.supp → ({v}ᶜ : Set W)) ⁻¹'
          (Sym2.map ((↑) : ({v}ᶜ : Set W) → W) ⁻¹' F)))
    V E

-- The clause for `k = 1` of `HasVertexRemovalTreeDepthAtMost`: no edges, loops included.
theorem hasVertexRemovalTreeDepthAtMost_one_iff {V : Type u} (E : Set (Sym2 V)) :
    HasVertexRemovalTreeDepthAtMost E 1 ↔ E = ∅ :=
  Iff.rfl

-- The clause for `k + 1` of `HasVertexRemovalTreeDepthAtMost`: a vertex whose removal leaves only
-- connected components of tree-depth at most `k`, each with the edges between its vertices.
theorem hasVertexRemovalTreeDepthAtMost_add_one_iff {V : Type u} (E : Set (Sym2 V)) (k : ℕ+) :
    HasVertexRemovalTreeDepthAtMost E (k + 1) ↔
      ∃ v : V, ∀ c : (SimpleGraph.fromEdgeSet
          (Sym2.map ((↑) : ({v}ᶜ : Set V) → V) ⁻¹' E)).ConnectedComponent,
        HasVertexRemovalTreeDepthAtMost (Sym2.map ((↑) : c.supp → ({v}ᶜ : Set V)) ⁻¹'
          (Sym2.map ((↑) : ({v}ᶜ : Set V) → V) ⁻¹' E)) k := by
  unfold HasVertexRemovalTreeDepthAtMost
  rw [PNat.recOn_succ]

end MathlibExt.Combinatorics.Graph
