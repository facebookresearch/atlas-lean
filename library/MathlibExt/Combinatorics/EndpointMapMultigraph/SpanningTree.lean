/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import MathlibExt.Combinatorics.EndpointMapMultigraph.OrientedIncidence

/-!
# Spanning trees of finite multigraphs

For a multigraph given by endpoint maps `end₁ end₂ : E → V` (see
`MathlibExt.Combinatorics.EndpointMapMultigraph`), a finite edge set `t` is a spanning tree,
`EndpointMapMultigraph.IsSpanningTree end₁ end₂ t`, when three conditions hold:

* the simple graph that the edges of `t` induce on all of `V`, the `underlyingGraph` of the
  endpoint maps restricted to `t`, is a tree (`SimpleGraph.IsTree`), so `V` is nonempty;
* no edge of `t` is a loop;
* no two distinct edges of `t` join the same two vertices.

A loop is a cycle of a multigraph, and so is a pair of parallel edges; every longer cycle runs
through distinct vertices and is a cycle of the underlying simple graph. The three conditions
therefore say that the edges of `t` connect all of `V` and contain no cycle. On a single vertex
the empty edge set is the only spanning tree, since every edge there is a loop.

`EndpointMapMultigraph.spanningTrees` is the finite set of spanning trees when `E` is finite,
and `EndpointMapMultigraph.exists_isSpanningTree` shows that a connected multigraph with
finitely many edges has a spanning tree: the edges that realize the edges of a spanning tree of
`underlyingGraph end₁ end₂` (`SimpleGraph.Connected.exists_isTree_le`), one for each, form one.

## References

* [I. Benjamini, R. Lyons, Y. Peres and O. Schramm, *Uniform spanning forests*
  (authors' version of 27 January 2009, §2, p. 5, and §3, p. 7)][benjamini2009forests]
-/

@[expose] public section

namespace EndpointMapMultigraph

variable {V E : Type*}

/-- **Spanning tree of a multigraph.** Let $V$ and $E$ be sets and let
$\mathrm{end}_1, \mathrm{end}_2 \colon E \to V$ be maps, read as the undirected multigraph on
$V$ whose edges are the elements of $E$, the edge $e$ joining $\mathrm{end}_1(e)$ and
$\mathrm{end}_2(e)$: distinct edges may join the same two vertices, and $e$ is a loop when
$\mathrm{end}_1(e) = \mathrm{end}_2(e)$. A finite set $t \subseteq E$ is a spanning tree when the
following three conditions hold.

1. The simple graph on $V$ in which two distinct vertices $u$ and $v$ are adjacent exactly when
   some $e \in t$ has the endpoints $u$ and $v$, in either order, is a tree: $V$ is nonempty,
   any two vertices of $V$ are joined by a walk in this graph, and it has no cycle.
2. No edge of $t$ is a loop: $\mathrm{end}_1(e) \ne \mathrm{end}_2(e)$ for every $e \in t$.
3. No two distinct edges of $t$ have the same endpoints: if $e, f \in t$ and the unordered pairs
   $\{\mathrm{end}_1(e), \mathrm{end}_2(e)\}$ and $\{\mathrm{end}_1(f), \mathrm{end}_2(f)\}$ are
   equal, then $e = f$.

Source: derived here, after [I. Benjamini, R. Lyons, Y. Peres and O. Schramm, *Uniform spanning
forests* (authors' version of 27 January 2009, §2, p. 5)][benjamini2009forests]. -/
def IsSpanningTree (end₁ end₂ : E → V) (t : Finset E) : Prop :=
  (underlyingGraph (fun e : t => end₁ e) (fun e : t => end₂ e)).IsTree ∧
    (∀ e ∈ t, end₁ e ≠ end₂ e) ∧ Set.InjOn (fun e => s(end₁ e, end₂ e)) t

/-- **The spanning trees of a finite multigraph.** Let $V$ be a set, let $E$ be a finite set and
let $\mathrm{end}_1, \mathrm{end}_2 \colon E \to V$ be maps, read as the undirected multigraph on
$V$ whose edges are the elements of $E$, the edge $e$ joining $\mathrm{end}_1(e)$ and
$\mathrm{end}_2(e)$. Its set of spanning trees is the finite set of all $t \subseteq E$ such that
the simple graph on $V$ in which two distinct vertices are adjacent exactly when some edge of $t$
joins them is a tree ($V$ is nonempty, any two vertices are joined by a walk in it, and it has no
cycle), no $e \in t$ has $\mathrm{end}_1(e) = \mathrm{end}_2(e)$, and no two distinct edges of $t$
have the same unordered pair of endpoints.

Source: derived here, after [I. Benjamini, R. Lyons, Y. Peres and O. Schramm, *Uniform spanning
forests* (authors' version of 27 January 2009, §2, p. 5)][benjamini2009forests]. -/
noncomputable def spanningTrees [Fintype E] (end₁ end₂ : E → V) : Finset (Finset E) := by
  classical
  exact Finset.univ.filter (IsSpanningTree end₁ end₂)

@[simp]
theorem mem_spanningTrees [Fintype E] {end₁ end₂ : E → V} {t : Finset E} :
    t ∈ spanningTrees end₁ end₂ ↔ IsSpanningTree end₁ end₂ t := by
  classical
  simp [spanningTrees]

/-- **A connected multigraph with finitely many edges has a spanning tree.** Let $V$ be a set,
let $E$ be a finite set and let $\mathrm{end}_1, \mathrm{end}_2 \colon E \to V$ be maps, read as
the undirected multigraph on $V$ whose edges are the elements of $E$, the edge $e$ joining
$\mathrm{end}_1(e)$ and $\mathrm{end}_2(e)$. Assume that it is connected: $V$ is nonempty, and
any two vertices are joined by a walk along its edges. Then some $t \subseteq E$ is a spanning
tree: the simple graph on $V$ in which two distinct vertices are adjacent exactly when some edge
of $t$ joins them is a tree, no $e \in t$ has $\mathrm{end}_1(e) = \mathrm{end}_2(e)$, and no two
distinct edges of $t$ have the same unordered pair of endpoints.

Source: [I. Benjamini, R. Lyons, Y. Peres and O. Schramm, *Uniform spanning forests*
(authors' version of 27 January 2009, §3, p. 7)][benjamini2009forests], for connected graphs;
the case of finitely many edges, with spanning trees in the sense above, is derived here. -/
theorem exists_isSpanningTree [Finite E] {end₁ end₂ : E → V}
    (hconn : (underlyingGraph end₁ end₂).Connected) : ∃ t, IsSpanningTree end₁ end₂ t := by
  classical
  have := Fintype.ofFinite E
  obtain ⟨T, hle, hT⟩ := hconn.exists_isTree_le
  -- Every edge of `T` is the endpoint pair of some edge of the multigraph.
  have hreal : ∀ s ∈ T.edgeSet, ∃ e : E, s(end₁ e, end₂ e) = s := by
    intro s hs
    induction s using Sym2.ind with
    | _ u v =>
      obtain ⟨-, e, he⟩ := (underlyingGraph_adj end₁ end₂).1 (hle ((T.mem_edgeSet).1 hs))
      rcases he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact ⟨e, by rw [h₁, h₂]⟩
      · exact ⟨e, by rw [h₁, h₂, Sym2.eq_swap]⟩
  choose pick hpick using hreal
  have pick_congr : ∀ (a b : Sym2 V) (ha : a ∈ T.edgeSet) (hb : b ∈ T.edgeSet), a = b →
      pick a ha = pick b hb := by
    rintro a b ha hb rfl
    rfl
  -- One chosen edge for each edge of `T`.
  let t : Finset E := Finset.univ.filter fun e =>
    ∃ hs : s(end₁ e, end₂ e) ∈ T.edgeSet, pick _ hs = e
  have mem_t : ∀ {e : E}, e ∈ t ↔ ∃ hs : s(end₁ e, end₂ e) ∈ T.edgeSet, pick _ hs = e := by
    intro e
    simp [t]
  have hgraph : underlyingGraph (fun e : t => end₁ e) (fun e : t => end₂ e) = T := by
    ext u v
    rw [underlyingGraph_adj]
    constructor
    · rintro ⟨-, ⟨e, he⟩, h⟩
      obtain ⟨hs, -⟩ := mem_t.1 he
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (T.mem_edgeSet).1 hs
      · exact T.adj_symm ((T.mem_edgeSet).1 hs)
    · intro h
      have hs : s(u, v) ∈ T.edgeSet := (T.mem_edgeSet).2 h
      have hends := hpick _ hs
      have hs' : s(end₁ (pick _ hs), end₂ (pick _ hs)) ∈ T.edgeSet := by
        rw [hends]
        exact hs
      refine ⟨T.ne_of_adj h, ⟨pick _ hs, mem_t.2 ⟨hs', pick_congr _ _ _ _ hends⟩⟩, ?_⟩
      rcases Sym2.eq_iff.1 hends with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact Or.inl ⟨h₁, h₂⟩
      · exact Or.inr ⟨h₁, h₂⟩
  refine ⟨t, hgraph ▸ hT, ?_, ?_⟩
  · intro e he hloop
    obtain ⟨hs, -⟩ := mem_t.1 he
    exact T.not_isDiag_of_mem_edgeSet hs (Sym2.mk_isDiag_iff.2 hloop)
  · intro e he f hf hef
    obtain ⟨hse, hpe⟩ := mem_t.1 (Finset.mem_coe.1 he)
    obtain ⟨hsf, hpf⟩ := mem_t.1 (Finset.mem_coe.1 hf)
    rw [← hpe, ← hpf]
    exact pick_congr _ _ _ _ hef

end EndpointMapMultigraph
