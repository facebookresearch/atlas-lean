/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.DirectedAdjacency
public import CSLibExt.Algorithms.Lean.Graph.Represented.Graph
public import CSLibExt.Algorithms.Lean.Graph.Represented.StdTree
import Mathlib.Tactic

/-!
# From represented graphs to directed adjacency graphs

`DirectedAdjacency V` enumerates every element of its vertex type, so that
type is finite.  A represented graph instead lives inside an arbitrary
vertex type and records its vertices only through its edges.  The bridge
between the two models therefore changes the vertex type: a finite edge-set
graph `G` becomes a directed adjacency graph on the subtype
`{v // v ∈ dVs G}` of vertices that some edge touches.

That choice is exact about edges, walks of every length, and reachability,
and the theorems below state those correspondences in both directions.
It also records what the represented model never had.  A vertex that no
edge touches isn't in the subtype at all, so a key stored in an adjacency
map with an empty neighbourhood disappears unless another vertex has an
edge to it.  Parallel edges don't reappear either, because there weren't
any: every adjacency list produced here is duplicate-free.

## What computes and what doesn't

`toDirectedAdjacency`, for a bare finite edge set, is noncomputable, and
not by accident.  A `Set.Finite` proof doesn't carry an enumeration that a
program can read, the vertex type has no decidable equality or order, and
membership in the edge set isn't decidable either.  The definition takes
the vertex list from `Set.Finite.toFinset` and `Finset.toList`, then
filters it with a classical decision procedure.  The resulting order is
whatever those choices produce; no theorem here describes it further.

`PairGraphData.toDirectedAdjacency` inherits that noncomputability.  The
adjacency-map interface has no operation that enumerates stored keys or a
represented set, so even an implementation with a perfectly concrete
storage layout can't hand this module its order through the interface.

`treeToDirectedAdjacency` is the computable version, for the `Std` tree
graphs whose keys, edges, and neighbourhoods really are lists.  Its
vertices are the endpoints of `treeGraphEdges G` in order of first
appearance, with duplicates removed, and its adjacency list at a vertex is
that vertex's stored neighbourhood list, unchanged.  Decidable equality
on vertices does the deduplication; the `Inhabited V` argument is there
only because `treePairGraph`'s total choice operation needs a default.

No running-time bound is proved for any of the three constructions.  In
particular, the edge-set and represented versions carry no computational
content at all.

## References

* [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Pair_Graph`, `dgraph`, `dVs`
  and `reachable`; theory `Vwalk`, `vwalk` and `vwalk_bet`; theory `Pair_Graph_Specs`, locale
  `Pair_Graph_Specs`)][abdulaziz2025graphtraversalafp], for the represented side of the bridge,
  through `Basic` and `Graph`.

The bridge is derived here. The subtype of touched vertices, the three constructions, and the
edge, walk and reachability correspondences relate that model to this development's
`DirectedAdjacency`; none of them is credited to the entry.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.RepresentedGraph

variable {V : Type*}

/-! ## Moving walks and reachability across the subtype

Every construction in this file is pinned down by one fact: its edges are
exactly the edges of the original graph, read through `Subtype.val`.  The
next two lemmas spend that fact once, for an arbitrary directed adjacency
graph on the vertex subtype, so that the three constructions don't each
need their own induction.

The lifting direction needs a little care.  An intermediate vertex of a
chain in `V` is a vertex of the graph because the edge leaving it says so,
while the endpoints are vertices by hypothesis.  Induction on the chain
with the endpoint proof still to come is what makes those two sources of
evidence line up. -/

private theorem reachable_of_edge_iff {G : DGraph V}
    {H : DirectedAdjacency {v // v ∈ dVs G}}
    (hedge : ∀ a b, H.Edge a b ↔ (a.1, b.1) ∈ G) {a b : {v // v ∈ dVs G}} :
    H.Reachable a b ↔ reachable G a.1 b.1 := by
  constructor
  · intro h
    refine ⟨a.2, ?_⟩
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ he ih => exact Relation.ReflTransGen.tail ih ((hedge _ _).mp he)
  · intro h
    have lift : ∀ {u v : V}, Relation.ReflTransGen (fun a b => (a, b) ∈ G) u v →
        ∀ (hu : u ∈ dVs G) (hv : v ∈ dVs G), H.Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
      intro u v huv
      induction huv with
      | refl => intro _ _; exact Relation.ReflTransGen.refl
      | tail _ hbc ih =>
          intro hu _
          exact Relation.ReflTransGen.tail (ih hu (mem_dVs_of_edge_left hbc))
            ((hedge _ _).mpr hbc)
    exact lift h.2 a.2 b.2

private theorem walk_of_edge_iff {G : DGraph V}
    {H : DirectedAdjacency {v // v ∈ dVs G}}
    (hedge : ∀ a b, H.Edge a b ↔ (a.1, b.1) ∈ G) {n : ℕ} {a b : {v // v ∈ dVs G}} :
    DirectedAdjacency.Walk H n a b ↔
      Relation.RelatesInSteps (fun u v => (u, v) ∈ G) a.1 b.1 n := by
  constructor
  · intro h
    exact Relation.RelatesInSteps.map Subtype.val (fun x y he => (hedge x y).mp he) h
  · intro h
    have lift : ∀ {u v : V} {n : ℕ},
        Relation.RelatesInSteps (fun a b => (a, b) ∈ G) u v n →
          ∀ (hu : u ∈ dVs G) (hv : v ∈ dVs G),
            DirectedAdjacency.Walk H n ⟨u, hu⟩ ⟨v, hv⟩ := by
      intro u v n huv
      induction huv with
      | refl => intro _ _; exact Relation.RelatesInSteps.refl _
      | tail _ _ n _ hbc ih =>
          intro hu _
          exact Relation.RelatesInSteps.tail _ _ _ n
            (ih hu (mem_dVs_of_edge_left hbc)) ((hedge _ _).mpr hbc)
    exact lift h a.2 b.2

/-! ## A finite edge set -/

/-- An enumeration of the vertices of a graph whose vertex set is finite:
the list that `Set.Finite.toFinset` and `Finset.toList` choose, with each
entry carrying its membership proof.  This is noncomputable, and its order
isn't specified beyond what `finiteVertexEnumeration_nodup` and
`mem_finiteVertexEnumeration` say. -/
noncomputable def finiteVertexEnumeration {G : DGraph V} (hfin : (dVs G).Finite) :
    List {v // v ∈ dVs G} :=
  hfin.toFinset.toList.attach.map fun x =>
    ⟨x.1, hfin.mem_toFinset.mp (Finset.mem_toList.mp x.2)⟩

/-- The chosen vertex enumeration has no duplicates. -/
theorem finiteVertexEnumeration_nodup {G : DGraph V} (hfin : (dVs G).Finite) :
    (finiteVertexEnumeration hfin).Nodup := by
  apply List.Nodup.map_on
  · intro x _ y _ hxy
    exact Subtype.ext (by simpa using congrArg Subtype.val hxy)
  · exact List.nodup_attach.mpr (Finset.nodup_toList _)

/-- The chosen vertex enumeration contains every represented vertex. -/
theorem mem_finiteVertexEnumeration {G : DGraph V} (hfin : (dVs G).Finite)
    (a : {v // v ∈ dVs G}) : a ∈ finiteVertexEnumeration hfin := by
  unfold finiteVertexEnumeration
  refine List.mem_map.mpr ⟨⟨a.1, ?_⟩, List.mem_attach _ _, Subtype.ext rfl⟩
  exact Finset.mem_toList.mpr (hfin.mem_toFinset.mpr a.2)

/-- A finite edge-set graph as a directed adjacency graph on its represented
vertices.  The vertices are `finiteVertexEnumeration`, and the adjacency
list of a vertex is that enumeration filtered down to its out-neighbours,
using a classical decision procedure for edge membership.

This doesn't compute, and it can't be made to without more data than a
finite set of pairs over an arbitrary vertex type provides.  It assumes no
decidable equality and no order on `V` in exchange. -/
noncomputable def toDirectedAdjacency (G : DGraph V) (hfin : G.Finite) :
    DirectedAdjacency {v // v ∈ dVs G} where
  vertices := finiteVertexEnumeration (finite_dVs_of_finite hfin)
  vertices_nodup := by exact finiteVertexEnumeration_nodup _
  vertices_complete := by exact mem_finiteVertexEnumeration _
  adjacency a := by
    classical
    exact (finiteVertexEnumeration (finite_dVs_of_finite hfin)).filter fun b =>
      (a.1, b.1) ∈ G

/-- The bridge has exactly the original edges: an adjacency edge between
represented vertices is an edge of `G` between the vertices themselves. -/
theorem toDirectedAdjacency_edge_iff {G : DGraph V} (hfin : G.Finite)
    {a b : {v // v ∈ dVs G}} :
    (toDirectedAdjacency G hfin).Edge a b ↔ (a.1, b.1) ∈ G := by
  classical
  unfold DirectedAdjacency.Edge toDirectedAdjacency
  simp only [List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨mem_finiteVertexEnumeration _ b, h⟩⟩

/-- The bridge preserves reachability, including the reason the vertex
hypothesis in `reachable` costs nothing here: both endpoints already carry
proofs that they're vertices, so the reflexive case is included. -/
theorem toDirectedAdjacency_reachable_iff {G : DGraph V} (hfin : G.Finite)
    {a b : {v // v ∈ dVs G}} :
    (toDirectedAdjacency G hfin).Reachable a b ↔ reachable G a.1 b.1 :=
  reachable_of_edge_iff fun _ _ => toDirectedAdjacency_edge_iff hfin

/-- The bridge preserves walks of every exact length, which is stronger
than preserving reachability: shortest-walk lengths cross unchanged. -/
theorem toDirectedAdjacency_walk_iff {G : DGraph V} (hfin : G.Finite)
    {n : ℕ} {a b : {v // v ∈ dVs G}} :
    DirectedAdjacency.Walk (toDirectedAdjacency G hfin) n a b ↔
      Relation.RelatesInSteps (fun u v => (u, v) ∈ G) a.1 b.1 n :=
  walk_of_edge_iff fun _ _ => toDirectedAdjacency_edge_iff hfin

/-- Adjacency lists of the bridge are duplicate-free, since a set of edges
has no parallel edges to repeat. -/
theorem toDirectedAdjacency_adjacency_nodup {G : DGraph V} (hfin : G.Finite)
    (a : {v // v ∈ dVs G}) : ((toDirectedAdjacency G hfin).adjacency a).Nodup := by
  classical
  unfold toDirectedAdjacency
  exact (finiteVertexEnumeration_nodup _).filter _

/-! ## An abstract represented graph -/

section PairGraphBridge

variable {AdjMap VSet : Type*} (P : PairGraphData V AdjMap VSet)

/-- A well-formed, finite represented graph as a directed adjacency graph
on the vertices of its abstraction.  The three hypotheses are exactly the
ones `PairGraphData.digraphAbs_finite` needs: the graph invariant, finitely
many stored neighbourhoods, and finite represented sets.

This is `toDirectedAdjacency` applied to `P.digraphAbs G`, so it doesn't
compute.  The interface offers no way to list keys or set elements, and
pretending otherwise would mean assuming an operation the represented
development deliberately doesn't have.  For a version that runs, see
`treeToDirectedAdjacency`. -/
noncomputable def PairGraphData.toDirectedAdjacency (G : AdjMap)
    (h : P.graphInv G) (hfin : P.finiteGraph G) (hvs : P.finiteVSets) :
    DirectedAdjacency {v // v ∈ dVs (P.digraphAbs G)} :=
  RepresentedGraph.toDirectedAdjacency (P.digraphAbs G) (P.digraphAbs_finite h hfin hvs)

/-- The represented bridge has exactly the edges of the abstraction. -/
theorem PairGraphData.toDirectedAdjacency_edge_iff {G : AdjMap}
    (h : P.graphInv G) (hfin : P.finiteGraph G) (hvs : P.finiteVSets)
    {a b : {v // v ∈ dVs (P.digraphAbs G)}} :
    (P.toDirectedAdjacency G h hfin hvs).Edge a b ↔ (a.1, b.1) ∈ P.digraphAbs G :=
  RepresentedGraph.toDirectedAdjacency_edge_iff _

/-- The represented bridge's edges, read back through the representation:
`b` is adjacent to `a` exactly when `b` lies in the abstraction of the
neighbourhood the map stores (or doesn't store) at `a`. -/
theorem PairGraphData.toDirectedAdjacency_edge_iff_mem_neighb {G : AdjMap}
    (h : P.graphInv G) (hfin : P.finiteGraph G) (hvs : P.finiteVSets)
    {a b : {v // v ∈ dVs (P.digraphAbs G)}} :
    (P.toDirectedAdjacency G h hfin hvs).Edge a b ↔
      b.1 ∈ P.vset.tSet (P.neighb G a.1) := by
  rw [P.toDirectedAdjacency_edge_iff h hfin hvs, ← P.are_connected_abs h]

/-- The represented bridge preserves reachability in the abstraction. -/
theorem PairGraphData.toDirectedAdjacency_reachable_iff {G : AdjMap}
    (h : P.graphInv G) (hfin : P.finiteGraph G) (hvs : P.finiteVSets)
    {a b : {v // v ∈ dVs (P.digraphAbs G)}} :
    (P.toDirectedAdjacency G h hfin hvs).Reachable a b ↔
      reachable (P.digraphAbs G) a.1 b.1 :=
  RepresentedGraph.toDirectedAdjacency_reachable_iff _

/-- The represented bridge preserves walks of every exact length. -/
theorem PairGraphData.toDirectedAdjacency_walk_iff {G : AdjMap}
    (h : P.graphInv G) (hfin : P.finiteGraph G) (hvs : P.finiteVSets)
    {n : ℕ} {a b : {v // v ∈ dVs (P.digraphAbs G)}} :
    DirectedAdjacency.Walk (P.toDirectedAdjacency G h hfin hvs) n a b ↔
      Relation.RelatesInSteps (fun u v => (u, v) ∈ P.digraphAbs G) a.1 b.1 n :=
  RepresentedGraph.toDirectedAdjacency_walk_iff _

/-- Adjacency lists of the represented bridge are duplicate-free. -/
theorem PairGraphData.toDirectedAdjacency_adjacency_nodup {G : AdjMap}
    (h : P.graphInv G) (hfin : P.finiteGraph G) (hvs : P.finiteVSets)
    (a : {v // v ∈ dVs (P.digraphAbs G)}) :
    ((P.toDirectedAdjacency G h hfin hvs).adjacency a).Nodup :=
  RepresentedGraph.toDirectedAdjacency_adjacency_nodup _ a

end PairGraphBridge

/-! ## The computable `Std` tree version

A tree graph carries its edges as a list, so the data in this section needs
no finiteness hypothesis and no classical decision procedure.  It does need
`DecidableEq V` to remove repeated endpoints, on top of the ordering
instances the trees themselves require. -/

section TreeBridge

variable [Ord V] [Std.TransOrd V] [Std.LawfulEqOrd V] [DecidableEq V] [Inhabited V]

private theorem mem_treeVertexList_iff {G : TreeAdjMap V} {x : V} :
    x ∈ ((treeGraphEdges G).flatMap fun e => [e.1, e.2]).dedup ↔
      x ∈ dVs ((treePairGraph V).digraphAbs G) := by
  rw [List.mem_dedup, List.mem_flatMap]
  constructor
  · rintro ⟨e, he, hx⟩
    rw [treeGraph_mem_edges_iff] at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨e.2, Or.inl (by simpa using he)⟩
    · exact ⟨e.1, Or.inr (by simpa using he)⟩
  · rintro ⟨u, h | h⟩
    · exact ⟨(x, u), treeGraph_mem_edges_iff.mpr h, by simp⟩
    · exact ⟨(u, x), treeGraph_mem_edges_iff.mpr h, by simp⟩

/-- A `Std` tree graph as a directed adjacency graph on its represented
vertices, computably.  The vertex list is the endpoints of the stored edge
list in order of first appearance, deduplicated, and each adjacency list
is the stored neighbourhood's own list.

A key stored with an empty neighbourhood isn't a represented vertex, so it
doesn't survive unless some edge points at it.  That's the represented
model's convention, not a loss this function introduces. -/
def treeToDirectedAdjacency (G : TreeAdjMap V) :
    DirectedAdjacency {v // v ∈ dVs ((treePairGraph V).digraphAbs G)} where
  vertices :=
    ((treeGraphEdges G).flatMap fun e => [e.1, e.2]).dedup.attach.map fun x =>
      ⟨x.1, by exact mem_treeVertexList_iff.mp x.2⟩
  vertices_nodup := by
    apply List.Nodup.map_on
    · intro x _ y _ hxy
      exact Subtype.ext (by simpa using congrArg Subtype.val hxy)
    · exact List.nodup_attach.mpr (List.nodup_dedup _)
  vertices_complete := by
    intro a
    exact List.mem_map.mpr
      ⟨⟨a.1, mem_treeVertexList_iff.mpr a.2⟩, List.mem_attach _ _, Subtype.ext rfl⟩
  adjacency a := (treeNeighb G a.1).toList.attach.map fun x =>
    ⟨x.1, by
      exact mem_dVs_of_edge_right
        (treePairGraph_mem_digraphAbs.mpr (Std.ExtTreeSet.mem_toList.mp x.2))⟩

/-- Forgetting the membership proofs, the computable bridge's vertex list is
the deduplicated list of edge endpoints.  This is what makes the order a
statement rather than a comment about the definition. -/
theorem treeToDirectedAdjacency_vertices_map_val (G : TreeAdjMap V) :
    (treeToDirectedAdjacency G).vertices.map Subtype.val =
      ((treeGraphEdges G).flatMap fun e => [e.1, e.2]).dedup := by
  simp [treeToDirectedAdjacency]

/-- Forgetting the membership proofs, an adjacency list of the computable
bridge is exactly the stored neighbourhood's list, in the stored order. -/
theorem treeToDirectedAdjacency_adjacency_map_val (G : TreeAdjMap V)
    (a : {v // v ∈ dVs ((treePairGraph V).digraphAbs G)}) :
    ((treeToDirectedAdjacency G).adjacency a).map Subtype.val =
      (treeNeighb G a.1).toList := by
  simp [treeToDirectedAdjacency]

/-- The computable bridge's edges are membership in the stored
neighbourhood, with a missing key read as the empty neighbourhood. -/
theorem treeToDirectedAdjacency_edge_iff_mem_treeNeighb (G : TreeAdjMap V)
    {a b : {v // v ∈ dVs ((treePairGraph V).digraphAbs G)}} :
    (treeToDirectedAdjacency G).Edge a b ↔ b.1 ∈ treeNeighb G a.1 := by
  unfold DirectedAdjacency.Edge treeToDirectedAdjacency
  simp only [List.mem_map, List.mem_attach, true_and]
  constructor
  · rintro ⟨x, hx⟩
    have hval : x.1 = b.1 := by simpa using congrArg Subtype.val hx
    rw [← hval]
    exact Std.ExtTreeSet.mem_toList.mp x.2
  · intro h
    exact ⟨⟨b.1, Std.ExtTreeSet.mem_toList.mpr h⟩, Subtype.ext rfl⟩

/-- The computable bridge has exactly the edges of the abstraction, which
is the same statement `toDirectedAdjacency_edge_iff` makes for the
classical version.  The two bridges therefore agree about edges and
differ only in what they can tell you about order. -/
theorem treeToDirectedAdjacency_edge_iff (G : TreeAdjMap V)
    {a b : {v // v ∈ dVs ((treePairGraph V).digraphAbs G)}} :
    (treeToDirectedAdjacency G).Edge a b ↔
      (a.1, b.1) ∈ (treePairGraph V).digraphAbs G := by
  rw [treeToDirectedAdjacency_edge_iff_mem_treeNeighb,
    treePairGraph_mem_digraphAbs]

/-- The computable bridge preserves reachability. -/
theorem treeToDirectedAdjacency_reachable_iff (G : TreeAdjMap V)
    {a b : {v // v ∈ dVs ((treePairGraph V).digraphAbs G)}} :
    (treeToDirectedAdjacency G).Reachable a b ↔
      reachable ((treePairGraph V).digraphAbs G) a.1 b.1 :=
  reachable_of_edge_iff fun _ _ => treeToDirectedAdjacency_edge_iff G

/-- The computable bridge preserves walks of every exact length. -/
theorem treeToDirectedAdjacency_walk_iff (G : TreeAdjMap V)
    {n : ℕ} {a b : {v // v ∈ dVs ((treePairGraph V).digraphAbs G)}} :
    DirectedAdjacency.Walk (treeToDirectedAdjacency G) n a b ↔
      Relation.RelatesInSteps (fun u v => (u, v) ∈ (treePairGraph V).digraphAbs G)
        a.1 b.1 n :=
  walk_of_edge_iff fun _ _ => treeToDirectedAdjacency_edge_iff G

/-- Adjacency lists of the computable bridge are duplicate-free, because a
stored neighbourhood is a set. -/
theorem treeToDirectedAdjacency_adjacency_nodup (G : TreeAdjMap V)
    (a : {v // v ∈ dVs ((treePairGraph V).digraphAbs G)}) :
    ((treeToDirectedAdjacency G).adjacency a).Nodup := by
  unfold treeToDirectedAdjacency
  apply List.Nodup.map_on
  · intro x _ y _ hxy
    exact Subtype.ext (by simpa using congrArg Subtype.val hxy)
  · exact List.nodup_attach.mpr
      ((treeNeighb G a.1).distinct_toList.imp fun {x y} hxy hEq =>
        hxy (by simp [hEq]))

/-- The computable and classical bridges out of a tree graph have the same
edges.  They needn't list vertices or neighbours in the same order, and
this theorem doesn't claim that they do. -/
theorem treeToDirectedAdjacency_semanticEquivalent (G : TreeAdjMap V) :
    DirectedAdjacency.SemanticallyEquivalent (treeToDirectedAdjacency G)
      (toDirectedAdjacency ((treePairGraph V).digraphAbs G)
        treePairGraph_digraphAbs_finite) := by
  intro a b
  rw [treeToDirectedAdjacency_edge_iff, toDirectedAdjacency_edge_iff]

end TreeBridge

end Cslib.Algorithms.Lean.RepresentedGraph
