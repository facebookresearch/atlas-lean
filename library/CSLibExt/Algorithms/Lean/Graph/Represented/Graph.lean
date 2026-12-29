/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`thys/Graph_Algorithms/Pair_Graph.thy`, `thys/Graph_Algorithms/Vwalk.thy`,
`thys/Graph_Algorithms/Pair_Graph_Specs.thy` and
`thys/Graph_Algorithms/More_Lists.thy` (Archive of Formal Proofs, entry
`Elementary Graph Traversal Algorithms`,
https://www.isa-afp.org/entries/Graph_Algorithms.html):
Copyright (c) 2004, Gerwin Klein, Tobias Nipkow, Lawrence C. Paulson
Copyright (c) 2004, contributing authors (see author notice in individual files)
All rights reserved.
Licensed under the BSD License of the Archive of Formal Proofs
(https://isa-afp.org/LICENSE).
Authors: Mohammad Abdulaziz (the entry metadata dates the entry 2025-01-14)

`thys/Graph_Theory/Rtrancl_On.thy` (Archive of Formal Proofs, entry `Graph Theory`,
https://www.isa-afp.org/entries/Graph_Theory.html), for `RtranclOn` and `symcl`:
Copyright (c) 2004, Gerwin Klein, Tobias Nipkow, Lawrence C. Paulson
Copyright (c) 2004, contributing authors (see author notice in individual files)
All rights reserved.
Licensed under the BSD License of the Archive of Formal Proofs
(https://isa-afp.org/LICENSE).
Authors: Lars Noschinski and René Neumann, as the file header names them; that header
carries no year
-/

module

public import CSLibExt.Algorithms.Lean.Graph.Represented.Basic
public import Mathlib.Data.List.Chain
public import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-!
# Represented directed graphs: walks, reachability and adjacency maps

This module proves the theory of the definitions in `Basic`. It covers the vertices and
neighbourhoods of an abstract pair graph, walks as explicit lists of vertices,
reachability, trails and cycle removal, and then the abstraction theorems that connect
an adjacency map to the abstract graph it represents. A `Finset`-valued instance at the
end shows that the interfaces aren't vacuous.

## What the model does and doesn't assume

The vertex type `V` stays unrestricted throughout: it may be infinite, and no theorem
here asks for decidable equality, hashing or an order on it, except in the concrete
`Finset` instance, which says so in its own signature. Abstract graphs may have
infinitely many edges too. Finiteness enters as hypotheses about one represented graph:
`PairGraphData.digraphAbs_finite` derives finitely many abstract edges from the graph
invariant, finitely many stored neighbourhoods and finite vertex sets, and
`PairGraphData.finite_vertices` reads the same hypotheses as finitely many vertices.

Isolated vertices don't exist in this model, and several statements look the way they do
because of that. Vertices are exactly the endpoints of edges (`dVs_eq`), a graph has
vertices exactly when it has edges (`dVs_eq_empty_iff`), and the chain characterization
of walks (`vwalk_iff_isChain`) needs a vertex condition that a bare `List.IsChain` hasn't
got: `IsChain` accepts every singleton, while `VWalk` rejects a singleton naming a
vertex that no edge touches. Likewise, reachability carries a vertex hypothesis, so a
vertex outside the graph doesn't reach itself.

No interface enumerates neighbours, and `sel` may return any element of a nonempty
neighbourhood. The abstraction theorems therefore speak about sets of edges, never about
a neighbour order, and a tree, hash table or list implementation that discharges the
same specification fields inherits them unchanged.

## Main results

* `vwalk_iff_isChain` and `vwalk_iff_edgesOfWalk`: a walk is a chain of edges through
  vertices of the graph, equivalently a list whose consecutive pairs are edges and whose
  vertices lie in the graph. Append, prefix, suffix and infix facts come from these
  bridges.
* `reachable_iff_exists_vwalkBet`, `reachable1_iff_exists_vwalkBet` and
  `reachable_exists_distinct_vwalkBet`: reachability is the existence of a walk, of a
  walk with at least one edge in the one-or-more-step case, and always of a walk with no
  repeated vertex.
* `VWalkBet.exists_distinct` and `vwalk_remove_cycle`: cycle removal, as an existential
  that keeps the subset and length information. The interior form is the one to use when
  an edge has to survive, since a distinct closed walk between equal endpoints is a
  singleton.
* `PairGraphData.are_connected_abs`, `PairGraphData.neighbourhood_abs`,
  `PairGraphData.digraph_abs_insert`, `PairGraphData.graphInv_addEdge` and
  `PairGraphData.graphInv_deleteEdge`: under the graph invariant, represented
  neighbourhoods abstract to abstract neighbourhoods, adding an edge inserts exactly
  that edge into the abstract graph, and both edge operations keep the map well formed.
  `PairGraphData.digraph_abs_delete` is the matching deletion equation.

## Conventions

Endpoint lemmas use `List.head?` and `List.getLast?`, or an explicit nonemptiness proof
with `List.head` and `List.getLast`, rather than inventing a default vertex: `Basic`
states `VWalkBet` with options, since Lean types aren't inhabited in general.
`RtranclOn` keeps the domain-restricted reflexive-transitive closure as an inductive
predicate, and `reachable_iff_rtranclOn` proves that it agrees with `reachable` on
`dVs G`, where every edge leaving the vertex set also lands in it. The adjacency-map
section works with an explicit `P : PairGraphData V AdjMap VSet`, because the interfaces
are structures rather than typeclasses.

The `Finset` instance at the end, `finsetPairGraph`, shows inhabitation and nothing
more. The packaged graph is noncomputable, it needs `DecidableEq V` and `Inhabited V`,
and that section explains why it isn't an executable implementation.

## References

* [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Pair_Graph`, `dVs_eq` and
  `finite_vertices_iff`; theory `Vwalk`, `reachable_vwalk_bet_iff`, `vwalk_remove_cycleE` and
  `distinct_vwalk_bets_finite`; theory `Pair_Graph_Specs`, `are_connected_abs`,
  `neighbourhood_abs`, `digraph_abs_insert` and `digraph_abs_delete`; theory `More_Lists`,
  `list_2_preds` and `list_inter_mem_iff`)][abdulaziz2025graphtraversalafp].

* [L. Noschinski and R. Neumann, *Graph Theory* (theory `Rtrancl_On`, `rtrancl_on`, `symcl`,
  `rtrancl_on_induct` and `converse_rtrancl_on_induct`)][noschinskiNeumannGraphTheory], for the
  domain-restricted closure and the symmetric closure.

Adapted declarations name the corresponding source declaration, so a reader can compare
statements; where this module changes the form or assembles a statement the source doesn't make,
the docstring says so. The `Finset` instance at the end is derived here. Isabelle automation
packaging, such as simplification bundles and introduction and elimination rules that exist only
to feed `auto`, isn't reproduced; the mathematical content those rules served is stated
directly.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.RepresentedGraph

section AbstractGraph

variable {V : Type*} {G H : DGraph V} {u v w x y : V}

/-! ## Vertices of an abstract graph -/

/-- `v` is a vertex of `G` exactly when some edge of `G` leaves or enters `v`. This is the
definition of `dVs`, named so proofs can cite it. -/
theorem mem_dVs_iff : v ∈ dVs G ↔ ∃ u, (v, u) ∈ G ∨ (u, v) ∈ G :=
  Iff.rfl

/-- The source of an edge is a vertex.  This is the first half of Isabelle's
`dVsI`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Pair_Graph`,
`dVsI`)][abdulaziz2025graphtraversalafp]. -/
theorem mem_dVs_of_edge_left (h : (u, v) ∈ G) : u ∈ dVs G :=
  ⟨v, Or.inl h⟩

/-- The target of an edge is a vertex, the second half of `dVsI`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Pair_Graph`,
`dVsI`)][abdulaziz2025graphtraversalafp]. -/
theorem mem_dVs_of_edge_right (h : (u, v) ∈ G) : v ∈ dVs G :=
  ⟨u, Or.inr h⟩

/-- The first component of an edge of `G` is a vertex of `G`, for an edge that hasn't been split
into a pair. This is Isabelle's `dVsI'`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Pair_Graph`,
`dVsI'`)][abdulaziz2025graphtraversalafp]. -/
theorem fst_mem_dVs {e : V × V} (h : e ∈ G) : e.1 ∈ dVs G :=
  ⟨e.2, Or.inl (by simpa using h)⟩

/-- The second component of an edge of `G` is a vertex of `G`. This is the other half of Isabelle's
`dVsI'`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Pair_Graph`,
`dVsI'`)][abdulaziz2025graphtraversalafp]. -/
theorem snd_mem_dVs {e : V × V} (h : e ∈ G) : e.2 ∈ dVs G :=
  ⟨e.1, Or.inr (by simpa using h)⟩

/-- `v` isn't a vertex of `G` exactly when no edge of `G` leaves or enters it. This packages the
negative half of Isabelle's `in_dVsE`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Pair_Graph`,
`in_dVsE`)][abdulaziz2025graphtraversalafp]. -/
theorem not_mem_dVs_iff : v ∉ dVs G ↔ ∀ u, (v, u) ∉ G ∧ (u, v) ∉ G := by
  simp [dVs]

/-- The empty graph has no vertices. There's no way to record an isolated vertex, so this isn't a
convention about the empty case alone.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Pair_Graph`,
`dVs_empty`)][abdulaziz2025graphtraversalafp]. -/
@[simp]
theorem dVs_empty : dVs (∅ : DGraph V) = ∅ := by
  ext v
  simp [dVs]

/-- Isabelle's `dVs_empty_iff`: vertices exist exactly when edges do, since
the model has no isolated vertices.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Pair_Graph`,
`dVs_empty_iff`)][abdulaziz2025graphtraversalafp]. -/
theorem dVs_eq_empty_iff : dVs G = ∅ ↔ G = ∅ := by
  constructor
  · intro h
    ext ⟨a, b⟩
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hab
    have := mem_dVs_of_edge_left hab
    rw [h] at this
    exact this
  · rintro rfl
    exact dVs_empty

/-- The vertices of `G` are the sources of its edges together with their targets: `dVs G = Prod.fst
'' G ∪ Prod.snd '' G`. This is Isabelle's `dVs_eq`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Pair_Graph`,
`dVs_eq`)][abdulaziz2025graphtraversalafp]. -/
theorem dVs_eq : dVs G = Prod.fst '' G ∪ Prod.snd '' G := by
  ext v
  constructor
  · rintro ⟨u, h | h⟩
    · exact Or.inl ⟨(v, u), h, rfl⟩
    · exact Or.inr ⟨(u, v), h, rfl⟩
  · rintro (⟨⟨a, b⟩, h, rfl⟩ | ⟨⟨a, b⟩, h, rfl⟩)
    · exact mem_dVs_of_edge_left h
    · exact mem_dVs_of_edge_right h

/-- The vertices of a union of two graphs are the union of their vertex sets. This is Isabelle's
`dVs_union_distr`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Pair_Graph`,
`dVs_union_distr`)][abdulaziz2025graphtraversalafp]. -/
theorem dVs_union : dVs (G ∪ H) = dVs G ∪ dVs H := by
  ext v
  simp [dVs]
  aesop

/-- The vertices of an indexed union of graphs are the indexed union of their vertex sets. This is
Isabelle's `dVs_union_big_distr`; `dVs_sUnion` is the form over a set of graphs.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Pair_Graph`,
`dVs_union_big_distr`)][abdulaziz2025graphtraversalafp]. -/
theorem dVs_iUnion {ι : Type*} (G : ι → DGraph V) :
    dVs (⋃ i, G i) = ⋃ i, dVs (G i) := by
  ext v
  simp [dVs]
  aesop

/-- The vertices of a union of a set of graphs are the union of their vertex sets, matching
Isabelle's statement of `dVs_union_big_distr`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Pair_Graph`,
`dVs_union_big_distr`)][abdulaziz2025graphtraversalafp]. -/
theorem dVs_sUnion (𝒢 : Set (DGraph V)) : dVs (⋃₀ 𝒢) = ⋃₀ (dVs '' 𝒢) := by
  ext v
  simp [dVs]
  aesop

/-- Adding edges can only add vertices: `G ⊆ H` gives `dVs G ⊆ dVs H`. This is Isabelle's
`dVs_subset`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Pair_Graph`,
`dVs_subset`)][abdulaziz2025graphtraversalafp]. -/
theorem dVs_mono (h : G ⊆ H) : dVs G ⊆ dVs H := by
  rintro v ⟨u, hu | hu⟩
  · exact ⟨u, Or.inl (h hu)⟩
  · exact ⟨u, Or.inr (h hu)⟩

/-- A graph whose only edge is `(x, y)` has exactly the vertices `{x, y}`, which is a singleton
when the edge is a self-loop. -/
theorem dVs_singleton_pair : dVs ({(x, y)} : DGraph V) = {x, y} := by
  ext v
  simp [dVs]
  aesop

/-- Inserting the edge `(x, y)` gives the vertex set `{x, y} ∪ dVs G`. Isabelle states `dVs_insert`
as an elimination rule for its automation; the equation carries the same information and is
easier to rewrite with.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Pair_Graph`,
`dVs_insert`)][abdulaziz2025graphtraversalafp]. -/
theorem dVs_insert : dVs (insert (x, y) G) = {x, y} ∪ dVs G := by
  rw [← Set.singleton_union, dVs_union, dVs_singleton_pair]

/-- `v` is a vertex of `insert (x, y) G` exactly when `v = x`, `v = y`, or `v` was already a vertex
of `G`. -/
theorem mem_dVs_insert_iff :
    v ∈ dVs (insert (x, y) G) ↔ v = x ∨ v = y ∨ v ∈ dVs G := by
  rw [dVs_insert]
  simp [or_assoc]

/-- Isabelle's `dVs_swap`: reversing every edge doesn't change the vertices.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Pair_Graph`,
`dVs_swap`)][abdulaziz2025graphtraversalafp]. -/
theorem dVs_swap : dVs (Prod.swap '' G) = dVs G := by
  ext v
  constructor
  · rintro ⟨u, ⟨⟨a, b⟩, hab, h⟩ | ⟨⟨a, b⟩, hab, h⟩⟩
    · simp only [Prod.swap, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact mem_dVs_of_edge_right hab
    · simp only [Prod.swap, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact mem_dVs_of_edge_left hab
  · rintro ⟨u, h | h⟩
    · exact ⟨u, Or.inr ⟨(v, u), h, rfl⟩⟩
    · exact ⟨u, Or.inl ⟨(u, v), h, rfl⟩⟩

/-- For a graph presented as the set of entries of a list of edges, the vertices are the first
components of the list together with its second components. This is Isabelle's `vs_are_gen`,
and `dVs_eq` makes it a rewrite rather than an induction.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Pair_Graph`,
`vs_are_gen`)][abdulaziz2025graphtraversalafp]. -/
theorem vs_are_gen (es : List (V × V)) :
    dVs {e | e ∈ es} = {z | z ∈ es.map Prod.fst} ∪ {z | z ∈ es.map Prod.snd} := by
  rw [dVs_eq]
  ext z
  simp

/-- The vertices of `G` that have an outgoing edge. The name is the source's; a vertex here may
well have incoming edges too.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Pair_Graph`,
`sources`)][abdulaziz2025graphtraversalafp]. -/
def sources (G : DGraph V) : Set V :=
  {u | ∃ v, (u, v) ∈ G}

/-- Vertices with an incoming edge, Isabelle's `sinks`.  The name is the
source's; a vertex here may well have outgoing edges too.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Pair_Graph`,
`sinks`)][abdulaziz2025graphtraversalafp]. -/
def sinks (G : DGraph V) : Set V :=
  {v | ∃ u, (u, v) ∈ G}

/-- Every vertex of `G` has an outgoing edge or an incoming one, and both kinds are vertices: `dVs
G = sources G ∪ sinks G`. -/
theorem dVs_eq_sources_union_sinks : dVs G = sources G ∪ sinks G := by
  ext v
  simp [dVs, sources, sinks]
  aesop

/-- A vertex with an outgoing edge is a vertex of the graph. -/
theorem sources_subset_dVs : sources G ⊆ dVs G := by
  rintro u ⟨v, h⟩
  exact mem_dVs_of_edge_left h

/-- A vertex with an incoming edge is a vertex of the graph. -/
theorem sinks_subset_dVs : sinks G ⊆ dVs G := by
  rintro v ⟨u, h⟩
  exact mem_dVs_of_edge_right h

/-- `G` has finitely many vertices exactly when it has finitely many edges. Both directions matter
downstream: an adjacency map gives finitely many edges and needs vertices, while a vertex bound
is often the hypothesis a caller actually has. This is Isabelle's `finite_vertices_iff`, and it
holds inside an arbitrary vertex type.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Pair_Graph`,
`finite_vertices_iff`)][abdulaziz2025graphtraversalafp]. -/
theorem finite_vertices_iff : (dVs G).Finite ↔ G.Finite := by
  constructor
  · intro h
    apply Set.Finite.subset (h.prod h)
    rintro ⟨a, b⟩ hab
    exact ⟨mem_dVs_of_edge_left hab, mem_dVs_of_edge_right hab⟩
  · intro h
    rw [dVs_eq]
    exact (h.image _).union (h.image _)

/-- Finitely many edges give finitely many vertices. -/
theorem finite_dVs_of_finite (h : G.Finite) : (dVs G).Finite :=
  finite_vertices_iff.mpr h

/-- Finitely many vertices give finitely many edges, since every edge is a pair of vertices. -/
theorem finite_of_finite_dVs (h : (dVs G).Finite) : G.Finite :=
  finite_vertices_iff.mp h

/-! ## Neighbourhoods -/

/-- `v` is in the out-neighbourhood of `u` exactly when `(u, v)` is an edge of `G`. -/
theorem mem_neighbourhood_iff : v ∈ neighbourhood G u ↔ (u, v) ∈ G :=
  Iff.rfl

/-- Every neighbourhood in the empty graph is empty. -/
@[simp]
theorem neighbourhood_empty : neighbourhood (∅ : DGraph V) u = ∅ := rfl

/-- The neighbourhood of `u` in a union of two graphs is the union of its neighbourhoods. This is
Isabelle's `neighoubrhood_union`, with the spelling repaired.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Pair_Graph`,
`neighoubrhood_union`)][abdulaziz2025graphtraversalafp]. -/
theorem neighbourhood_union :
    neighbourhood (G ∪ H) u = neighbourhood G u ∪ neighbourhood H u := rfl

/-- Adding edges can only grow a neighbourhood. -/
theorem neighbourhood_mono (h : G ⊆ H) : neighbourhood G u ⊆ neighbourhood H u :=
  fun _ hv => h hv

/-- A neighbour of any vertex is itself a vertex of the graph. This is Isabelle's
`in_neighbourhood_dVs`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Pair_Graph`,
`in_neighbourhood_dVs`)][abdulaziz2025graphtraversalafp]. -/
theorem mem_dVs_of_mem_neighbourhood (h : v ∈ neighbourhood G u) : v ∈ dVs G :=
  mem_dVs_of_edge_right h

/-- Every neighbourhood sits inside the vertex set. This is Isabelle's `subset_neighbourhood_dVs`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Pair_Graph`,
`subset_neighbourhood_dVs`)][abdulaziz2025graphtraversalafp]. -/
theorem neighbourhood_subset_dVs : neighbourhood G u ⊆ dVs G :=
  fun _ h => mem_dVs_of_mem_neighbourhood h

/-- A nonempty neighbourhood also puts its source in the vertex set.  The ADT
abstraction lemma `neighbourhood_absD` is this fact after unfolding the
representation.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Pair_Graph_Specs`,
`neighbourhood_absD`)][abdulaziz2025graphtraversalafp]; that lemma is the represented form; this
abstract form is stated here. -/
theorem mem_dVs_of_neighbourhood_ne_empty (h : neighbourhood G u ≠ ∅) :
    u ∈ dVs G := by
  obtain ⟨v, hv⟩ := Set.nonempty_iff_ne_empty.mpr h
  exact mem_dVs_of_edge_left hv

/-- Inserting `(x, y)` adds `y` to the neighbourhood of `x` and leaves the rest of that
neighbourhood alone; `neighbourhood_insert_of_ne` covers the other vertices. Two statements
avoid an `if` that would need decidable equality on vertices, which the abstract model doesn't
assume. -/
theorem neighbourhood_insert_self :
    neighbourhood (insert (x, y) G) x = insert y (neighbourhood G x) := by
  ext v
  simp [neighbourhood]

/-- Inserting `(x, y)` doesn't change the neighbourhood of a vertex `u ≠ x`. -/
theorem neighbourhood_insert_of_ne (h : u ≠ x) :
    neighbourhood (insert (x, y) G) u = neighbourhood G u := by
  ext v
  simp [neighbourhood, h]

/-- Removing `(x, y)` from `G` removes `y` from the neighbourhood of `x` and changes nothing else
about that neighbourhood. The equation holds whether or not the edge was present. -/
theorem neighbourhood_diff_singleton_self :
    neighbourhood (G \ {(x, y)}) x = neighbourhood G x \ {y} := by
  ext v
  simp [neighbourhood]

/-- Removing `(x, y)` doesn't change the neighbourhood of a vertex `u ≠ x`. -/
theorem neighbourhood_diff_singleton_of_ne (h : u ≠ x) :
    neighbourhood (G \ {(x, y)}) u = neighbourhood G u := by
  ext v
  simp [neighbourhood, h]

/-! ## The domain-restricted reflexive-transitive closure

This is `rtrancl_on` from `Rtrancl_On.thy`.  A path may only take a step when
the step lands back in the domain, so the predicate isn't the ordinary closure
with its endpoints constrained after the fact: intermediate vertices have to
stay inside too.  On `dVs G` the distinction collapses, which is exactly what
`reachable_iff_rtranclOn` records. -/

/-- The reflexive-transitive closure of `r` on the domain `F`: `a` reaches `a` when `a ∈ F`, and a
step `r b c` extends a path only when `c ∈ F` as well. Intermediate vertices therefore stay in
`F`, which is what separates this from constraining the endpoints of the ordinary closure after
the fact.

Source: [L. Noschinski and R. Neumann, *Graph Theory* (theory `Rtrancl_On`,
`rtrancl_on`)][noschinskiNeumannGraphTheory]. -/
inductive RtranclOn (F : Set V) (r : V → V → Prop) : V → V → Prop where
  | refl {a : V} : a ∈ F → RtranclOn F r a a
  | tail {a b c : V} : RtranclOn F r a b → r b c → c ∈ F → RtranclOn F r a c

/-- Isabelle's `symcl`: a relation together with all its reversed pairs.
`Rtrancl_On.thy` defines it for a relation seen as a set of pairs, which is
also how graphs appear here, so the definition keeps that shape instead of
moving to a curried relation.  Nothing else in the entry mentions it; the
lemmas below record what the definition is for, namely that its reachability
goes both ways.

Source: [L. Noschinski and R. Neumann, *Graph Theory* (theory `Rtrancl_On`,
`symcl`)][noschinskiNeumannGraphTheory]. -/
def symcl (R : DGraph V) : DGraph V :=
  R ∪ Prod.swap '' R

/-- `(u, v)` is in the symmetric closure of `G` exactly when `(u, v)` or `(v, u)` is an edge of
`G`. -/
theorem mem_symcl_iff : (u, v) ∈ symcl G ↔ (u, v) ∈ G ∨ (v, u) ∈ G := by
  simp only [symcl, Set.mem_union, Set.mem_image]
  constructor
  · rintro (h | ⟨⟨a, b⟩, hab, h⟩)
    · exact Or.inl h
    · right
      simp only [Prod.swap, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact hab
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr ⟨(v, u), h, rfl⟩

/-- A graph sits inside its symmetric closure. -/
theorem subset_symcl : G ⊆ symcl G :=
  Set.subset_union_left

/-- The symmetric closure is symmetric, stated without a typeclass so that
`RtranclOn.sym` can consume it directly. -/
theorem symcl_symm : ∀ a b, (a, b) ∈ symcl G → (b, a) ∈ symcl G := by
  intro a b h
  rw [mem_symcl_iff] at h ⊢
  tauto

/-- The symmetric closure of `G` has the same vertices as `G`, since reversing an edge touches the
same two vertices. -/
theorem dVs_symcl : dVs (symcl G) = dVs G := by
  unfold symcl
  rw [dVs_union, dVs_swap, Set.union_self]

namespace RtranclOn

variable {F F' : Set V} {r s : V → V → Prop} {a b c : V}

/-- The source of a path in the domain-restricted closure lies in the domain. This is the first
half of Isabelle's `in_rtrancl_on_in_F`.

Source: [L. Noschinski and R. Neumann, *Graph Theory* (theory `Rtrancl_On`,
`in_rtrancl_on_in_F`)][noschinskiNeumannGraphTheory]. -/
theorem src_mem (h : RtranclOn F r a b) : a ∈ F := by
  induction h with
  | refl ha => exact ha
  | tail _ _ _ ih => exact ih

/-- The target of a path in the domain-restricted closure lies in the domain. This is the second
half of Isabelle's `in_rtrancl_on_in_F`.

Source: [L. Noschinski and R. Neumann, *Graph Theory* (theory `Rtrancl_On`,
`in_rtrancl_on_in_F`)][noschinskiNeumannGraphTheory]. -/
theorem dst_mem (h : RtranclOn F r a b) : b ∈ F := by
  cases h with
  | refl ha => exact ha
  | tail _ _ hc => exact hc

/-- The domain-restricted closure is transitive: a path from `a` to `b` and one from `b` to `c`,
both inside `F`, compose to a path from `a` to `c`. This is Isabelle's `rtrancl_on_trans`.

Source: [L. Noschinski and R. Neumann, *Graph Theory* (theory `Rtrancl_On`,
`rtrancl_on_trans`)][noschinskiNeumannGraphTheory]. -/
theorem trans (h₁ : RtranclOn F r a b) (h₂ : RtranclOn F r b c) :
    RtranclOn F r a c := by
  induction h₂ with
  | refl => exact h₁
  | tail _ he hc ih => exact ih.tail he hc

/-- Isabelle's `converse_rtrancl_on_into_rtrancl_on`: an edge may be added at
the front when its source is in the domain.

Source: [L. Noschinski and R. Neumann, *Graph Theory* (theory `Rtrancl_On`,
`converse_rtrancl_on_into_rtrancl_on`)][noschinskiNeumannGraphTheory]. -/
theorem head (he : r a b) (h : RtranclOn F r b c) (ha : a ∈ F) :
    RtranclOn F r a c :=
  ((RtranclOn.refl ha).tail he h.src_mem).trans h

/-- The domain-restricted closure is monotone in both arguments: enlarging the domain and weakening
the relation keeps every path. This is Isabelle's `rtrancl_on_mono`.

Source: [L. Noschinski and R. Neumann, *Graph Theory* (theory `Rtrancl_On`,
`rtrancl_on_mono`)][noschinskiNeumannGraphTheory]. -/
theorem mono (hF : F ⊆ F') (hr : ∀ a b, r a b → s a b) (h : RtranclOn F r a b) :
    RtranclOn F' s a b := by
  induction h with
  | refl ha => exact .refl (hF ha)
  | tail _ he hc ih => exact ih.tail (hr _ _ he) (hF hc)

/-- Isabelle's `rtrancl_on_rtranclI`: forgetting the domain gives the ordinary
reflexive-transitive closure.

Source: [L. Noschinski and R. Neumann, *Graph Theory* (theory `Rtrancl_On`,
`rtrancl_on_rtranclI`)][noschinskiNeumannGraphTheory]. -/
theorem toReflTransGen (h : RtranclOn F r a b) : Relation.ReflTransGen r a b := by
  induction h with
  | refl => exact .refl
  | tail _ he _ ih => exact ih.tail he

/-- When `F` is closed under `r` from inside, an ordinary reflexive-transitive path starting in `F`
stays in `F` and is a domain-restricted path. Consistency is the real hypothesis here; the
target's membership comes for free from it and the source, so this statement doesn't ask for it
separately. This is Isabelle's `rtrancl_consistent_rtrancl_on`.

Source: [L. Noschinski and R. Neumann, *Graph Theory* (theory `Rtrancl_On`,
`rtrancl_consistent_rtrancl_on`)][noschinskiNeumannGraphTheory]. -/
theorem ofReflTransGen (hF : ∀ a b, a ∈ F → r a b → b ∈ F) (ha : a ∈ F)
    (h : Relation.ReflTransGen r a b) : RtranclOn F r a b := by
  induction h with
  | refl => exact .refl ha
  | tail _ he ih => exact ih.tail he (hF _ _ ih.dst_mem he)

/-- Reversing the relation reverses the path, on the same domain. This is Isabelle's
`rtrancl_on_converseI`.

Source: [L. Noschinski and R. Neumann, *Graph Theory* (theory `Rtrancl_On`,
`rtrancl_on_converseI`)][noschinskiNeumannGraphTheory]. -/
theorem swap (h : RtranclOn F r a b) : RtranclOn F (fun x y => r y x) b a := by
  induction h with
  | refl ha => exact .refl ha
  | tail _ he hc ih => exact ih.head he hc

/-- Isabelle's `rtrancl_on_converseD`, the converse of `swap`.  It needs no
proof of its own: reversing the relation twice gives the relation back, on
the nose.

Source: [L. Noschinski and R. Neumann, *Graph Theory* (theory `Rtrancl_On`,
`rtrancl_on_converseD`)][noschinskiNeumannGraphTheory]. -/
theorem of_swap (h : RtranclOn F (fun x y => r y x) a b) : RtranclOn F r b a :=
  h.swap

/-- Isabelle's `rtrancl_on_sym`: the closure of a symmetric relation is
symmetric.  The domain plays no role beyond being the same in both
directions, which is why reversing the path and then rewriting each flipped
step with the symmetry hypothesis is the whole argument.

Source: [L. Noschinski and R. Neumann, *Graph Theory* (theory `Rtrancl_On`,
`rtrancl_on_sym`)][noschinskiNeumannGraphTheory]. -/
theorem sym (hr : ∀ a b, r a b → r b a) :
    ∀ a b, RtranclOn F r a b → RtranclOn F r b a := by
  intro a b h
  exact mono Set.Subset.rfl (fun x y hxy => hr y x hxy) h.swap

/-- Induction on a path in the domain-restricted closure, building the path from the source: the
base case gets `a ∈ F`, and the step gets the shorter path, the new step, both domain
memberships and the induction hypothesis. This is Isabelle's `rtrancl_on_induct`.

Source: [L. Noschinski and R. Neumann, *Graph Theory* (theory `Rtrancl_On`,
`rtrancl_on_induct`)][noschinskiNeumannGraphTheory]. -/
theorem induct {P : V → Prop} (h : RtranclOn F r a b) (base : a ∈ F → P a)
    (step : ∀ x y, RtranclOn F r a x → r x y → x ∈ F → y ∈ F → P x → P y) :
    P b := by
  induction h with
  | refl ha => exact base ha
  | tail h he hc ih => exact step _ _ h he h.dst_mem hc ih

/-- A domain-restricted path from `a` to `b` is either empty, with `a = b` and `b ∈ F`, or it
begins with a step `r a c` followed by a domain-restricted path from `c` to `b`. This is
Isabelle's `converse_rtrancl_on_cases`.

Source: [L. Noschinski and R. Neumann, *Graph Theory* (theory `Rtrancl_On`,
`converse_rtrancl_on_cases`)][noschinskiNeumannGraphTheory]. -/
theorem cases_head (h : RtranclOn F r a b) :
    (a = b ∧ b ∈ F) ∨ ∃ c, r a c ∧ RtranclOn F r c b := by
  induction h with
  | refl ha => exact Or.inl ⟨rfl, ha⟩
  | tail h he hc ih =>
      rcases ih with ⟨rfl, -⟩ | ⟨c, hac, hcb⟩
      · exact Or.inr ⟨_, he, .refl hc⟩
      · exact Or.inr ⟨c, hac, hcb.tail he hc⟩

/-- Induction on a domain-restricted path backwards from the target: the base case gets `b ∈ F`,
and the step gets a step into a vertex that already reaches `b`, both domain memberships and
the induction hypothesis. This is Isabelle's `converse_rtrancl_on_induct`.

Source: [L. Noschinski and R. Neumann, *Graph Theory* (theory `Rtrancl_On`,
`converse_rtrancl_on_induct`)][noschinskiNeumannGraphTheory]. -/
theorem converse_induct {P : V → Prop} (h : RtranclOn F r a b)
    (base : b ∈ F → P b)
    (step : ∀ x y, r x y → RtranclOn F r y b → x ∈ F → y ∈ F → P y → P x) :
    P a := by
  have key : ∀ {a b}, RtranclOn F r a b → (b ∈ F → P b) →
      (∀ x y, r x y → RtranclOn F r y b → x ∈ F → y ∈ F → P y → P x) → P a := by
    intro a b h
    induction h with
    | refl ha => exact fun base _ => base ha
    | tail h he hc ih =>
        intro base step
        refine ih (fun _ => step _ _ he (.refl hc) h.dst_mem hc (base hc)) ?_
        intro x y hxy hy hx hyF hPy
        exact step x y hxy (hy.tail he hc) hx hyF hPy
  exact key h base step

end RtranclOn

/-! ## Reachability -/

/-- The definition of `reachable` in `Basic` agrees with the domain-restricted closure
on the vertex set.  Edges of `G` can't leave `dVs G`, so the consistency
hypothesis of `RtranclOn.ofReflTransGen` always holds there.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Pair_Graph`,
`reachable`)][abdulaziz2025graphtraversalafp]; [L. Noschinski and R. Neumann, *Graph Theory*
(theory `Rtrancl_On`, `rtrancl_on`)][noschinskiNeumannGraphTheory]; the bridge to this module's
`reachable` is proved here. -/
theorem reachable_iff_rtranclOn :
    reachable G u v ↔ RtranclOn (dVs G) (fun a b => (a, b) ∈ G) u v := by
  constructor
  · rintro ⟨hu, h⟩
    exact RtranclOn.ofReflTransGen (fun _ _ _ he => mem_dVs_of_edge_right he) hu h
  · intro h
    exact ⟨h.src_mem, h.toReflTransGen⟩

/-- Reachability in the symmetric closure goes both ways.  Isabelle doesn't
state this — `symcl` and `rtrancl_on_sym` sit unused in `Rtrancl_On.thy` —
but it's the one graph-level consequence of having both, so it's worth
saying once rather than leaving a reader to assemble it.

Source: [L. Noschinski and R. Neumann, *Graph Theory* (theory `Rtrancl_On`, `symcl` and
`rtrancl_on_sym`)][noschinskiNeumannGraphTheory]; the graph-level statement is derived here. -/
theorem reachable_symcl_symm (h : reachable (symcl G) u v) :
    reachable (symcl G) v u :=
  reachable_iff_rtranclOn.mpr
    (RtranclOn.sym symcl_symm u v (reachable_iff_rtranclOn.mp h))

/-- A vertex of `G` reaches itself. The vertex hypothesis can't be dropped, since a vertex that no
edge touches reaches nothing, itself included. This is Isabelle's `reachable_refl`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Pair_Graph`,
`reachable_refl`)][abdulaziz2025graphtraversalafp]. -/
theorem reachable_refl (h : u ∈ dVs G) : reachable G u u :=
  ⟨h, .refl⟩

/-- Reachability is transitive. This is Isabelle's `reachable_trans`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Pair_Graph`,
`reachable_trans`)][abdulaziz2025graphtraversalafp]. -/
theorem reachable_trans (h₁ : reachable G u v) (h₂ : reachable G v w) :
    reachable G u w :=
  ⟨h₁.1, h₁.2.trans h₂.2⟩

/-- An edge makes its target reachable from its source. This is Isabelle's `reachable_edge`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Pair_Graph`,
`reachable_edge`)][abdulaziz2025graphtraversalafp]. -/
theorem reachable_edge (h : (u, v) ∈ G) : reachable G u v :=
  ⟨mem_dVs_of_edge_left h, .single h⟩

/-- The source of a reachability statement is a vertex of the graph. This is the first half of
Isabelle's `reachable_in_dVs`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Pair_Graph`,
`reachable_in_dVs`)][abdulaziz2025graphtraversalafp]. -/
theorem reachable_src_mem (h : reachable G u v) : u ∈ dVs G := h.1

/-- The target of a reachability statement is a vertex of the graph. This is the second half of
Isabelle's `reachable_in_dVs`, and unlike the first it isn't a projection of the definition.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Pair_Graph`,
`reachable_in_dVs`)][abdulaziz2025graphtraversalafp]. -/
theorem reachable_dst_mem (h : reachable G u v) : v ∈ dVs G :=
  (reachable_iff_rtranclOn.mp h).dst_mem

/-- Both endpoints of a reachability statement are vertices of the graph.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Pair_Graph`,
`reachable_in_dVs`)][abdulaziz2025graphtraversalafp]. -/
theorem reachable_in_dVs (h : reachable G u v) : u ∈ dVs G ∧ v ∈ dVs G :=
  ⟨h.1, reachable_dst_mem h⟩

/-- Induction on reachability from the source: the base case gets `u ∈ dVs G`, and the step gets a
vertex already reached, an edge out of it and the induction hypothesis. This is Isabelle's
`reachable_induct`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Pair_Graph`,
`reachable_induct`)][abdulaziz2025graphtraversalafp]. -/
theorem reachable_induct {P : V → Prop} (h : reachable G u v)
    (base : u ∈ dVs G → P u)
    (step : ∀ x y, reachable G u x → (x, y) ∈ G → P x → P y) : P v :=
  (reachable_iff_rtranclOn.mp h).induct base
    (fun x y hx he _ _ => step x y (reachable_iff_rtranclOn.mpr hx) he)

/-- Induction on reachability backwards from the target: the base case gets `v ∈ dVs G`, and the
step gets an edge into a vertex that already reaches `v`. This is Isabelle's
`converse_reachable_induct`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Pair_Graph`,
`converse_reachable_induct`)][abdulaziz2025graphtraversalafp]. -/
theorem converse_reachable_induct {P : V → Prop} (h : reachable G u v)
    (base : v ∈ dVs G → P v)
    (step : ∀ x y, (x, y) ∈ G → reachable G y v → P y → P x) : P u :=
  (reachable_iff_rtranclOn.mp h).converse_induct base
    (fun x y he hy _ _ => step x y he (reachable_iff_rtranclOn.mpr hy))

/-- Reachability cases at the front: either `u = v` with `v ∈ dVs G`, or some edge `(u, x)` begins
a path on to `v`. This is the content of Isabelle's `reachableE`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`reachableE`)][abdulaziz2025graphtraversalafp]. -/
theorem reachable_cases_head (h : reachable G u v) :
    (u = v ∧ v ∈ dVs G) ∨ ∃ x, (u, x) ∈ G ∧ reachable G x v := by
  rcases (reachable_iff_rtranclOn.mp h).cases_head with h | ⟨x, he, hx⟩
  · exact Or.inl h
  · exact Or.inr ⟨x, he, reachable_iff_rtranclOn.mpr hx⟩

/-- Reachability only grows with the graph. -/
theorem reachable_mono (hGH : G ⊆ H) (h : reachable G u v) : reachable H u v :=
  reachable_iff_rtranclOn.mpr
    ((reachable_iff_rtranclOn.mp h).mono (dVs_mono hGH) (fun _ _ he => hGH he))

/-- The source of a one-or-more-step reachability statement is a vertex of the graph, because an
edge leaves it. This is the first half of Isabelle's `reachable1_in_dVs`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Pair_Graph`,
`reachable1_in_dVs`)][abdulaziz2025graphtraversalafp]. -/
theorem reachable1_src_mem (h : reachable1 G u v) : u ∈ dVs G := by
  induction h with
  | single he => exact mem_dVs_of_edge_left he
  | tail _ _ ih => exact ih

/-- The target of a one-or-more-step reachability statement is a vertex of the graph, because an
edge enters it. This is the second half of Isabelle's `reachable1_in_dVs`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Pair_Graph`,
`reachable1_in_dVs`)][abdulaziz2025graphtraversalafp]. -/
theorem reachable1_dst_mem (h : reachable1 G u v) : v ∈ dVs G := by
  cases h with
  | single he => exact mem_dVs_of_edge_right he
  | tail _ he => exact mem_dVs_of_edge_right he

/-- Both endpoints of a one-or-more-step reachability statement are vertices of the graph.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Pair_Graph`,
`reachable1_in_dVs`)][abdulaziz2025graphtraversalafp]. -/
theorem reachable1_in_dVs (h : reachable1 G u v) : u ∈ dVs G ∧ v ∈ dVs G :=
  ⟨reachable1_src_mem h, reachable1_dst_mem h⟩

/-- A single edge is reachability in one or more steps. -/
theorem reachable1_edge (h : (u, v) ∈ G) : reachable1 G u v := .single h

/-- One-or-more-step reachability is transitive. -/
theorem reachable1_trans (h₁ : reachable1 G u v) (h₂ : reachable1 G v w) :
    reachable1 G u w :=
  h₁.trans h₂

/-- A path with at least one edge is a path. This is Isabelle's `reachable1_reachable`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Pair_Graph`,
`reachable1_reachable`)][abdulaziz2025graphtraversalafp]. -/
theorem reachable1_reachable (h : reachable1 G u v) : reachable G u v :=
  ⟨reachable1_src_mem h, h.to_reflTransGen⟩

/-- Reachability between distinct vertices uses at least one edge. This is Isabelle's
`reachable_neq_reachable1`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Pair_Graph`,
`reachable_neq_reachable1`)][abdulaziz2025graphtraversalafp]. -/
theorem reachable_neq_reachable1 (h : reachable G u v) (hne : u ≠ v) :
    reachable1 G u v := by
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp h.2 with rfl | h₁
  · exact absurd rfl hne
  · exact h₁

/-- `u` reaches `v` exactly when `u = v` with `u ∈ dVs G`, or `u` reaches `v` by one or more edges.
The vertex hypothesis in the first alternative is doing real work. -/
theorem reachable_iff_eq_or_reachable1 :
    reachable G u v ↔ (u = v ∧ u ∈ dVs G) ∨ reachable1 G u v := by
  constructor
  · intro h
    by_cases hne : u = v
    · exact Or.inl ⟨hne, h.1⟩
    · exact Or.inr (reachable_neq_reachable1 h hne)
  · rintro (⟨rfl, h⟩ | h)
    · exact reachable_refl h
    · exact reachable1_reachable h

/-- One-or-more-step reachability only grows with the graph.  The argument goes
through the first edge, since the empty path isn't available here. -/
theorem reachable1_mono (hGH : G ⊆ H) (h : reachable1 G u v) : reachable1 H u v := by
  induction h with
  | single he => exact .single (hGH he)
  | tail _ he ih => exact ih.tail (hGH he)

end AbstractGraph

section Walk

variable {V : Type*} {G H : DGraph V} {u v w x y : V} {p q r xs ys zs : List V}

/-! ## Walks as chains

`vwalk_iff_isChain` is the workhorse of this section.  Isabelle proves its
append, prefix, and suffix lemmas by induction schemas tailored to lists;
Mathlib already has that API for `List.IsChain`, so this module pays for
the bridge once and then spends it everywhere.  The `dVs` condition in the
bridge is what separates a walk from a bare chain, and it only bites on a
singleton: any longer chain names vertices that its own edges touch. -/

/-- A walk's consecutive vertices are joined by edges. -/
theorem VWalk.isChain (h : VWalk G p) : List.IsChain (fun a b => (a, b) ∈ G) p := by
  induction h with
  | nil => exact .nil
  | single _ => exact .singleton _
  | cons he _ ih => exact .cons_cons he ih

/-- Every vertex of a walk is a vertex of the graph. This is Isabelle's `vwalk_then_in_dVs`, and
it's false for a bare chain, whose singleton may name anything.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`vwalk_then_in_dVs`)][abdulaziz2025graphtraversalafp]. -/
theorem VWalk.mem_dVs (h : VWalk G p) {z : V} (hz : z ∈ p) : z ∈ dVs G := by
  induction h with
  | nil => simp at hz
  | single hv =>
      simp only [List.mem_singleton] at hz
      rwa [hz]
  | cons he _ ih =>
      rcases List.mem_cons.mp hz with rfl | hz
      · exact mem_dVs_of_edge_left he
      · exact ih hz

/-- The converse bridge: a chain whose vertices lie in the graph is a walk. -/
theorem vwalk_of_isChain (hc : List.IsChain (fun a b => (a, b) ∈ G) p)
    (hv : ∀ z ∈ p, z ∈ dVs G) : VWalk G p := by
  have key : ∀ {p}, List.IsChain (fun a b => (a, b) ∈ G) p →
      (∀ z ∈ p, z ∈ dVs G) → VWalk G p := by
    intro p hc
    induction hc with
    | nil => intro _; exact .nil
    | singleton a => intro hv; exact .single (hv a (by simp))
    | cons_cons he _ ih =>
        intro hv
        exact .cons he (ih (fun z hz => hv z (List.mem_cons_of_mem _ hz)))
  exact key hc hv

/-- A walk is exactly a chain of edges through vertices of the graph. -/
theorem vwalk_iff_isChain :
    VWalk G p ↔ List.IsChain (fun a b => (a, b) ∈ G) p ∧ ∀ z ∈ p, z ∈ dVs G :=
  ⟨fun h => ⟨h.isChain, fun _ hz => h.mem_dVs hz⟩,
   fun h => vwalk_of_isChain h.1 h.2⟩

/-- A chain made of vertices of a known walk is itself a walk.  Nearly every
sublist lemma below is this statement plus a Mathlib chain fact. -/
private theorem VWalk.of_isChain_of_subset (h : VWalk G p)
    (hc : List.IsChain (fun a b => (a, b) ∈ G) q) (hsub : q ⊆ p) : VWalk G q :=
  vwalk_of_isChain hc (fun _ hz => h.mem_dVs (hsub hz))

/-- The empty list is a walk in every graph, including the empty one. -/
@[simp]
theorem vwalk_nil : VWalk G ([] : List V) := .nil

/-- `[v]` is a walk in `G` exactly when `v ∈ dVs G`. This is Isabelle's inductive simp lemma
`vwalk_1`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`vwalk_1`)][abdulaziz2025graphtraversalafp]. -/
theorem vwalk_singleton_iff : VWalk G [v] ↔ v ∈ dVs G := by
  constructor
  · intro h; exact h.mem_dVs (by simp)
  · exact VWalk.single

/-- `u :: v :: p` is a walk exactly when `(u, v)` is an edge and `v :: p` is a walk. This is
Isabelle's inductive simp lemma `vwalk_2`; inverting the constructor is the honest proof, since
nothing else can build a walk of this shape.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`vwalk_2`)][abdulaziz2025graphtraversalafp]. -/
theorem vwalk_cons_cons_iff :
    VWalk G (u :: v :: p) ↔ (u, v) ∈ G ∧ VWalk G (v :: p) := by
  constructor
  · intro h
    cases h with
    | cons he hw => exact ⟨he, hw⟩
  · rintro ⟨he, hw⟩
    exact .cons he hw

/-- Isabelle's `vwalk_cons`: the first step of a walk is an edge.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`vwalk_cons`)][abdulaziz2025graphtraversalafp]. -/
theorem VWalk.edge_of_cons_cons (h : VWalk G (u :: v :: p)) : (u, v) ∈ G :=
  vwalk_cons_cons_iff.mp h |>.1

/-- Dropping the first vertex of a walk that starts with an edge leaves a walk. -/
theorem VWalk.of_cons_cons (h : VWalk G (u :: v :: p)) : VWalk G (v :: p) :=
  vwalk_cons_cons_iff.mp h |>.2

/-- A two-vertex walk is exactly an edge. -/
theorem vwalk_pair_iff : VWalk G [u, v] ↔ (u, v) ∈ G := by
  rw [vwalk_cons_cons_iff, vwalk_singleton_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, mem_dVs_of_edge_right h⟩⟩

/-- Consing a vertex onto a walk needs the vertex to be in the graph and an
edge into the walk's head, when the walk has one.  Isabelle's `vwalkI` can't
say this quite as cleanly, because `hd []` is an unspecified vertex rather
than `none`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`vwalkI`)][abdulaziz2025graphtraversalafp]. -/
theorem vwalk_cons_iff :
    VWalk G (u :: p) ↔
      u ∈ dVs G ∧ VWalk G p ∧ ∀ z ∈ p.head?, (u, z) ∈ G := by
  constructor
  · intro h
    refine ⟨h.mem_dVs (by simp), ?_, ?_⟩
    · exact h.of_isChain_of_subset ((List.isChain_cons.mp h.isChain).2)
        (fun z hz => List.mem_cons_of_mem _ hz)
    · exact (List.isChain_cons.mp h.isChain).1
  · rintro ⟨hu, hp, he⟩
    refine vwalk_of_isChain (List.isChain_cons.mpr ⟨he, hp.isChain⟩) ?_
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hu
    · exact hp.mem_dVs hz

/-- An edge into the head of a walk extends the walk at the front. -/
theorem VWalk.cons_of_edge (he : (u, v) ∈ G) (h : VWalk G (v :: p)) :
    VWalk G (u :: v :: p) :=
  .cons he h

/-- The tail of a walk is a walk. This is Isabelle's `tl_vwalk_is_vwalk`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`tl_vwalk_is_vwalk`)][abdulaziz2025graphtraversalafp]. -/
theorem VWalk.tail (h : VWalk G p) : VWalk G p.tail :=
  h.of_isChain_of_subset h.isChain.tail (List.tail_subset p)

/-- Dropping the head of a walk leaves a walk, even when nothing is left. This is Isabelle's
`vwalk_ConsD`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`vwalk_ConsD`)][abdulaziz2025graphtraversalafp]. -/
theorem VWalk.of_cons (h : VWalk G (u :: p)) : VWalk G p :=
  h.tail

/-- Dropping the last vertex of a walk leaves a walk. This is Isabelle's `butlast_vwalk_is_vwalk`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`butlast_vwalk_is_vwalk`)][abdulaziz2025graphtraversalafp]. -/
theorem VWalk.dropLast (h : VWalk G p) : VWalk G p.dropLast :=
  h.of_isChain_of_subset h.isChain.dropLast (List.dropLast_subset p)

/-- Any prefix of a walk, cut by length, is a walk. -/
theorem VWalk.take (h : VWalk G p) (n : ℕ) : VWalk G (p.take n) :=
  h.of_isChain_of_subset (h.isChain.take n) (List.take_subset n p)

/-- Any suffix of a walk, cut by length, is a walk. -/
theorem VWalk.drop (h : VWalk G p) (n : ℕ) : VWalk G (p.drop n) :=
  h.of_isChain_of_subset (h.isChain.drop n) (List.drop_subset n p)

/-- Any contiguous piece of a walk is a walk.  Isabelle spells out the prefix,
suffix, and append instances separately; Mathlib's infix relation covers them
in one stroke, though the named instances below are what callers usually
want. -/
theorem VWalk.infix (h : VWalk G p) (h' : q <:+: p) : VWalk G q :=
  h.of_isChain_of_subset (h.isChain.infix h') h'.subset

/-- The left half of a walk written as an append is a walk. This is Isabelle's `append_vwalk_pref`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`append_vwalk_pref`)][abdulaziz2025graphtraversalafp]. -/
theorem VWalk.of_append_left (h : VWalk G (p ++ q)) : VWalk G p :=
  h.of_isChain_of_subset h.isChain.left_of_append (List.subset_append_left p q)

/-- The right half of a walk written as an append is a walk. This is Isabelle's
`append_vwalk_suff`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`append_vwalk_suff`)][abdulaziz2025graphtraversalafp]. -/
theorem VWalk.of_append_right (h : VWalk G (p ++ q)) : VWalk G q :=
  h.of_isChain_of_subset h.isChain.right_of_append (List.subset_append_right p q)

/-- Two walks append to a walk when the seam is an edge. The joining edge is stated through
`getLast?` and `head?`, so an empty half needs no side hypothesis. This is Isabelle's
`append_vwalk`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`append_vwalk`)][abdulaziz2025graphtraversalafp]. -/
theorem VWalk.append (hp : VWalk G p) (hq : VWalk G q)
    (he : ∀ a ∈ p.getLast?, ∀ b ∈ q.head?, (a, b) ∈ G) : VWalk G (p ++ q) := by
  refine vwalk_of_isChain (hp.isChain.append hq.isChain he) ?_
  intro z hz
  rcases List.mem_append.mp hz with hz | hz
  · exact hp.mem_dVs hz
  · exact hq.mem_dVs hz

/-- `p ++ q` is a walk exactly when both halves are walks and the seam, where there is one, is an
edge. This is `append_vwalk` and its two converses together.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`, `append_vwalk`,
`append_vwalk_pref` and `append_vwalk_suff`)][abdulaziz2025graphtraversalafp]. -/
theorem vwalk_append_iff :
    VWalk G (p ++ q) ↔ VWalk G p ∧ VWalk G q ∧
      ∀ a ∈ p.getLast?, ∀ b ∈ q.head?, (a, b) ∈ G := by
  constructor
  · intro h
    exact ⟨h.of_append_left, h.of_append_right,
      (List.isChain_append.mp h.isChain).2.2⟩
  · rintro ⟨hp, hq, he⟩
    exact hp.append hq he

/-- The seam of a walk written as an append of two nonempty lists is an edge, from the last vertex
of the left half to the head of the right. This is Isabelle's `vwalk_append_edge`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`vwalk_append_edge`)][abdulaziz2025graphtraversalafp]. -/
theorem VWalk.edge_of_append (h : VWalk G (p ++ q)) (hp : p ≠ []) (hq : q ≠ []) :
    (p.getLast hp, q.head hq) ∈ G :=
  h.isChain.rel_getLast_head_of_append hp hq

/-- Two nonempty walks whose seam is a named edge append to a walk. This is the nonempty form of
`VWalk.append` that callers usually have in hand. -/
theorem VWalk.append_of_edge (hp : VWalk G p) (hq : VWalk G q)
    (h₁ : p ≠ []) (h₂ : q ≠ []) (he : (p.getLast h₁, q.head h₂) ∈ G) :
    VWalk G (p ++ q) := by
  apply hp.append hq
  rw [List.getLast?_eq_some_getLast h₁, List.head?_eq_some_head h₂]
  simp [he]

/-- Isabelle's `vwalk_append2`: walks that share an endpoint splice at that
vertex without duplicating it.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`vwalk_append2`)][abdulaziz2025graphtraversalafp]. -/
theorem VWalk.append_overlap (hp : VWalk G (xs ++ [x])) (hq : VWalk G (x :: ys)) :
    VWalk G (xs ++ x :: ys) := by
  have hc := hp.isChain.append_overlap (l₂ := [x]) (l₃ := ys) (by simpa using hq.isChain)
    (by simp)
  refine vwalk_of_isChain (by simpa [List.append_assoc] using hc) ?_
  intro z hz
  rcases List.mem_append.mp hz with hz | hz
  · exact hp.mem_dVs (List.mem_append_left _ hz)
  · exact hq.mem_dVs hz

/-- When `p` ends where the nonempty walk `q` begins, `p ++ q.tail` is a walk: the shared vertex
appears once. The meeting hypothesis only speaks when `p` has a last vertex, so an empty `p` is
allowed and gives `q.tail`. This is Isabelle's `vwalk_concat`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`vwalk_concat`)][abdulaziz2025graphtraversalafp]. -/
theorem VWalk.concat (hp : VWalk G p) (hq : VWalk G q) (hq' : q ≠ [])
    (hm : ∀ h : p ≠ [], p.getLast h = q.head hq') : VWalk G (p ++ q.tail) := by
  obtain ⟨a, ws, rfl⟩ := List.exists_cons_of_ne_nil hq'
  by_cases hp' : p = []
  · subst hp'
    simpa using hq.of_cons
  · obtain ⟨zs, hz⟩ := List.getLast?_eq_some_iff.mp
      (show p.getLast? = some a by rw [List.getLast?_eq_some_getLast hp', hm hp']; rfl)
    subst hz
    simpa [List.append_assoc] using hp.append_overlap hq

/-- An edge out of the last vertex of a walk extends that walk at the back. This is Isabelle's
`vwalk_snoc_edge`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`vwalk_snoc_edge`)][abdulaziz2025graphtraversalafp]. -/
theorem VWalk.snoc_edge (h : VWalk G (p ++ [v])) (he : (v, w) ∈ G) :
    VWalk G (p ++ [v, w]) := by
  have := h.append (q := [w]) (VWalk.single (mem_dVs_of_edge_right he)) (by simp [he])
  simpa [List.append_assoc] using this

/-- Isabelle's `vwalk_snoc_edge_2`: the last step of a walk is an edge.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`vwalk_snoc_edge_2`)][abdulaziz2025graphtraversalafp]. -/
theorem VWalk.edge_of_snoc (h : VWalk G (p ++ [v, w])) : (v, w) ∈ G :=
  vwalk_pair_iff.mp h.of_append_right

/-- An edge out of the last vertex of a nonempty walk extends it by one vertex, with the last
vertex named through `List.getLast`. This is Isabelle's `vwalk_append_single`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`vwalk_append_single`)][abdulaziz2025graphtraversalafp]. -/
theorem VWalk.append_singleton (h : VWalk G p) (hp : p ≠ [])
    (he : (p.getLast hp, x) ∈ G) : VWalk G (p ++ [x]) :=
  h.append_of_edge (VWalk.single (mem_dVs_of_edge_right he)) hp (by simp)
    (by simpa using he)

/-- Removing the last vertex of a walk that visibly ends with two. -/
theorem VWalk.of_snoc (h : VWalk G (p ++ [v, w])) : VWalk G (p ++ [v]) := by
  have h' : VWalk G ((p ++ [v]) ++ [w]) := by simpa [List.append_assoc] using h
  exact h'.of_append_left

/-- A walk that repeats a vertex stays a walk when the loop between the two
occurrences is cut out.  This splice is the engine of cycle removal, and it's
worth naming separately because reachability arguments use it directly. -/
theorem VWalk.splice (h : VWalk G (xs ++ x :: ys ++ x :: zs)) :
    VWalk G (xs ++ x :: zs) := by
  have hpre : VWalk G (xs ++ [x]) := by
    have h' : VWalk G ((xs ++ [x]) ++ (ys ++ x :: zs)) := by
      simpa [List.append_assoc] using h
    exact h'.of_append_left
  have hsuf : VWalk G (x :: zs) := by
    have h' : VWalk G ((xs ++ x :: ys) ++ (x :: zs)) := by
      simpa [List.append_assoc] using h
    exact h'.of_append_right
  exact hpre.append_overlap hsuf

/-- Isabelle's `vwalk_rotate`: a closed walk can be restarted at an interior
vertex.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`vwalk_rotate`)][abdulaziz2025graphtraversalafp]. -/
theorem VWalk.rotate (h : VWalk G (x :: xs ++ y :: ys ++ [x])) :
    VWalk G (y :: ys ++ x :: xs ++ [y]) := by
  have hpre : VWalk G (x :: xs ++ [y]) := by
    have h' : VWalk G ((x :: xs ++ [y]) ++ (ys ++ [x])) := by
      simpa [List.append_assoc] using h
    exact h'.of_append_left
  have hsuf : VWalk G (y :: ys ++ [x]) := by
    have h' : VWalk G ((x :: xs) ++ (y :: ys ++ [x])) := by
      simpa [List.append_assoc] using h
    exact h'.of_append_right
  have := hsuf.append_overlap hpre
  simpa [List.append_assoc] using this

/-- A walk in `G` is a walk in any graph that contains `G`. This is Isabelle's `vwalk_subset`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`vwalk_subset`)][abdulaziz2025graphtraversalafp]. -/
theorem VWalk.mono (hGH : G ⊆ H) (h : VWalk G p) : VWalk H p := by
  induction h with
  | nil => exact .nil
  | single hv => exact .single (dVs_mono hGH hv)
  | cons he _ ih => exact .cons (hGH he) ih

/-- The empty graph has only the empty walk.  Isabelle states the `vwalk_bet`
version; this is slightly sharper and implies it.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`not_vwalk_bet_empty`)][abdulaziz2025graphtraversalafp]; this plain-walk form is slightly
sharper. -/
theorem vwalk_empty_iff : VWalk (∅ : DGraph V) p ↔ p = [] := by
  constructor
  · intro h
    cases p with
    | nil => rfl
    | cons a p =>
        have := h.mem_dVs (z := a) (by simp)
        simp at this
  · rintro rfl
    exact .nil

/-- Isabelle's `vwalk_transitive_rel`: any transitive relation containing the
edges relates a walk's head to everything after it.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`vwalk_transitive_rel`)][abdulaziz2025graphtraversalafp]. -/
theorem VWalk.transitive_rel {R : V → V → Prop}
    (htrans : ∀ a b c, R a b → R b c → R a c) (hedge : ∀ a b, (a, b) ∈ G → R a b)
    (h : VWalk G (v :: p)) {z : V} (hz : z ∈ p) : R v z := by
  have key : ∀ p v, VWalk G (v :: p) → ∀ z, z ∈ p → R v z := by
    intro p
    induction p with
    | nil => intro v _ z hz; simp at hz
    | cons a p ih =>
        intro v h z hz
        have he := h.edge_of_cons_cons
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hedge _ _ he
        · exact htrans _ _ _ (hedge _ _ he) (ih a h.of_cons_cons z hz)
  exact key p v h z hz

/-- Any transitive relation containing the edges relates every vertex before the end of a walk to
that last vertex. Splitting at the named vertex reduces this to `VWalk.transitive_rel`, so no
reverse induction is needed. This is Isabelle's `vwalk_transitive_rel'`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`vwalk_transitive_rel'`)][abdulaziz2025graphtraversalafp]. -/
theorem VWalk.transitive_rel' {R : V → V → Prop}
    (htrans : ∀ a b c, R a b → R b c → R a c) (hedge : ∀ a b, (a, b) ∈ G → R a b)
    (h : VWalk G (p ++ [v])) {z : V} (hz : z ∈ p) : R z v := by
  obtain ⟨as, bs, rfl⟩ := List.append_of_mem hz
  have hsuf : VWalk G (z :: bs ++ [v]) := by
    have h' : VWalk G (as ++ (z :: bs ++ [v])) := by
      simpa [List.append_assoc] using h
    exact h'.of_append_right
  exact hsuf.transitive_rel htrans hedge (by simp)

/-- Induction on a walk from the back, with cases for the empty list, a singleton at a vertex of
the graph, and an edge appended to a walk already handled. This is Isabelle's
`vwalk_alt_induct` with the vertex hypothesis that its singleton case was missing.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`vwalk_alt_induct`)][abdulaziz2025graphtraversalafp]. -/
theorem VWalk.snoc_induct {P : List V → Prop} (h : VWalk G p) (nil : P [])
    (single : ∀ z, z ∈ dVs G → P [z])
    (snoc : ∀ xs a b, (a, b) ∈ G → VWalk G (xs ++ [a]) → P (xs ++ [a]) →
      P (xs ++ [a, b])) : P p := by
  have key : ∀ p, VWalk G p → P p := by
    intro p
    induction p using List.reverseRecOn with
    | nil => intro _; exact nil
    | append_singleton p b ih =>
        intro h
        by_cases hp : p = []
        · subst hp
          exact single b (by simpa using h.mem_dVs (z := b) (by simp))
        · obtain ⟨xs, a, rfl⟩ : ∃ xs a, p = xs ++ [a] := by
            obtain ⟨xs, hxs⟩ := List.getLast?_eq_some_iff.mp (List.getLast?_eq_some_getLast hp)
            exact ⟨xs, p.getLast hp, hxs⟩
          have h' : VWalk G (xs ++ [a, b]) := by simpa [List.append_assoc] using h
          have := snoc xs a b h'.edge_of_snoc h'.of_snoc (ih h'.of_snoc)
          simpa [List.append_assoc] using this
  exact key p h

/-- Isabelle's `no_outgoing_last`: a vertex of a walk with no outgoing edge
can only be its end.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`no_outgoing_last`)][abdulaziz2025graphtraversalafp]. -/
theorem VWalk.getLast?_eq_of_no_outgoing (h : VWalk G p)
    (hout : ∀ z, (u, z) ∉ G) (hu : u ∈ p) : p.getLast? = some u := by
  have key : ∀ {p}, VWalk G p → u ∈ p → p.getLast? = some u := by
    intro p h
    induction h with
    | nil => intro hu; simp at hu
    | single _ =>
        intro hu
        simp only [List.mem_singleton] at hu
        simp [hu]
    | cons he _ ih =>
        intro hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact absurd he (hout _)
        · rw [List.getLast?_cons_cons]
          exact ih hu
  exact key h hu


/-! ## Walks between named endpoints -/

/-- A walk between endpoints is a walk. This and the three lemmas below name the components of
`VWalkBet`, so proofs don't have to count projections of a nested `And`. -/
theorem VWalkBet.walk (h : VWalkBet G u p v) : VWalk G p := h.1

/-- A walk between endpoints isn't the empty list. -/
theorem VWalkBet.ne_nil (h : VWalkBet G u p v) : p ≠ [] := h.2.1

/-- A walk from `u` to `v` has head `u`. -/
theorem VWalkBet.head?_eq (h : VWalkBet G u p v) : p.head? = some u := h.2.2.1

/-- A walk from `u` to `v` has last vertex `v`. -/
theorem VWalkBet.getLast?_eq (h : VWalkBet G u p v) : p.getLast? = some v := h.2.2.2

/-- A nonempty walk whose head is `u` and whose last vertex is `v` is a walk from `u` to `v`. This
is Isabelle's `nonempty_vwalk_vwalk_bet`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`nonempty_vwalk_vwalk_bet`)][abdulaziz2025graphtraversalafp]. -/
theorem vwalkBet_mk (hw : VWalk G p) (hp : p ≠ []) (h₁ : p.head? = some u)
    (h₂ : p.getLast? = some v) : VWalkBet G u p v :=
  ⟨hw, hp, h₁, h₂⟩

/-- The useful direction of Isabelle's `vwalk_bet_vwalk`: every nonempty
walk runs between its own endpoints.  Isabelle assumes nonemptiness too,
even though its `hd` and `last` are total; here the hypothesis is also what
`List.head` and `List.getLast` consume.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`vwalk_bet_vwalk`)][abdulaziz2025graphtraversalafp]. -/
theorem VWalk.vwalkBet_head_getLast (h : VWalk G p) (hp : p ≠ []) :
    VWalkBet G (p.head hp) p (p.getLast hp) :=
  ⟨h, hp, List.head?_eq_some_head hp, List.getLast?_eq_some_getLast hp⟩

/-- For a nonempty list, being a walk between its own endpoints and being a walk are the same
thing. This is Isabelle's `vwalk_bet_vwalk` in full; most proofs use one direction or the other
directly.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`vwalk_bet_vwalk`)][abdulaziz2025graphtraversalafp]. -/
theorem vwalkBet_head_getLast_iff (hp : p ≠ []) :
    VWalkBet G (p.head hp) p (p.getLast hp) ↔ VWalk G p :=
  ⟨VWalkBet.walk, fun h => h.vwalkBet_head_getLast hp⟩

/-- The empty list isn't a walk between any two endpoints, though it is a walk. -/
@[simp]
theorem not_vwalkBet_nil : ¬ VWalkBet G u ([] : List V) v := fun h => h.ne_nil rfl

/-- A vertex of the graph is joined to itself by the singleton walk. This is Isabelle's
`vwalk_bet_reflexive`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`vwalk_bet_reflexive`)][abdulaziz2025graphtraversalafp]. -/
theorem vwalkBet_singleton (h : v ∈ dVs G) : VWalkBet G v [v] v :=
  ⟨.single h, by simp, rfl, rfl⟩

/-- `[z]` is a walk from `u` to `v` exactly when `u = z`, `v = z` and `z ∈ dVs G`. -/
theorem vwalkBet_singleton_iff {z : V} :
    VWalkBet G u [z] v ↔ u = z ∧ v = z ∧ z ∈ dVs G := by
  constructor
  · intro h
    have h₁ := h.head?_eq
    have h₂ := h.getLast?_eq
    simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at h₁ h₂
    exact ⟨h₁.symm, h₂.symm, vwalk_singleton_iff.mp h.walk⟩
  · rintro ⟨rfl, rfl, h⟩
    exact vwalkBet_singleton h

/-- `(u, v)` is an edge of `G` exactly when `[u, v]` is a walk from `u` to `v`. This is Isabelle's
`edge_iff_vwalk_bet`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`edge_iff_vwalk_bet`)][abdulaziz2025graphtraversalafp]. -/
theorem edge_iff_vwalkBet_pair : (u, v) ∈ G ↔ VWalkBet G u [u, v] v := by
  constructor
  · intro h
    exact ⟨vwalk_pair_iff.mpr h, by simp, rfl, rfl⟩
  · intro h
    exact vwalk_pair_iff.mp h.walk

/-- An edge `(u, v)` gives the two-vertex walk from `u` to `v`. This is Isabelle's
`edges_are_vwalk_bet`, the direction callers reach for.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`edges_are_vwalk_bet`)][abdulaziz2025graphtraversalafp]. -/
theorem VWalkBet.of_edge (h : (u, v) ∈ G) : VWalkBet G u [u, v] v :=
  edge_iff_vwalkBet_pair.mp h

/-- `u :: v :: p` is a walk from `u` to `w` exactly when `(u, v)` is an edge and `v :: p` is a walk
from `v` to `w`. This is Isabelle's `vwalk_bet2`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`vwalk_bet2`)][abdulaziz2025graphtraversalafp]. -/
theorem vwalkBet_cons_cons_iff :
    VWalkBet G u (u :: v :: p) w ↔ (u, v) ∈ G ∧ VWalkBet G v (v :: p) w := by
  constructor
  · intro h
    refine ⟨h.walk.edge_of_cons_cons, h.walk.of_cons_cons, by simp, rfl, ?_⟩
    have := h.getLast?_eq
    rwa [List.getLast?_cons_cons] at this
  · rintro ⟨he, h⟩
    refine ⟨.cons he h.walk, by simp, rfl, ?_⟩
    rw [List.getLast?_cons_cons]
    exact h.getLast?_eq

/-- A walk from `u` to `v` can be written as `u :: zs` for some `zs`. This is Isabelle's
`hd_of_vwalk_bet`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`hd_of_vwalk_bet`)][abdulaziz2025graphtraversalafp]. -/
theorem VWalkBet.exists_cons (h : VWalkBet G u p v) : ∃ zs, p = u :: zs :=
  List.head?_eq_some_iff.mp h.head?_eq

/-- A walk from `u` to `v` can be written as `zs ++ [v]` for some `zs`. This is Isabelle's
`last_of_vwalk_bet'`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`last_of_vwalk_bet'`)][abdulaziz2025graphtraversalafp]. -/
theorem VWalkBet.exists_append_singleton (h : VWalkBet G u p v) :
    ∃ zs, p = zs ++ [v] :=
  List.getLast?_eq_some_iff.mp h.getLast?_eq

/-- The source of a walk between endpoints occurs in the list. -/
theorem VWalkBet.src_mem (h : VWalkBet G u p v) : u ∈ p :=
  List.mem_of_head? h.head?_eq

/-- The target of a walk between endpoints occurs in the list. -/
theorem VWalkBet.dst_mem (h : VWalkBet G u p v) : v ∈ p :=
  List.mem_of_getLast? h.getLast?_eq

/-- Every vertex of a walk between endpoints is a vertex of the graph. This is Isabelle's
`vwalk_bet_in_vertices`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`vwalk_bet_in_vertices`)][abdulaziz2025graphtraversalafp]. -/
theorem VWalkBet.mem_dVs (h : VWalkBet G u p v) {z : V} (hz : z ∈ p) : z ∈ dVs G :=
  h.walk.mem_dVs hz

/-- All the vertices of a walk between endpoints lie in `dVs G`, stated for the whole list at once.
This is Isabelle's `vwalk_bet_in_dVs`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`vwalk_bet_in_dVs`)][abdulaziz2025graphtraversalafp]. -/
theorem VWalkBet.subset_dVs (h : VWalkBet G u p v) : ∀ z ∈ p, z ∈ dVs G :=
  fun _ hz => h.mem_dVs hz

/-- Both endpoints of a walk are vertices of the graph. This is Isabelle's `vwalk_bet_endpoints`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`vwalk_bet_endpoints`)][abdulaziz2025graphtraversalafp]. -/
theorem VWalkBet.endpoints_mem_dVs (h : VWalkBet G u p v) :
    u ∈ dVs G ∧ v ∈ dVs G :=
  ⟨h.mem_dVs h.src_mem, h.mem_dVs h.dst_mem⟩

/-- The source of a walk between endpoints is a vertex of the graph. -/
theorem VWalkBet.src_mem_dVs (h : VWalkBet G u p v) : u ∈ dVs G :=
  h.endpoints_mem_dVs.1

/-- The target of a walk between endpoints is a vertex of the graph. -/
theorem VWalkBet.dst_mem_dVs (h : VWalkBet G u p v) : v ∈ dVs G :=
  h.endpoints_mem_dVs.2

/-- A walk list determines its endpoints.  Isabelle gets this from `hd` and
`last`; with options it's a two-line observation, but decomposition lemmas
need it often enough to deserve a name. -/
theorem VWalkBet.endpoints_unique {u' v' : V} (h : VWalkBet G u p v)
    (h' : VWalkBet G u' p v') : u = u' ∧ v = v' :=
  ⟨Option.some.inj (h.head?_eq.symm.trans h'.head?_eq),
   Option.some.inj (h.getLast?_eq.symm.trans h'.getLast?_eq)⟩

/-- A walk between endpoints has at least one vertex. -/
theorem VWalkBet.length_pos (h : VWalkBet G u p v) : 0 < p.length :=
  List.length_pos_of_ne_nil h.ne_nil

/-- An edge into the source extends a walk at the front. -/
theorem VWalkBet.cons_of_edge (he : (x, u) ∈ G) (h : VWalkBet G u p v) :
    VWalkBet G x (x :: p) v := by
  obtain ⟨zs, rfl⟩ := h.exists_cons
  exact vwalkBet_cons_cons_iff.mpr ⟨he, h⟩

/-- An edge out of the target extends a walk at the back. Isabelle's
`vwalk_snoc_edge` is the plain-walk version.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`vwalk_snoc_edge`)][abdulaziz2025graphtraversalafp]; the endpoint form is assembled here. -/
theorem VWalkBet.snoc_edge (h : VWalkBet G u p v) (he : (v, w) ∈ G) :
    VWalkBet G u (p ++ [w]) w := by
  refine ⟨?_, by simp, ?_, by simp⟩
  · apply h.walk.append (VWalk.single (mem_dVs_of_edge_right he))
    rw [h.getLast?_eq]
    simp [he]
  · rw [List.head?_append_of_ne_nil p h.ne_nil]
    exact h.head?_eq

/-- Dropping the head of a walk that has more than one vertex gives the first edge together with a
walk from the new head to the same target. The new source is named through `List.head`, since
there's no total `hd` to borrow. This is Isabelle's `vwalk_bet_cons`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`vwalk_bet_cons`)][abdulaziz2025graphtraversalafp]. -/
theorem VWalkBet.tail_of_ne_nil {p : List V} (h : VWalkBet G u (u :: p) v)
    (hp : p ≠ []) : (u, p.head hp) ∈ G ∧ VWalkBet G (p.head hp) p v := by
  obtain ⟨a, zs, rfl⟩ := List.exists_cons_of_ne_nil hp
  simpa using vwalkBet_cons_cons_iff.mp h

/-- Cases for a walk between endpoints, Isabelle's `vwalk_betE`: it's a
singleton at a vertex, or it starts with an edge and a shorter such walk.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`vwalk_betE`)][abdulaziz2025graphtraversalafp]. -/
theorem VWalkBet.cases (h : VWalkBet G u p v) :
    (p = [u] ∧ u = v ∧ u ∈ dVs G) ∨
      ∃ z zs, p = u :: z :: zs ∧ (u, z) ∈ G ∧ VWalkBet G z (z :: zs) v := by
  obtain ⟨zs, rfl⟩ := h.exists_cons
  cases zs with
  | nil =>
      have h₂ := h.getLast?_eq
      simp only [List.getLast?_singleton, Option.some.injEq] at h₂
      exact Or.inl ⟨rfl, h₂, h.src_mem_dVs⟩
  | cons z zs =>
      exact Or.inr ⟨z, zs, rfl, vwalkBet_cons_cons_iff.mp h⟩

/-- A walk between distinct vertices has at least two vertices. -/
theorem VWalkBet.length_ge_two_of_ne (h : VWalkBet G u p v) (hne : u ≠ v) :
    2 ≤ p.length := by
  rcases h.cases with ⟨-, hEq, -⟩ | ⟨z, zs, rfl, -⟩
  · exact absurd hEq hne
  · simp

/-- A walk from `u` to `v` with at least two vertices can be written as `u :: zs ++ [v]`. This
representation is what turns `reachable1` into a statement about lists. -/
theorem VWalkBet.exists_eq_cons_append (h : VWalkBet G u p v)
    (hlen : 2 ≤ p.length) : ∃ zs, p = u :: zs ++ [v] := by
  obtain ⟨zs, rfl⟩ := h.exists_cons
  cases zs with
  | nil => simp at hlen
  | cons a zs =>
      have hlast : (a :: zs).getLast? = some v := by
        have := h.getLast?_eq
        rwa [List.getLast?_cons_cons] at this
      obtain ⟨ws, hws⟩ := List.getLast?_eq_some_iff.mp hlast
      exact ⟨ws, by rw [hws]; simp⟩

/-- Isabelle's `vwalk_then_edge`: a walk that goes somewhere else starts by
leaving.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`vwalk_then_edge`)][abdulaziz2025graphtraversalafp]. -/
theorem VWalkBet.exists_edge_of_ne (h : VWalkBet G u p v) (hne : u ≠ v) :
    ∃ z, (u, z) ∈ G := by
  rcases h.cases with ⟨-, hEq, -⟩ | ⟨z, -, -, he, -⟩
  · exact absurd hEq hne
  · exact ⟨z, he⟩

/-- Isabelle's `induct_vwalk_bet`, the induction principle the search
algorithms actually use: a singleton, or an edge in front of a walk already
known to reach the target.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`induct_vwalk_bet`)][abdulaziz2025graphtraversalafp]. -/
theorem induct_vwalk_bet {P : List V → V → V → Prop} (h : VWalkBet G u p v)
    (single : ∀ z, z ∈ dVs G → P [z] z z)
    (cons : ∀ a b zs c, (a, b) ∈ G → VWalkBet G b (b :: zs) c →
      P (b :: zs) b c → P (a :: b :: zs) a c) : P p u v := by
  have key : ∀ {p}, VWalk G p → ∀ {u v}, VWalkBet G u p v → P p u v := by
    intro p hw
    induction hw with
    | nil => intro u v h; exact absurd rfl h.ne_nil
    | single hv =>
        intro u v h
        have h₁ := h.head?_eq
        have h₂ := h.getLast?_eq
        simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at h₁ h₂
        subst h₁; subst h₂
        exact single _ hv
    | cons he _ ih =>
        intro u v h
        have h₁ := h.head?_eq
        simp only [List.head?_cons, Option.some.injEq] at h₁
        subst h₁
        have htail := (vwalkBet_cons_cons_iff.mp h).2
        exact cons _ _ _ _ he htail (ih htail)
  exact key h.walk h

/-- A nonempty prefix of a walk from `u` to `v` is a walk from `u` to the prefix's last vertex.
This is Isabelle's `vwalk_bet_prefix_is_vwalk_bet`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`vwalk_bet_prefix_is_vwalk_bet`)][abdulaziz2025graphtraversalafp]. -/
theorem VWalkBet.prefix (h : VWalkBet G u (p ++ q) v) (hp : p ≠ []) :
    VWalkBet G u p (p.getLast hp) := by
  refine ⟨h.walk.of_append_left, hp, ?_, List.getLast?_eq_some_getLast hp⟩
  have := h.head?_eq
  rwa [List.head?_append_of_ne_nil p hp] at this

/-- A nonempty suffix of a walk from `u` to `v` is a walk from the suffix's head to `v`. This is
Isabelle's `vwalk_bet_suffix_is_vwalk_bet`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`vwalk_bet_suffix_is_vwalk_bet`)][abdulaziz2025graphtraversalafp]. -/
theorem VWalkBet.suffix (h : VWalkBet G u (p ++ q) v) (hq : q ≠ []) :
    VWalkBet G (q.head hq) q v := by
  refine ⟨h.walk.of_append_right, hq, List.head?_eq_some_head hq, ?_⟩
  have := h.getLast?_eq
  rwa [List.getLast?_append_of_ne_nil p hq] at this

/-- Splitting a walk at a displayed interior vertex, the pair of Isabelle's
`vwalk_bet_pref` and `vwalk_bet_suff`.  The vertex itself belongs to both
halves, which is what makes the halves compose again.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`, `vwalk_bet_pref`
and `vwalk_bet_suff`)][abdulaziz2025graphtraversalafp]. -/
theorem VWalkBet.split (h : VWalkBet G u (xs ++ x :: ys) v) :
    VWalkBet G u (xs ++ [x]) x ∧ VWalkBet G x (x :: ys) v := by
  constructor
  · have hw : VWalk G (xs ++ [x]) := by
      have h' : VWalk G ((xs ++ [x]) ++ ys) := by
        simpa [List.append_assoc] using h.walk
      exact h'.of_append_left
    have hhead : (xs ++ [x]).head? = some u := by
      cases xs with
      | nil => simpa using h.head?_eq
      | cons a xs => simpa using h.head?_eq
    exact ⟨hw, by simp, hhead, by simp⟩
  · refine ⟨h.walk.of_append_right, by simp, rfl, ?_⟩
    have := h.getLast?_eq
    rwa [List.getLast?_append_of_ne_nil xs (by simp)] at this

/-- The suffix half of a walk split at a displayed vertex is a walk from that vertex to the
original target. This is Isabelle's `split_vwalk`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`split_vwalk`)][abdulaziz2025graphtraversalafp]. -/
theorem VWalkBet.split_right (h : VWalkBet G u (xs ++ x :: ys) v) :
    VWalkBet G x (x :: ys) v :=
  h.split.2

/-- Any vertex of a walk splits it into a walk to that vertex and a walk from it, with the original
list recovered by splicing the two as `q ++ r.tail`. This is what the searches need, but it
isn't Isabelle's `vwalk_bet_vertex_decomp`: that function uses indefinite description to fix
one decomposition for every input, and its specification lemmas talk about that chosen value.
The existential here names no particular decomposition.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`vwalk_bet_vertex_decomp`)][abdulaziz2025graphtraversalafp]; the existential form here names no
chosen decomposition. -/
theorem VWalkBet.split_of_mem (h : VWalkBet G u p v) {z : V} (hz : z ∈ p) :
    ∃ q r, p = q ++ r.tail ∧ VWalkBet G u q z ∧ VWalkBet G z r v := by
  obtain ⟨xs, ys, rfl⟩ := List.append_of_mem hz
  exact ⟨xs ++ [z], z :: ys, by simp [List.append_assoc], h.split⟩

/-- A walk from `u` to `v` and one from `v` to `w` splice to a walk from `u` to `w` on the list `p
++ q.tail`. The shared vertex appears once, so lengths add the way distance arguments expect.
This is Isabelle's `vwalk_bet_transitive`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`vwalk_bet_transitive`)][abdulaziz2025graphtraversalafp]. -/
theorem VWalkBet.trans (h₁ : VWalkBet G u p v) (h₂ : VWalkBet G v q w) :
    VWalkBet G u (p ++ q.tail) w := by
  obtain ⟨zs, rfl⟩ := h₂.exists_cons
  have hw : VWalk G (p ++ zs) := by
    have := h₁.walk.concat h₂.walk (by simp) (fun hp => ?_)
    · simpa using this
    · have hlast := h₁.getLast?_eq
      rw [List.getLast?_eq_some_getLast hp] at hlast
      exact Option.some.inj hlast
  refine ⟨by simpa using hw, by simp [h₁.ne_nil], ?_, ?_⟩
  · rw [List.head?_append_of_ne_nil p h₁.ne_nil]
    exact h₁.head?_eq
  · cases zs with
    | nil =>
        have h₂' := h₂.getLast?_eq
        simp only [List.getLast?_singleton, Option.some.injEq] at h₂'
        simpa [h₂'] using h₁.getLast?_eq
    | cons a zs =>
        rw [show (v :: a :: zs).tail = a :: zs from rfl,
          List.getLast?_append_of_ne_nil p (by simp)]
        have := h₂.getLast?_eq
        rwa [List.getLast?_cons_cons] at this

/-- Isabelle's `vwalk_bet_transitive_2`, splicing by dropping the shared vertex
from the first walk instead of the second.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`vwalk_bet_transitive_2`)][abdulaziz2025graphtraversalafp]. -/
theorem VWalkBet.trans_dropLast (h₁ : VWalkBet G u p v) (h₂ : VWalkBet G v q w) :
    VWalkBet G u (p.dropLast ++ q) w := by
  obtain ⟨xs, rfl⟩ := h₁.exists_append_singleton
  obtain ⟨ys, rfl⟩ := h₂.exists_cons
  have := h₁.trans h₂
  simpa [List.append_assoc] using this

/-- Isabelle's `vwalk_concat_2`, the plain-walk version of
`VWalkBet.trans_dropLast`: the second walk comes across whole and the shared
vertex is dropped from the first.  An empty first walk is allowed, as it is
in Isabelle, since the meeting hypothesis only speaks when there's a last
vertex to meet at.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`vwalk_concat_2`)][abdulaziz2025graphtraversalafp]. -/
theorem VWalk.concat_dropLast (hp : VWalk G p) (hq : VWalk G q) (hq' : q ≠ [])
    (hm : ∀ h : p ≠ [], p.getLast h = q.head hq') : VWalk G (p.dropLast ++ q) := by
  by_cases hp' : p = []
  · subst hp'; simpa using hq
  · have hbet := (hp.vwalkBet_head_getLast hp').trans_dropLast
      (show VWalkBet G (p.getLast hp') q (q.getLast hq') from by
        rw [hm hp']; exact hq.vwalkBet_head_getLast hq')
    exact hbet.walk

/-- Three walks that meet at their endpoints splice to one walk, each shared
vertex appearing once. This is Isabelle's
`vwalk_bet_append_append_is_vwalk_bet`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`vwalk_bet_append_append_is_vwalk_bet`)][abdulaziz2025graphtraversalafp]. -/
theorem VWalkBet.trans₃ (h₁ : VWalkBet G u p v) (h₂ : VWalkBet G v q w)
    (h₃ : VWalkBet G w r x) : VWalkBet G u (p ++ q.tail ++ r.tail) x := by
  have := (h₁.trans h₂).trans h₃
  exact this

/-- A walk between endpoints in `G` is one in any graph that contains `G`, with the same list and
endpoints. This is Isabelle's `vwalk_bet_subset`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`vwalk_bet_subset`)][abdulaziz2025graphtraversalafp]. -/
theorem VWalkBet.mono (hGH : G ⊆ H) (h : VWalkBet G u p v) : VWalkBet H u p v :=
  ⟨h.walk.mono hGH, h.ne_nil, h.head?_eq, h.getLast?_eq⟩

/-- The empty graph has no walk between any two endpoints, since it has no vertices. This is
Isabelle's `not_vwalk_bet_empty`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`not_vwalk_bet_empty`)][abdulaziz2025graphtraversalafp]. -/
theorem not_vwalkBet_empty : ¬ VWalkBet (∅ : DGraph V) u p v := by
  intro h
  exact h.ne_nil (vwalk_empty_iff.mp h.walk)

/-- A walk between distinct vertices shows the graph has an edge, Isabelle's
`vwalk_bet_hd_neq_last_implies_edges_nonempty`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`vwalk_bet_hd_neq_last_implies_edges_nonempty`)][abdulaziz2025graphtraversalafp]. -/
theorem VWalkBet.graph_ne_empty_of_ne (h : VWalkBet G u p v) (hne : u ≠ v) :
    G ≠ ∅ := by
  obtain ⟨z, hz⟩ := h.exists_edge_of_ne hne
  exact Set.nonempty_iff_ne_empty.mp ⟨(u, z), hz⟩


/-! ## Walks after inserting an edge

`vwalk_insertE` and `vwalk_bet_insertE` are Isabelle's case splits for an
induction over the edges of a graph, and they're stated as eliminators
with the source's hypotheses rather than tidied into a disjunction.  That
choice preserves two things a tidier statement might quietly change.

First, the split is local.  A walk with an edge gives up its first step, as
either the inserted edge alone or an edge of the old graph, while the rest of
the walk still lives in `insert e G`.  Neither lemma says that the whole
walk lies in `G`, that it uses `e` at most once, or that it decomposes into
old walks joined by `e`.

Second, the cases overlap.  A singleton can owe its vertex to `e` and to `G`
at the same time, a self-loop makes it both a source and a target, and the
first edge of a longer walk can be `e` while also already belonging to `G`.
The handlers therefore aren't a partition, and a caller shouldn't read
exclusivity into them. -/

/-- Isabelle's `vwalk_insertE`.  The empty walk comes first, then the three
ways a singleton can appear — its vertex is the target of `e`, the source of
`e`, or already a vertex of `G` — and finally the two origins of a first
edge.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`vwalk_insertE`)][abdulaziz2025graphtraversalafp]. -/
theorem vwalk_insertE {P : Prop} {e : V × V} (h : VWalk (insert e G) p)
    (nil : p = [] → P)
    (sing1 : ∀ a z, p = [z] → e = (a, z) → P)
    (sing2 : ∀ a z, p = [z] → e = (z, a) → P)
    (sing_mem : ∀ z, p = [z] → z ∈ dVs G → P)
    (in_e : ∀ zs a b, VWalk {e} [a, b] → VWalk (insert e G) (b :: zs) →
      p = a :: b :: zs → P)
    (in_G : ∀ zs a b, VWalk G [a, b] → VWalk (insert e G) (b :: zs) →
      p = a :: b :: zs → P) : P := by
  cases h with
  | nil => exact nil rfl
  | single hz =>
      obtain ⟨a, ha | ha⟩ := hz
      · rcases ha with rfl | ha
        · exact sing2 a _ rfl rfl
        · exact sing_mem _ rfl (mem_dVs_of_edge_left ha)
      · rcases ha with rfl | ha
        · exact sing1 a _ rfl rfl
        · exact sing_mem _ rfl (mem_dVs_of_edge_right ha)
  | cons he hw =>
      rcases he with rfl | he
      · exact in_e _ _ _ (vwalk_pair_iff.mpr (by simp)) hw rfl
      · exact in_G _ _ _ (vwalk_pair_iff.mpr he) hw rfl

/-- Isabelle's `vwalk_bet_insertE`, with the endpoints carried through the
two edge cases: the first step is itself a walk between its endpoints, in
`{e}` or in `G`, and the remainder reaches the original target from there.

Two quirks of the source statement are kept on purpose, since dropping them
would make this a different lemma.  The empty case can't happen — `p = []`
contradicts `h` outright — yet Isabelle asks for a handler that also assumes
`u ∈ dVs (insert e G)` and `u = v`, so the handler is here and the proof
never needs it.  And the singleton cases appear in the opposite order from
`vwalk_insertE`, source before target, with neither of those two handlers
mentioning `u` or `v`; a caller that needs the endpoint equalities recovers
them from `h`, as the third handler illustrates by stating them.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`vwalk_bet_insertE`)][abdulaziz2025graphtraversalafp]. -/
theorem vwalk_bet_insertE {P : Prop} {e : V × V}
    (h : VWalkBet (insert e G) u p v)
    (nil : u ∈ dVs (insert e G) → u = v → p = [] → P)
    (sing1 : ∀ a b, p = [a] → e = (a, b) → P)
    (sing2 : ∀ a b, p = [b] → e = (a, b) → P)
    (sing_mem : ∀ z, p = [z] → z = u → z = v → z ∈ dVs G → P)
    (in_e : ∀ zs b, VWalkBet {e} u [u, b] b →
      VWalkBet (insert e G) b (b :: zs) v → p = u :: b :: zs → P)
    (in_G : ∀ zs b, VWalkBet G u [u, b] b →
      VWalkBet (insert e G) b (b :: zs) v → p = u :: b :: zs → P) : P := by
  refine vwalk_insertE h.walk (fun hp => absurd hp h.ne_nil) ?_ ?_ ?_ ?_ ?_
  · intro a z hp he
    exact sing2 a z hp he
  · intro a z hp he
    exact sing1 z a hp he
  · intro z hp hz
    subst hp
    have h₁ := h.head?_eq
    have h₂ := h.getLast?_eq
    simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at h₁ h₂
    exact sing_mem z rfl h₁ h₂ hz
  · intro zs a b hpair _ hp
    subst hp
    have h₁ := h.head?_eq
    simp only [List.head?_cons, Option.some.injEq] at h₁
    subst h₁
    exact in_e zs b ⟨hpair, by simp, rfl, rfl⟩ (vwalkBet_cons_cons_iff.mp h).2 rfl
  · intro zs a b hpair _ hp
    subst hp
    have h₁ := h.head?_eq
    simp only [List.head?_cons, Option.some.injEq] at h₁
    subst h₁
    exact in_G zs b ⟨hpair, by simp, rfl, rfl⟩ (vwalkBet_cons_cons_iff.mp h).2 rfl

/-! ## Edges of a walk -/

/-- The consecutive pairs of a list, Isabelle's `edges_of_vwalk`.  The
definition doesn't mention a graph, which lets it serve both as a walk
characterization and as the distinctness condition for trails.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`edges_of_vwalk`)][abdulaziz2025graphtraversalafp]. -/
def edgesOfWalk {V : Type*} : List V → List (V × V)
  | [] => []
  | [_] => []
  | u :: v :: p => (u, v) :: edgesOfWalk (v :: p)

/-- The empty list has no consecutive pairs. -/
@[simp]
theorem edgesOfWalk_nil : edgesOfWalk ([] : List V) = [] := rfl

/-- A singleton list has no consecutive pairs, so a singleton walk uses no edge. -/
@[simp]
theorem edgesOfWalk_singleton : edgesOfWalk [v] = [] := rfl

/-- The consecutive pairs of `u :: v :: p` are `(u, v)` followed by the pairs of `v :: p`. -/
@[simp]
theorem edgesOfWalk_cons_cons :
    edgesOfWalk (u :: v :: p) = (u, v) :: edgesOfWalk (v :: p) := rfl

/-- A list of `n` vertices has `n - 1` consecutive pairs, with truncated subtraction covering the
empty list. This is Isabelle's `edges_of_vwalk_length`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`edges_of_vwalk_length`)][abdulaziz2025graphtraversalafp]. -/
theorem edgesOfWalk_length : (edgesOfWalk p).length = p.length - 1 := by
  induction p using edgesOfWalk.induct with
  | case1 => rfl
  | case2 a => rfl
  | case3 u v p ih => simp [ih]

/-- A list is a chain exactly when the relation holds of each consecutive
pair. -/
theorem isChain_iff_edgesOfWalk {r : V → V → Prop} :
    List.IsChain r p ↔ ∀ e ∈ edgesOfWalk p, r e.1 e.2 := by
  induction p using edgesOfWalk.induct with
  | case1 => simp
  | case2 a => simp
  | case3 u v p ih =>
      constructor
      · intro h e he
        have he' : r u v ∧ List.IsChain r (v :: p) := by
          cases h with
          | cons_cons h₁ h₂ => exact ⟨h₁, h₂⟩
        simp only [edgesOfWalk_cons_cons, List.mem_cons] at he
        rcases he with rfl | he
        · exact he'.1
        · exact ih.mp he'.2 e he
      · intro h
        refine List.IsChain.cons_cons (h (u, v) (by simp)) ?_
        exact ih.mpr (fun e he => h e (by simp [he]))

/-- A list is a walk in `G` exactly when each of its consecutive pairs is an edge of `G` and each
of its vertices lies in `dVs G`. The vertex clause is what the singleton case needs. -/
theorem vwalk_iff_edgesOfWalk :
    VWalk G p ↔ (∀ e ∈ edgesOfWalk p, e ∈ G) ∧ ∀ z ∈ p, z ∈ dVs G := by
  rw [vwalk_iff_isChain, isChain_iff_edgesOfWalk]

/-- Every consecutive pair of a walk is an edge of the graph. This is Isabelle's
`vwalk_ball_edges`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`vwalk_ball_edges`)][abdulaziz2025graphtraversalafp]. -/
theorem VWalk.mem_graph_of_mem_edges (h : VWalk G p) {e : V × V}
    (he : e ∈ edgesOfWalk p) : e ∈ G :=
  (vwalk_iff_edgesOfWalk.mp h).1 e he

/-- Every consecutive pair of a walk between endpoints is an edge of the graph. -/
theorem VWalkBet.edges_subset (h : VWalkBet G u p v) :
    ∀ e ∈ edgesOfWalk p, e ∈ G :=
  fun _ he => h.walk.mem_graph_of_mem_edges he

/-- Both components of a consecutive pair of a list occur in that list. This is Isabelle's
`v_in_edge_in_vwalk`, and it mentions no graph.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`v_in_edge_in_vwalk`)][abdulaziz2025graphtraversalafp]. -/
theorem mem_of_mem_edgesOfWalk {e : V × V} (h : e ∈ edgesOfWalk p) :
    e.1 ∈ p ∧ e.2 ∈ p := by
  have key : ∀ {p}, ∀ {e : V × V}, e ∈ edgesOfWalk p → e.1 ∈ p ∧ e.2 ∈ p := by
    intro p
    induction p using edgesOfWalk.induct with
    | case1 => intro e h; simp at h
    | case2 a => intro e h; simp at h
    | case3 u v p ih =>
        intro e h
        simp only [edgesOfWalk_cons_cons, List.mem_cons] at h
        rcases h with rfl | h
        · exact ⟨by simp, by simp⟩
        · exact ⟨List.mem_cons_of_mem _ (ih h).1, List.mem_cons_of_mem _ (ih h).2⟩
  exact key h

/-- Isabelle's `edges_in_vwalk_split`: a consecutive pair can be displayed in
place.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`edges_in_vwalk_split`)][abdulaziz2025graphtraversalafp]. -/
theorem edgesOfWalk_split (h : (u, v) ∈ edgesOfWalk p) :
    ∃ xs ys, p = xs ++ [u, v] ++ ys := by
  have key : ∀ {p}, (u, v) ∈ edgesOfWalk p → ∃ xs ys, p = xs ++ [u, v] ++ ys := by
    intro p
    induction p using edgesOfWalk.induct with
    | case1 => intro h; simp at h
    | case2 a => intro h; simp at h
    | case3 a b p ih =>
        intro h
        simp only [edgesOfWalk_cons_cons, List.mem_cons, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩ | h
        · exact ⟨[], p, by simp⟩
        · obtain ⟨xs, ys, hxs⟩ := ih h
          exact ⟨a :: xs, ys, by simp [hxs, List.append_assoc]⟩
  exact key h

/-- Isabelle's `distinct_edges_of_vwalk`: distinct vertices give distinct
edges, since an edge's source would otherwise repeat.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`distinct_edges_of_vwalk`)][abdulaziz2025graphtraversalafp]. -/
theorem nodup_edgesOfWalk (h : p.Nodup) : (edgesOfWalk p).Nodup := by
  have key : ∀ {p : List V}, p.Nodup → (edgesOfWalk p).Nodup := by
    intro p
    induction p using edgesOfWalk.induct with
    | case1 => intro _; simp
    | case2 a => intro _; simp
    | case3 u v p ih =>
        intro h
        rw [List.nodup_cons] at h
        rw [edgesOfWalk_cons_cons, List.nodup_cons]
        refine ⟨fun he => h.1 (mem_of_mem_edgesOfWalk he).1, ih h.2⟩
  exact key h

/-- The vertices of the graph formed by a list's consecutive pairs all occur in the list. The
inclusion can be strict, since a singleton list has no pairs. This is Isabelle's
`edges_of_vwalk_dVs`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`edges_of_vwalk_dVs`)][abdulaziz2025graphtraversalafp]. -/
theorem dVs_edgesOfWalk_subset :
    dVs {e | e ∈ edgesOfWalk p} ⊆ {z | z ∈ p} := by
  rintro z ⟨a, h | h⟩
  · exact (mem_of_mem_edgesOfWalk h).1
  · exact (mem_of_mem_edgesOfWalk h).2

/-- If a list walks in one graph but not another, either one of its edges or
one of its vertices witnesses the difference.  This is Isabelle's
`vwalk_not_vwalk`, and the edge characterization makes the proof a case split
rather than an induction.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`vwalk_not_vwalk`)][abdulaziz2025graphtraversalafp]. -/
theorem VWalk.exists_mem_diff (h : VWalk G p) (h' : ¬ VWalk H p) :
    (∃ e ∈ edgesOfWalk p, e ∈ G \ H) ∨ (∃ z ∈ p, z ∈ dVs G \ dVs H) := by
  by_cases hv : ∀ z ∈ p, z ∈ dVs H
  · left
    by_contra hc
    push Not at hc
    refine h' (vwalk_iff_edgesOfWalk.mpr ⟨fun e he => ?_, hv⟩)
    have heG := h.mem_graph_of_mem_edges he
    by_contra heH
    exact hc e he ⟨heG, heH⟩
  · right
    push Not at hv
    obtain ⟨z, hz, hzH⟩ := hv
    exact ⟨z, hz, h.mem_dVs hz, hzH⟩

/-- A trail from `u` to `v` in `G`: a walk from `u` to `v` whose consecutive pairs are pairwise
distinct. Vertices may still repeat. This is Isabelle's `vtrail`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`vtrail`)][abdulaziz2025graphtraversalafp]. -/
def VTrail {V : Type*} (G : DGraph V) (u : V) (p : List V) (v : V) : Prop :=
  VWalkBet G u p v ∧ (edgesOfWalk p).Nodup

/-- A trail is a walk between the same endpoints. -/
theorem VTrail.vwalkBet (h : VTrail G u p v) : VWalkBet G u p v := h.1

/-- A trail's consecutive pairs are pairwise distinct. -/
theorem VTrail.nodup_edges (h : VTrail G u p v) : (edgesOfWalk p).Nodup := h.2

/-- Every vertex of a trail is a vertex of the graph. -/
theorem VTrail.mem_dVs (h : VTrail G u p v) {z : V} (hz : z ∈ p) : z ∈ dVs G :=
  h.1.mem_dVs hz

/-- Both endpoints of a trail are vertices of the graph. -/
theorem VTrail.endpoints_mem_dVs (h : VTrail G u p v) : u ∈ dVs G ∧ v ∈ dVs G :=
  h.1.endpoints_mem_dVs

/-! ## Reachability is the existence of a walk -/

/-- A walk from `u` to `v` makes `v` reachable from `u`. This is Isabelle's `reachable_vwalk_betD`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`reachable_vwalk_betD`)][abdulaziz2025graphtraversalafp]. -/
theorem VWalkBet.reachable (h : VWalkBet G u p v) : RepresentedGraph.reachable G u v :=
  induct_vwalk_bet (P := fun _ a b => RepresentedGraph.reachable G a b) h
    (fun _ hz => reachable_refl hz)
    (fun _ _ _ _ he _ ih => reachable_trans (reachable_edge he) ih)

/-- A nonempty walk makes its last vertex reachable from its head. This is Isabelle's
`vwalk_reachable`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`vwalk_reachable`)][abdulaziz2025graphtraversalafp]. -/
theorem VWalk.reachable_head_getLast (h : VWalk G p) (hp : p ≠ []) :
    reachable G (p.head hp) (p.getLast hp) :=
  (h.vwalkBet_head_getLast hp).reachable

/-- Any vertex on a walk is reachable from the source, and reaches the
target. -/
theorem VWalkBet.reachable_of_mem (h : VWalkBet G u p v) {z : V} (hz : z ∈ p) :
    RepresentedGraph.reachable G u z ∧ RepresentedGraph.reachable G z v := by
  obtain ⟨q, r, -, hq, hr⟩ := h.split_of_mem hz
  exact ⟨hq.reachable, hr.reachable⟩

/-- Reachability comes with an explicit walk between the endpoints. This is Isabelle's
`reachable_vwalk`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`reachable_vwalk`)][abdulaziz2025graphtraversalafp]. -/
theorem reachable_exists_vwalkBet (h : reachable G u v) :
    ∃ p, VWalkBet G u p v := by
  refine converse_reachable_induct (P := fun z => ∃ p, VWalkBet G z p v) h ?_ ?_
  · exact fun hv => ⟨[v], vwalkBet_singleton hv⟩
  · rintro a b he _ ⟨p, hp⟩
    exact ⟨a :: p, hp.cons_of_edge he⟩

/-- `u` reaches `v` in `G` exactly when some list is a walk from `u` to `v`. This is Isabelle's
`reachable_vwalk_bet_iff`, the form in which arguments move between the closure and lists.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`reachable_vwalk_bet_iff`)][abdulaziz2025graphtraversalafp]. -/
theorem reachable_iff_exists_vwalkBet :
    reachable G u v ↔ ∃ p, VWalkBet G u p v :=
  ⟨reachable_exists_vwalkBet, fun ⟨_, h⟩ => h.reachable⟩

/-- Isabelle's `vwalk_reachable1`: a list with a displayed first and last
vertex and anything at all between them still takes at least one edge.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`vwalk_reachable1`)][abdulaziz2025graphtraversalafp]. -/
theorem reachable1_of_vwalk_cons_append (h : VWalk G (u :: p ++ [v])) :
    reachable1 G u v := by
  have key : ∀ p u, VWalk G (u :: p ++ [v]) → reachable1 G u v := by
    intro p
    induction p with
    | nil =>
        intro u h
        exact .single (by simpa [vwalk_pair_iff] using h)
    | cons a p ih =>
        intro u h
        exact Relation.TransGen.head h.edge_of_cons_cons (ih a h.of_cons_cons)
  exact key p u h

/-- One-or-more-step reachability comes with a walk whose first and last vertices are displayed,
whatever lies between them. This is Isabelle's `reachable1_vwalk`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`reachable1_vwalk`)][abdulaziz2025graphtraversalafp]. -/
theorem reachable1_exists_vwalk (h : reachable1 G u v) :
    ∃ p, VWalk G (u :: p ++ [v]) := by
  obtain ⟨b, he, hb⟩ := Relation.TransGen.head'_iff.mp h
  obtain ⟨q, hq⟩ := reachable_exists_vwalkBet ⟨mem_dVs_of_edge_right he, hb⟩
  obtain ⟨zs, hzs⟩ := hq.exists_append_singleton
  exact ⟨zs, by have := (hq.cons_of_edge he).walk; rwa [hzs] at this⟩

/-- `u` reaches `v` by one or more edges exactly when some list `u :: p ++ [v]` is a walk. The
displayed ends are what force at least one edge, since `p` may be empty. This is Isabelle's
`reachable1_vwalk_iff`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`reachable1_vwalk_iff`)][abdulaziz2025graphtraversalafp]. -/
theorem reachable1_iff_exists_vwalk :
    reachable1 G u v ↔ ∃ p, VWalk G (u :: p ++ [v]) :=
  ⟨reachable1_exists_vwalk, fun ⟨_, h⟩ => reachable1_of_vwalk_cons_append h⟩

/-- One-or-more-step reachability as a walk between endpoints with at least
one edge.  Length at least two and a nonempty edge list say the same thing,
by `edgesOfWalk_length`. -/
theorem reachable1_iff_exists_vwalkBet :
    reachable1 G u v ↔ ∃ p, VWalkBet G u p v ∧ 2 ≤ p.length := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := reachable1_exists_vwalk h
    refine ⟨u :: p ++ [v], ⟨hp, by simp, rfl, ?_⟩, by simp⟩
    exact List.getLast?_append_of_ne_nil (u :: p) (by simp)
  · rintro ⟨p, hp, hlen⟩
    obtain ⟨zs, rfl⟩ := hp.exists_eq_cons_append hlen
    exact reachable1_of_vwalk_cons_append hp.walk

/-- One-or-more-step reachability is also a walk between the endpoints whose list of consecutive
pairs isn't empty. -/
theorem reachable1_iff_exists_vwalkBet_edges :
    reachable1 G u v ↔ ∃ p, VWalkBet G u p v ∧ edgesOfWalk p ≠ [] := by
  rw [reachable1_iff_exists_vwalkBet]
  refine exists_congr fun p => and_congr_right fun hp => ?_
  have hpos := hp.length_pos
  constructor
  · intro hlen he
    have := edgesOfWalk_length (p := p)
    rw [he] at this
    simp at this
    omega
  · intro he
    by_contra hlen
    push Not at hlen
    apply he
    have : p.length = 1 := by omega
    obtain ⟨z, hz⟩ : ∃ z, p = [z] := by
      cases p with
      | nil => simp at this
      | cons a p => cases p with
        | nil => exact ⟨a, rfl⟩
        | cons b p => simp at this
    rw [hz]
    rfl

/-- `u` reaches `v` exactly when `u = v` with `u ∈ dVs G`, or some list `u :: p ++ [v]` is a walk.
This is Isabelle's `reachable_vwalk_iff2`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`reachable_vwalk_iff2`)][abdulaziz2025graphtraversalafp]. -/
theorem reachable_iff_eq_or_exists_vwalk :
    reachable G u v ↔ (u = v ∧ u ∈ dVs G) ∨ ∃ p, VWalk G (u :: p ++ [v]) := by
  rw [reachable_iff_eq_or_reachable1, reachable1_iff_exists_vwalk]

/-- Reachability in `G` gives reachability in `G ∪ H`. This and the next lemma are the two clauses
of Isabelle's `reachable_Union_1`, and both are immediate from `reachable_mono`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`reachable_Union_1`)][abdulaziz2025graphtraversalafp]. -/
theorem reachable_union_left (h : reachable G u v) : reachable (G ∪ H) u v :=
  reachable_mono Set.subset_union_left h

/-- Reachability in `G` gives reachability in `H ∪ G`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`reachable_Union_1`)][abdulaziz2025graphtraversalafp]. -/
theorem reachable_union_right (h : reachable G u v) : reachable (H ∪ G) u v :=
  reachable_mono Set.subset_union_right h

/-! ## Removing cycles

Isabelle offers two things here.  `vwalk_remove_cycleE` cleans the interior
of a list with displayed endpoints, while the `vwalk_bet_to_distinct`
function produces a distinct walk between endpoints by repeatedly removing a
closed subwalk that indefinite description chose for it.  Existence of a
distinct walk follows from the interior statement in a few lines, once the
case of equal endpoints is set aside, and that's what this section proves.
It doesn't define the function, so there's no defining equation here and no
induction principle built on a chosen decomposition; the existential isn't a
drop-in replacement for the function, and `VWalkBet.exists_distinct` says what
each form gives that the other doesn't.

Keeping the stronger interior statement matters either way.  Collapsing a
closed walk to a singleton is fine for distinctness between endpoints, but it
throws away the edge that `reachable1` cares about. -/

/-- A list that isn't `Nodup` displays some element twice, as `xs ++ z :: ys ++ z :: zs`. -/
private theorem exists_eq_append_cons_append_cons_of_not_nodup {p : List V}
    (h : ¬ p.Nodup) : ∃ xs z ys zs, p = xs ++ z :: ys ++ z :: zs := by
  induction p with
  | nil => simp at h
  | cons a p ih =>
      by_cases ha : a ∈ p
      · obtain ⟨xs, zs, rfl⟩ := List.append_of_mem ha
        exact ⟨[], a, xs, zs, by simp⟩
      · have h' : ¬ p.Nodup := fun hp => h (List.nodup_cons.mpr ⟨ha, hp⟩)
        obtain ⟨xs, z, ys, zs, rfl⟩ := ih h'
        exact ⟨a :: xs, z, ys, zs, by simp⟩

/-- A walk `u :: p ++ [v]` has a cleaned interior: some `p' ⊆ p` with `u :: p' ++ [v]` still a
walk, `p'` free of repeats, neither endpoint occurring in `p'`, and `p'` no longer than `p`.
The endpoints stay displayed, so at least one edge survives even when `u = v`. This is
Isabelle's `vwalk_remove_cycleE`, with the subset and length information kept because callers
usually need to know the cleaned walk didn't invent vertices or grow.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`vwalk_remove_cycleE`)][abdulaziz2025graphtraversalafp]. -/
theorem vwalk_remove_cycle (h : VWalk G (u :: p ++ [v])) :
    ∃ p', VWalk G (u :: p' ++ [v]) ∧ p'.Nodup ∧ u ∉ p' ∧ v ∉ p' ∧
      p' ⊆ p ∧ p'.length ≤ p.length := by
  have key : ∀ n, ∀ p : List V, p.length = n → VWalk G (u :: p ++ [v]) →
      ∃ p', VWalk G (u :: p' ++ [v]) ∧ p'.Nodup ∧ u ∉ p' ∧ v ∉ p' ∧
        p' ⊆ p ∧ p'.length ≤ p.length := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro p hlen h
        have finish : ∀ q : List V, VWalk G (u :: q ++ [v]) →
            q.length < p.length → q ⊆ p →
            ∃ p', VWalk G (u :: p' ++ [v]) ∧ p'.Nodup ∧ u ∉ p' ∧ v ∉ p' ∧
              p' ⊆ p ∧ p'.length ≤ p.length := by
          intro q hw hlt hsub
          obtain ⟨p', hw', hnd, hu, hv, hsub', hlen'⟩ :=
            ih q.length (by omega) q rfl hw
          exact ⟨p', hw', hnd, hu, hv, fun z hz => hsub (hsub' hz),
            le_trans hlen' hlt.le⟩
        by_cases hu : u ∈ p
        · obtain ⟨xs, ys, rfl⟩ := List.append_of_mem hu
          have hw : VWalk G (u :: ys ++ [v]) := by
            have h' : VWalk G ((u :: xs) ++ (u :: ys ++ [v])) := by
              simpa [List.append_assoc] using h
            exact h'.of_append_right
          exact finish ys hw (by simp only [List.length_append, List.length_cons]; omega)
            (fun _ hz => List.mem_append_right xs (List.mem_cons_of_mem _ hz))
        · by_cases hv : v ∈ p
          · obtain ⟨xs, ys, rfl⟩ := List.append_of_mem hv
            have hw : VWalk G (u :: xs ++ [v]) := by
              have h' : VWalk G ((u :: xs ++ [v]) ++ (ys ++ [v])) := by
                simpa [List.append_assoc] using h
              exact h'.of_append_left
            exact finish xs hw (by simp only [List.length_append, List.length_cons]; omega)
              (fun _ hz => List.mem_append_left _ hz)
          · by_cases hnd : p.Nodup
            · exact ⟨p, h, hnd, hu, hv, List.Subset.refl p, le_rfl⟩
            · obtain ⟨xs, z, ys, zs, rfl⟩ :=
                exists_eq_append_cons_append_cons_of_not_nodup hnd
              have hw : VWalk G (u :: (xs ++ z :: zs) ++ [v]) := by
                have h' : VWalk G ((u :: xs) ++ z :: ys ++ z :: (zs ++ [v])) := by
                  simpa [List.append_assoc] using h
                have := h'.splice
                simpa [List.append_assoc] using this
              refine finish (xs ++ z :: zs) hw
                (by simp only [List.length_append, List.length_cons]; omega) ?_
              intro a ha
              simp only [List.mem_append, List.mem_cons] at ha ⊢
              tauto
  exact key p.length p rfl h

/-- A walk from `u` to `v` in `G` whose vertices are pairwise distinct. This is Isabelle's
`distinct_vwalk_bet`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`distinct_vwalk_bet`)][abdulaziz2025graphtraversalafp]. -/
def DistinctVWalkBet {V : Type*} (G : DGraph V) (u : V) (p : List V) (v : V) :
    Prop :=
  VWalkBet G u p v ∧ p.Nodup

/-- A distinct walk is a walk between the same endpoints. -/
theorem DistinctVWalkBet.vwalkBet (h : DistinctVWalkBet G u p v) :
    VWalkBet G u p v := h.1

/-- A distinct walk's vertices are pairwise distinct. -/
theorem DistinctVWalkBet.nodup (h : DistinctVWalkBet G u p v) : p.Nodup := h.2

/-- A walk with distinct vertices is a trail, since a repeated edge would repeat its source. -/
theorem DistinctVWalkBet.vtrail (h : DistinctVWalkBet G u p v) : VTrail G u p v :=
  ⟨h.1, nodup_edgesOfWalk h.2⟩

/-- Every walk between endpoints has a distinct walk between the same endpoints, using only
vertices of the original and no longer than it. Isabelle's
`vwalk_bet_to_distinct_is_distinct_vwalk_bet` says instead that one particular value,
`vwalk_bet_to_distinct E p`, is a distinct walk; it doesn't state the subset or length facts,
and this theorem in return names no particular walk and supports no rewriting with a defining
equation. Equal endpoints collapse to the singleton walk, which is the only distinct closed
walk there is; `vwalk_remove_cycle` is the one to use when an edge has to survive.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`vwalk_bet_to_distinct_is_distinct_vwalk_bet`)][abdulaziz2025graphtraversalafp]; the
existential, subset and length form is proved here. -/
theorem VWalkBet.exists_distinct (h : VWalkBet G u p v) :
    ∃ q, DistinctVWalkBet G u q v ∧ q ⊆ p ∧ q.length ≤ p.length := by
  by_cases hne : u = v
  · subst hne
    refine ⟨[u], ⟨vwalkBet_singleton h.src_mem_dVs, by simp⟩,
      by simpa using h.src_mem, ?_⟩
    have := h.length_pos
    simp
    omega
  · obtain ⟨zs, rfl⟩ := h.exists_eq_cons_append (h.length_ge_two_of_ne hne)
    obtain ⟨zs', hw, hnd, hu, hv, hsub, hlen⟩ := vwalk_remove_cycle h.walk
    have hnd' : (zs' ++ [v]).Nodup := by
      rw [List.nodup_append]
      refine ⟨hnd, by simp, ?_⟩
      intro a ha b hb
      simp only [List.mem_singleton] at hb
      subst hb
      rintro rfl
      exact hv ha
    refine ⟨u :: zs' ++ [v], ⟨⟨hw, by simp, rfl, ?_⟩, ?_⟩, ?_, by simp; omega⟩
    · exact List.getLast?_append_of_ne_nil (u :: zs') (by simp)
    · change (u :: (zs' ++ [v])).Nodup
      rw [List.nodup_cons]
      exact ⟨by simp [hu, hne], hnd'⟩
    · intro z hz
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz ⊢
      rcases hz with (rfl | hz) | rfl
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr (hsub hz))
      · exact Or.inr rfl

/-- Reachability can always be witnessed by a walk with no repeated vertex. Depth-first search
leans on this: its stack never repeats a vertex, so a distinct witness is the right thing to
compare against. -/
theorem reachable_exists_distinct_vwalkBet (h : reachable G u v) :
    ∃ p, DistinctVWalkBet G u p v := by
  obtain ⟨p, hp⟩ := reachable_exists_vwalkBet h
  obtain ⟨q, hq, -, -⟩ := hp.exists_distinct
  exact ⟨q, hq⟩

/-- A distinct walk is no longer than the number of vertices, when the vertex set is finite.
Mathlib's `Set.ncard` is the right cardinality here, since the vertex set is a `Set` that
happens to be finite rather than a `Finset` from the start. This is Isabelle's
`distinct_vwalk_bet_length_le_card_vertices`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`distinct_vwalk_bet_length_le_card_vertices`)][abdulaziz2025graphtraversalafp]. -/
theorem DistinctVWalkBet.length_le_ncard_vertices (h : DistinctVWalkBet G u p v)
    (hfin : (dVs G).Finite) : p.length ≤ (dVs G).ncard := by
  classical
  have hcard : p.toFinset.card ≤ hfin.toFinset.card := by
    apply Finset.card_le_card
    intro z hz
    rw [List.mem_toFinset] at hz
    rw [Set.Finite.mem_toFinset]
    exact h.1.mem_dVs hz
  rw [List.toFinset_card_of_nodup h.2] at hcard
  rwa [Set.ncard_eq_toFinset_card _ hfin]

/-- The same bound from finitely many edges, which is the hypothesis Isabelle takes.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`distinct_vwalk_bet_length_le_card_vertices`)][abdulaziz2025graphtraversalafp]. -/
theorem DistinctVWalkBet.length_le_ncard_vertices_of_finite
    (h : DistinctVWalkBet G u p v) (hfin : G.Finite) :
    p.length ≤ (dVs G).ncard :=
  h.length_le_ncard_vertices (finite_dVs_of_finite hfin)

/-- A list's tail is nonempty exactly when the list has more than one element. It's a list fact
rather than a walk fact, and it's what turns the length condition on a closed trail into a
nonempty tail. This is Isabelle's `tl_non_empty_conv`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`tl_non_empty_conv`)][abdulaziz2025graphtraversalafp]. -/
theorem tail_ne_nil_iff_one_lt_length {α : Type*} {l : List α} :
    l.tail ≠ [] ↔ 1 < l.length := by
  cases l with
  | nil => simp
  | cons a l => cases l <;> simp

/-- A closed walk at `v` in `G`: a walk from `v` to `v` with more than one vertex, hence with at
least one edge. The length condition rules out the singleton. This is Isabelle's
`closed_vwalk_bet`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`closed_vwalk_bet`)][abdulaziz2025graphtraversalafp]. -/
def ClosedVWalkBet {V : Type*} (G : DGraph V) (p : List V) (v : V) : Prop :=
  VWalkBet G v p v ∧ 1 < p.length

/-- A closed walk at `v` reaches `v` from `v` by one or more edges. -/
theorem ClosedVWalkBet.reachable1 (h : ClosedVWalkBet G p v) : reachable1 G v v :=
  reachable1_iff_exists_vwalkBet.mpr ⟨p, h.1, h.2⟩

/-- A closed trail at `v` in `G`: a trail from `v` to `v` with more than one vertex, hence with at
least one edge and no edge repeated. The length condition rules out the singleton trail, just
as it does for `ClosedVWalkBet`. This is Isabelle's `closed_vtrail`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`closed_vtrail`)][abdulaziz2025graphtraversalafp]. -/
def ClosedVTrail {V : Type*} (G : DGraph V) (p : List V) (v : V) : Prop :=
  VTrail G v p v ∧ 1 < p.length

/-- A closed trail at `v` is a trail from `v` to `v`. -/
theorem ClosedVTrail.vtrail (h : ClosedVTrail G p v) : VTrail G v p v := h.1

/-- A closed trail is a closed walk, forgetting that its edges are distinct. -/
theorem ClosedVTrail.closedVWalkBet (h : ClosedVTrail G p v) :
    ClosedVWalkBet G p v :=
  ⟨h.1.vwalkBet, h.2⟩

/-- A closed trail at `v` reaches `v` from `v` by one or more edges. -/
theorem ClosedVTrail.reachable1 (h : ClosedVTrail G p v) : reachable1 G v v :=
  h.closedVWalkBet.reachable1

/-- A closed trail has more than one vertex. This and the lemmas below name the components of a
closed trail, so endpoint arguments don't have to project through two definitions each time. -/
theorem ClosedVTrail.length_gt_one (h : ClosedVTrail G p v) : 1 < p.length := h.2

/-- A closed trail at `v` is a walk from `v` to `v`. -/
theorem ClosedVTrail.vwalkBet (h : ClosedVTrail G p v) : VWalkBet G v p v :=
  h.1.vwalkBet

/-- A closed trail's consecutive pairs are pairwise distinct. -/
theorem ClosedVTrail.nodup_edges (h : ClosedVTrail G p v) :
    (edgesOfWalk p).Nodup :=
  h.1.nodup_edges

/-- Every vertex of a closed trail is a vertex of the graph. -/
theorem ClosedVTrail.mem_dVs (h : ClosedVTrail G p v) {z : V} (hz : z ∈ p) :
    z ∈ dVs G :=
  h.1.mem_dVs hz

/-- The vertex a closed trail is closed at belongs to the graph. -/
theorem ClosedVTrail.endpoint_mem_dVs (h : ClosedVTrail G p v) : v ∈ dVs G :=
  h.1.endpoints_mem_dVs.1

/-- The vertex a closed trail is closed at occurs in the list. -/
theorem ClosedVTrail.endpoint_mem (h : ClosedVTrail G p v) : v ∈ p :=
  h.vwalkBet.src_mem

/-- A closed trail at `v` has head `v`. -/
theorem ClosedVTrail.head?_eq (h : ClosedVTrail G p v) : p.head? = some v :=
  h.vwalkBet.head?_eq

/-- A closed trail at `v` has last vertex `v`. -/
theorem ClosedVTrail.getLast?_eq (h : ClosedVTrail G p v) : p.getLast? = some v :=
  h.vwalkBet.getLast?_eq

/-- Isabelle's `closed_vtrail_implies_Cons`: a closed trail starts at its
vertex, with the rest of the list untouched.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`closed_vtrail_implies_Cons`)][abdulaziz2025graphtraversalafp]. -/
theorem ClosedVTrail.eq_cons_tail (h : ClosedVTrail G p v) : p = v :: p.tail := by
  obtain ⟨zs, rfl⟩ := h.vwalkBet.exists_cons
  rfl

/-- A closed trail's tail isn't empty. The length condition is doing real work here, because the
singleton trail at `v` satisfies every other clause of the definition. This is Isabelle's
`closed_vtrail_implies_tl_nonempty`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`closed_vtrail_implies_tl_nonempty`)][abdulaziz2025graphtraversalafp]. -/
theorem ClosedVTrail.tail_ne_nil (h : ClosedVTrail G p v) : p.tail ≠ [] :=
  tail_ne_nil_iff_one_lt_length.mpr h.2

/-- Isabelle's `closed_vtrail_hd_tl_in_vertices`: the vertex after the start
is a vertex of the graph.  Isabelle's total `hd` hides the nonemptiness
proof, which `h.tail_ne_nil` supplies here.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`closed_vtrail_hd_tl_in_vertices`)][abdulaziz2025graphtraversalafp]. -/
theorem ClosedVTrail.head_tail_mem_dVs (h : ClosedVTrail G p v)
    (ht : p.tail ≠ []) : p.tail.head ht ∈ dVs G :=
  h.mem_dVs (List.tail_subset p (List.head_mem ht))

/-- The edge a closed trail leaves by, which Isabelle's endpoint lemmas
don't name even though it's what the nonempty tail is usually wanted for. -/
theorem ClosedVTrail.edge_head_tail (h : ClosedVTrail G p v)
    (ht : p.tail ≠ []) : (v, p.tail.head ht) ∈ G := by
  have hp := h.eq_cons_tail
  obtain ⟨b, zs, hzs⟩ := List.exists_cons_of_ne_nil ht
  have : p = v :: b :: zs := by rw [hp, hzs]
  subst this
  simpa using h.vwalkBet.walk.edge_of_cons_cons

/-- A closed trail has at least one consecutive pair, not just a second vertex. -/
theorem ClosedVTrail.edgesOfWalk_ne_nil (h : ClosedVTrail G p v) :
    edgesOfWalk p ≠ [] := by
  intro he
  have hlen := h.2
  have := edgesOfWalk_length (p := p)
  rw [he] at this
  simp at this
  omega



/-! A displayed consecutive pair really is one of the edges, and appends keep
the edges of both halves.  These are the facts behind the trail prefix and
suffix lemmas, where a mere subset statement wouldn't be enough to carry
distinctness across. -/

/-- A pair displayed consecutively in a list is one of that list's consecutive pairs. This is the
converse of `edgesOfWalk_split`. -/
theorem mem_edgesOfWalk_append_pair : (u, v) ∈ edgesOfWalk (xs ++ [u, v] ++ ys) := by
  have key : ∀ xs : List V, (u, v) ∈ edgesOfWalk (xs ++ [u, v] ++ ys) := by
    intro xs
    induction xs with
    | nil => simp
    | cons a xs ih =>
        cases xs with
        | nil => simp
        | cons b xs =>
            have : (a :: b :: xs) ++ [u, v] ++ ys = a :: b :: (xs ++ [u, v] ++ ys) := rfl
            rw [this, edgesOfWalk_cons_cons]
            exact List.mem_cons_of_mem _ ih
  exact key xs

/-- Isabelle's `vwalk_vertex_has_edge`: every vertex of a list with at least
two vertices touches a consecutive pair.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`vwalk_vertex_has_edge`)][abdulaziz2025graphtraversalafp]. -/
theorem exists_mem_edgesOfWalk_of_mem (hlen : 2 ≤ p.length) {z : V} (hz : z ∈ p) :
    ∃ e ∈ edgesOfWalk p, e.1 = z ∨ e.2 = z := by
  obtain ⟨xs, ys, rfl⟩ := List.append_of_mem hz
  cases ys with
  | cons b ys =>
      refine ⟨(z, b), ?_, Or.inl rfl⟩
      have := mem_edgesOfWalk_append_pair (xs := xs) (ys := ys) (u := z) (v := b)
      simpa [List.append_assoc] using this
  | nil =>
      have hxs : xs ≠ [] := by
        rintro rfl
        simp at hlen
      obtain ⟨xs', a, rfl⟩ : ∃ xs' a, xs = xs' ++ [a] := by
        obtain ⟨xs', h⟩ := List.getLast?_eq_some_iff.mp (List.getLast?_eq_some_getLast hxs)
        exact ⟨xs', xs.getLast hxs, h⟩
      refine ⟨(a, z), ?_, Or.inr rfl⟩
      have := mem_edgesOfWalk_append_pair (xs := xs') (ys := []) (u := a) (v := z)
      simpa [List.append_assoc] using this

/-- Isabelle's `vwalk_not_vwalk_2`: a list with at least two vertices that
walks in `G` and not in `H` has an edge to blame, with no vertex alternative
left over.  The disjunction in `VWalk.exists_mem_diff` only survives because
of singletons, whose one vertex may belong to no edge of the list; here every
vertex touches a consecutive pair, so a vertex missing from `dVs H` turns
either of its pairs into an edge of `G` that `H` can't have.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`vwalk_not_vwalk_2`)][abdulaziz2025graphtraversalafp]. -/
theorem VWalk.exists_edge_mem_diff_of_length_ge_two (h : VWalk G p)
    (h' : ¬ VWalk H p) (hlen : 2 ≤ p.length) :
    ∃ e ∈ edgesOfWalk p, e ∈ G \ H := by
  rcases h.exists_mem_diff h' with hmem | ⟨z, hz, -, hzH⟩
  · exact hmem
  · obtain ⟨e, he, rfl | rfl⟩ := exists_mem_edgesOfWalk_of_mem hlen hz
    · exact ⟨e, he, h.mem_graph_of_mem_edges he,
        fun heH => hzH (fst_mem_dVs heH)⟩
    · exact ⟨e, he, h.mem_graph_of_mem_edges he,
        fun heH => hzH (snd_mem_dVs heH)⟩

/-- A list that walks from `u` to `v` in `G` and not in `H` has either an edge of `G` that `H`
lacks or a vertex that `H` doesn't have. Failing to walk between the same endpoints in `H` can
only mean failing to walk at all there, since the endpoint conditions are about the list. This
is Isabelle's `vwalk_bet_not_vwalk_bet`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`vwalk_bet_not_vwalk_bet`)][abdulaziz2025graphtraversalafp]. -/
theorem VWalkBet.exists_mem_diff (h : VWalkBet G u p v)
    (h' : ¬ VWalkBet H u p v) :
    (∃ e ∈ edgesOfWalk p, e ∈ G \ H) ∨ (∃ z ∈ p, z ∈ dVs G \ dVs H) :=
  h.walk.exists_mem_diff (fun hw => h' ⟨hw, h.ne_nil, h.head?_eq, h.getLast?_eq⟩)

/-- With at least two vertices, the vertex alternative disappears: a list that walks from `u` to
`v` in `G` and not in `H` has a consecutive pair that's an edge of `G` and not of `H`. This is
the content of Isabelle's `vwalk_bet_not_vwalk_bet_elim_2`, and the form the breadth-first
search actually applies.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`vwalk_bet_not_vwalk_bet_elim_2`)][abdulaziz2025graphtraversalafp]. -/
theorem VWalkBet.exists_edge_mem_diff_of_length_ge_two (h : VWalkBet G u p v)
    (h' : ¬ VWalkBet H u p v) (hlen : 2 ≤ p.length) :
    ∃ e ∈ edgesOfWalk p, e ∈ G \ H :=
  h.walk.exists_edge_mem_diff_of_length_ge_two
    (fun hw => h' ⟨hw, h.ne_nil, h.head?_eq, h.getLast?_eq⟩) hlen

/-- For a nonempty `q`, the consecutive pairs of `p ++ q` are the pairs of `p` with the head of `q`
appended, followed by the pairs of `q`. The seam pair goes with the left half, which is why
that half has to borrow the head of `q` first; `q`'s nonemptiness is a hypothesis rather than a
default vertex, and Isabelle assumes it too. This is Isabelle's `edges_of_vwalk_append_2`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`edges_of_vwalk_append_2`)][abdulaziz2025graphtraversalafp]. -/
theorem edgesOfWalk_append_2 (hq : q ≠ []) :
    edgesOfWalk (p ++ q) = edgesOfWalk (p ++ [q.head hq]) ++ edgesOfWalk q := by
  have key : ∀ p : List V, ∀ q : List V, ∀ hq : q ≠ [],
      edgesOfWalk (p ++ q) = edgesOfWalk (p ++ [q.head hq]) ++ edgesOfWalk q := by
    intro p
    induction p using edgesOfWalk.induct with
    | case1 => intro q hq; simp
    | case2 a =>
        intro q hq
        obtain ⟨b, qs, rfl⟩ := List.exists_cons_of_ne_nil hq
        simp
    | case3 a b p ih =>
        intro q hq
        have := ih q hq
        change (a, b) :: edgesOfWalk ((b :: p) ++ q) = _
        rw [this]
        rfl
  exact key p q hq

/-- For a nonempty `p`, the consecutive pairs of `p ++ q` are the pairs of `p`, followed by the
pairs of the last vertex of `p` consed onto `q`. The left half keeps only its own pairs, so the
seam pair lands on the right. Isabelle also states an anonymous copy of this later in
`Vwalk.thy`, with `[last p] @ q` in place of `last p # q`; those are the same list, so there's
one theorem here. The two equations are worth having exactly, since a caller who needs the seam
pair itself has no use for an unspecified remainder. This is Isabelle's
`edges_of_vwalk_append_3`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`edges_of_vwalk_append_3`)][abdulaziz2025graphtraversalafp]. -/
theorem edgesOfWalk_append_3 (hp : p ≠ []) :
    edgesOfWalk (p ++ q) = edgesOfWalk p ++ edgesOfWalk (p.getLast hp :: q) := by
  have key : ∀ p : List V, ∀ q : List V, ∀ hp : p ≠ [],
      edgesOfWalk (p ++ q) = edgesOfWalk p ++ edgesOfWalk (p.getLast hp :: q) := by
    intro p
    induction p using edgesOfWalk.induct with
    | case1 => intro q hp; exact absurd rfl hp
    | case2 a => intro q hp; simp
    | case3 a b p ih =>
        intro q hp
        have hbp : b :: p ≠ [] := by simp
        have := ih q hbp
        have hlast : (a :: b :: p).getLast hp = (b :: p).getLast hbp := by
          rw [List.getLast_cons_cons]
        change (a, b) :: edgesOfWalk ((b :: p) ++ q) = _
        rw [this, hlast]
        rfl
  exact key p q hp

/-- The consecutive pairs of the left half of an append form a prefix of the whole list of pairs. -/
theorem edgesOfWalk_append_left :
    ∃ es, edgesOfWalk (p ++ q) = edgesOfWalk p ++ es := by
  have key : ∀ {p}, ∀ q : List V, ∃ es, edgesOfWalk (p ++ q) = edgesOfWalk p ++ es := by
    intro p
    induction p using edgesOfWalk.induct with
    | case1 => intro q; exact ⟨edgesOfWalk q, by simp⟩
    | case2 a => intro q; exact ⟨edgesOfWalk (a :: q), by simp⟩
    | case3 u v p ih =>
        intro q
        obtain ⟨es, hes⟩ := ih q
        refine ⟨es, ?_⟩
        simp only [List.cons_append, edgesOfWalk_cons_cons]
        exact congrArg (List.cons (u, v)) hes
  exact key q

/-- Isabelle's `edges_of_vwalk_append`: edges of the right half form a suffix
of the whole edge list.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`edges_of_vwalk_append`)][abdulaziz2025graphtraversalafp]. -/
theorem edgesOfWalk_append_right :
    ∃ es, edgesOfWalk (p ++ q) = es ++ edgesOfWalk q := by
  have key : ∀ {p}, ∀ q : List V, ∃ es, edgesOfWalk (p ++ q) = es ++ edgesOfWalk q := by
    intro p
    induction p using edgesOfWalk.induct with
    | case1 => intro q; exact ⟨[], by simp⟩
    | case2 a =>
        intro q
        cases q with
        | nil => exact ⟨[], rfl⟩
        | cons b qs => exact ⟨[(a, b)], by simp⟩
    | case3 u v p ih =>
        intro q
        obtain ⟨es, hes⟩ := ih q
        refine ⟨(u, v) :: es, ?_⟩
        simp only [List.cons_append, edgesOfWalk_cons_cons]
        exact congrArg (List.cons (u, v)) hes
  exact key q

/-- A nonempty prefix of a trail from `u` to `v` is a trail from `u` to the prefix's last vertex.
Distinctness survives because the prefix's pairs are a prefix of the whole list of pairs. This
is Isabelle's `vtrail_prefix_is_vtrail`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`vtrail_prefix_is_vtrail`)][abdulaziz2025graphtraversalafp]. -/
theorem VTrail.prefix (h : VTrail G u (p ++ q) v) (hp : p ≠ []) :
    VTrail G u p (p.getLast hp) := by
  obtain ⟨es, hes⟩ := edgesOfWalk_append_left (p := p) (q := q)
  refine ⟨h.1.prefix hp, ?_⟩
  have hnd := h.2
  rw [hes, List.nodup_append] at hnd
  exact hnd.1

/-- A nonempty suffix of a trail from `u` to `v` is a trail from the suffix's head to `v`. This is
Isabelle's `vtrail_suffix_is_vtrail`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`vtrail_suffix_is_vtrail`)][abdulaziz2025graphtraversalafp]. -/
theorem VTrail.suffix (h : VTrail G u (p ++ q) v) (hq : q ≠ []) :
    VTrail G (q.head hq) q v := by
  obtain ⟨es, hes⟩ := edgesOfWalk_append_right (p := p) (q := q)
  refine ⟨h.1.suffix hq, ?_⟩
  have hnd := h.2
  rw [hes, List.nodup_append] at hnd
  exact hnd.2.1

/-- A trail split at a displayed vertex gives two trails that share it.
Isabelle states the prefix and suffix lemmas separately and stops there; this
is the pair of them in the shape `VWalkBet.split` has, and it's assembled
here because the two halves need different groupings of the same append.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`vtrail_prefix_is_vtrail` and `vtrail_suffix_is_vtrail`)][abdulaziz2025graphtraversalafp]; the
pair is assembled here. -/
theorem VTrail.split (h : VTrail G u (xs ++ x :: ys) v) :
    VTrail G u (xs ++ [x]) x ∧ VTrail G x (x :: ys) v := by
  constructor
  · have h' : VTrail G u ((xs ++ [x]) ++ ys) v := by
      simpa [List.append_assoc] using h
    have := h'.prefix (by simp : xs ++ [x] ≠ [])
    simpa using this
  · have := h.suffix (by simp : x :: ys ≠ [])
    simpa using this

/-- A nonempty prefix of a closed trail at `v` is a trail from `v` to the prefix's last vertex. The
half isn't closed and needn't have an edge, since a one-vertex prefix is perfectly possible, so
it comes back as a plain trail with one endpoint still pinned to `v`. -/
theorem ClosedVTrail.prefix (h : ClosedVTrail G (p ++ q) v) (hp : p ≠ []) :
    VTrail G v p (p.getLast hp) :=
  h.vtrail.prefix hp

/-- A nonempty suffix of a closed trail at `v` is a trail from the suffix's head to `v`, with the
same caveat as the prefix form: it isn't closed, and it may be a singleton. -/
theorem ClosedVTrail.suffix (h : ClosedVTrail G (p ++ q) v) (hq : q ≠ []) :
    VTrail G (q.head hq) q v :=
  h.vtrail.suffix hq

/-- A closed trail split at a displayed vertex: a trail out to that vertex
and a trail back from it. -/
theorem ClosedVTrail.split (h : ClosedVTrail G (xs ++ x :: ys) v) :
    VTrail G v (xs ++ [x]) x ∧ VTrail G x (x :: ys) v :=
  h.vtrail.split

/-- The lists of bounded length whose entries all lie in a finite set form a finite set. Mathlib
has this for a finite type; the graph arguments need it for a finite set of vertices inside a
type that may be infinite, and inducting on the bound is shorter than moving to the subtype and
back. -/
theorem finite_lists_length_le {s : Set V} (hs : s.Finite) (n : ℕ) :
    {p : List V | (∀ z ∈ p, z ∈ s) ∧ p.length ≤ n}.Finite := by
  induction n with
  | zero =>
      refine Set.Finite.subset (Set.finite_singleton []) ?_
      intro p hp
      cases p with
      | nil => rfl
      | cons a p => simp at hp
  | succ n ih =>
      refine Set.Finite.subset (((hs.biUnion fun a _ =>
        ih.image (fun p => a :: p))).insert []) ?_
      intro p hp
      cases p with
      | nil => exact Or.inl rfl
      | cons a p =>
          right
          exact Set.mem_biUnion (hp.1 a (by simp))
            ⟨p, ⟨fun z hz => hp.1 z (List.mem_cons_of_mem _ hz), by
              have := hp.2
              simp only [List.length_cons] at this
              omega⟩, rfl⟩

/-- Isabelle's `distinct_vwalk_bets_finite`: a finite graph has finitely many
distinct walks between given endpoints, since each is a list of vertices no
longer than the vertex count.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`distinct_vwalk_bets_finite`)][abdulaziz2025graphtraversalafp]. -/
theorem finite_distinct_vwalkBet (hfin : G.Finite) :
    {p | DistinctVWalkBet G u p v}.Finite :=
  (finite_lists_length_le (finite_dVs_of_finite hfin) (dVs G).ncard).subset
    (fun _ hp => ⟨hp.1.subset_dVs, hp.length_le_ncard_vertices_of_finite hfin⟩)

/-- A finite graph has finitely many distinct walks with their endpoints, the endpoints allowed to
vary as well. This is Isabelle's `distinct_vwalk_bet_triples_finite`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`distinct_vwalk_bet_triples_finite`)][abdulaziz2025graphtraversalafp]. -/
theorem finite_distinct_vwalkBet_triples (hfin : G.Finite) :
    {t : List V × V × V | DistinctVWalkBet G t.2.1 t.1 t.2.2}.Finite := by
  refine Set.Finite.subset
    (((finite_lists_length_le (finite_dVs_of_finite hfin) (dVs G).ncard).prod
      ((finite_dVs_of_finite hfin).prod (finite_dVs_of_finite hfin)))) ?_
  rintro ⟨p, a, b⟩ hp
  exact ⟨⟨hp.1.subset_dVs, hp.length_le_ncard_vertices_of_finite hfin⟩,
    hp.1.endpoints_mem_dVs⟩


end Walk

section MoreLists

/-! ## List decompositions from `More_Lists.thy`

Only `list_2_preds` and `list_inter_mem_iff` earn their keep.  The first is
the awkward-looking lemma that lets a search argument find the last vertex of
a walk with one property and no later vertex with either of two; Isabelle
proves it through a long auxiliary induction, but choosing last occurrences
twice is shorter and says why it's true. -/

/-- A list with an element satisfying `P` splits at the last such element.
Isabelle draws this from its library as `split_list_last_prop`.

Source: Isabelle/HOL's library lemma `split_list_last_prop`, which Abdulaziz's `list_2_preds` in
theory `More_Lists` uses. -/
theorem split_list_last_prop {α : Type*} {P : α → Prop} {xs : List α}
    (h : ∃ x ∈ xs, P x) :
    ∃ xs₁ x xs₂, xs = xs₁ ++ x :: xs₂ ∧ P x ∧ ∀ y ∈ xs₂, ¬ P y := by
  induction xs with
  | nil => obtain ⟨x, hx, -⟩ := h; simp at hx
  | cons a xs ih =>
      by_cases hxs : ∃ x ∈ xs, P x
      · obtain ⟨xs₁, x, xs₂, rfl, hx, hxs₂⟩ := ih hxs
        exact ⟨a :: xs₁, x, xs₂, by simp, hx, hxs₂⟩
      · obtain ⟨x, hx, hP⟩ := h
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨[], x, xs, by simp, hP,
            fun y hy hPy => hxs ⟨y, hy, hPy⟩⟩
        · exact absurd ⟨x, hx, hP⟩ hxs

/-- Suppose some element of `xs` satisfies `P₁`, and every `P₁` element has a `P₂` element at or
after it. Then `xs` splits at a `P₂` element with neither kind after it: split at the last
`P₁`, which guarantees a `P₂` from there on, and then split the remainder at its last `P₂`.
This is Isabelle's `list_2_preds`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `More_Lists`,
`list_2_preds`)][abdulaziz2025graphtraversalafp]. -/
theorem list_2_preds {α : Type*} {P₁ P₂ : α → Prop} {xs : List α} {x₀ : α}
    (hx : x₀ ∈ xs) (hP₁ : P₁ x₀)
    (h : ∀ xs₁ x xs₂, xs = xs₁ ++ x :: xs₂ → P₁ x →
      ∃ ys₁ y ys₂, x :: xs₂ = ys₁ ++ y :: ys₂ ∧ P₂ y) :
    ∃ xs₁ x xs₂, xs = xs₁ ++ x :: xs₂ ∧ P₂ x ∧
      ∀ y ∈ xs₂, ¬ P₁ y ∧ ¬ P₂ y := by
  obtain ⟨as, a, bs, hxs, ha, hbs⟩ := split_list_last_prop ⟨x₀, hx, hP₁⟩
  obtain ⟨cs, c, ds, hcs, hc⟩ := h as a bs hxs ha
  have hP₂ : ∃ y ∈ a :: bs, P₂ y := ⟨c, by rw [hcs]; simp, hc⟩
  obtain ⟨cs, c, ds, hcs, hc, hds⟩ := split_list_last_prop hP₂
  have hdsbs : ∀ y ∈ ds, y ∈ bs := by
    cases cs with
    | nil =>
        simp only [List.nil_append, List.cons.injEq] at hcs
        rw [← hcs.2]
        exact fun _ hy => hy
    | cons d cs =>
        have : bs = cs ++ c :: ds := by
          have hcs' := hcs
          simp only [List.cons_append, List.cons.injEq] at hcs'
          exact hcs'.2
        intro y hy
        rw [this]
        simp [hy]
  exact ⟨as ++ cs, c, ds, by rw [hxs, hcs, List.append_assoc], hc,
    fun y hy => ⟨hbs y (hdsbs y hy), hds y hy⟩⟩

/-- The set of entries of a list meets `s` exactly when the list splits around an element of `s`.
This is Isabelle's `list_inter_mem_iff`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `More_Lists`,
`list_inter_mem_iff`)][abdulaziz2025graphtraversalafp]. -/
theorem list_inter_mem_iff {α : Type*} {xs : List α} {s : Set α} :
    {x | x ∈ xs} ∩ s ≠ ∅ ↔ ∃ xs₁ x xs₂, xs = xs₁ ++ x :: xs₂ ∧ x ∈ s := by
  constructor
  · intro h
    obtain ⟨x, hx, hxs⟩ := Set.nonempty_iff_ne_empty.mpr h
    obtain ⟨xs₁, xs₂, hdecomp⟩ := List.append_of_mem hx
    exact ⟨xs₁, x, xs₂, hdecomp, hxs⟩
  · rintro ⟨xs₁, x, xs₂, rfl, hx⟩
    exact Set.nonempty_iff_ne_empty.mp ⟨x, by simp, hx⟩

end MoreLists

section AbstractDataType

/-! ## The adjacency-map graph ADT

`Pair_Graph_Specs.thy` builds a graph out of a map ADT whose values are set
ADT neighbourhoods, then proves abstraction lemmas so that later arguments
never mention the map again.  `Basic` has the structures; this section is those
lemmas.  Nothing here assumes `Set2` operations or decidable equality on
vertices: neighbourhoods carry choice only, and `Basic` states the map
specification pointwise rather than with `Function.update`.  A single pair of
lemmas about neighbourhoods after an update then carries both edge
operations, where Isabelle leans on its automation to unfold the map
specification each time. -/

namespace SetChooseData

variable {α S : Type*} {D : SetChooseData α S} {s : S}

/-- The chosen element of a well-formed representation other than `empty` really is in the
represented set. Both hypotheses are needed: `choose` speaks about the membership test, and the
invariant is what turns that test into `tSet`. This is Isabelle's `choose'`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Pair_Graph_Specs`,
`choose'`)][abdulaziz2025graphtraversalafp]. -/
theorem choose' (hne : s ≠ D.empty) (hi : D.invar s) : D.sel s ∈ D.tSet s :=
  (D.set_isin hi).mp (D.choose hne)

/-- The chosen element of a well-formed representation other than `empty` lies in any set that
contains the represented set. This is Isabelle's `choose''`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Pair_Graph_Specs`,
`choose''`)][abdulaziz2025graphtraversalafp]. -/
theorem choose'' (hi : D.invar s) (hne : s ≠ D.empty) {t : Set α}
    (hsub : D.tSet s ⊆ t) : D.sel s ∈ t :=
  hsub (D.choose' hne hi)

/-- A well-formed representation that isn't the empty one represents a nonempty set. This is the
useful half of Isabelle's `emptyD`; choice is what rules out a second representation of the
empty set.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Pair_Graph_Specs`,
`emptyD`)][abdulaziz2025graphtraversalafp]. -/
theorem emptyD (hne : s ≠ D.empty) (hi : D.invar s) : D.tSet s ≠ ∅ :=
  Set.nonempty_iff_ne_empty.mp ⟨D.sel s, D.choose' hne hi⟩

/-- The empty representation stands for the empty set. -/
theorem tSet_eq_empty_of_eq_empty (h : s = D.empty) : D.tSet s = ∅ := by
  rw [h, D.set_empty]

/-- For a well-formed representation, being the empty representation and
representing the empty set are the same thing.  Isabelle spreads this across
the four clauses of `emptyD`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Pair_Graph_Specs`,
`emptyD`)][abdulaziz2025graphtraversalafp]. -/
theorem eq_empty_iff_tSet_eq_empty (hi : D.invar s) :
    s = D.empty ↔ D.tSet s = ∅ := by
  constructor
  · exact D.tSet_eq_empty_of_eq_empty
  · intro h
    by_contra hne
    exact D.emptyD hne hi h

end SetChooseData

namespace PairGraphData

variable {V AdjMap VSet : Type*} (P : PairGraphData V AdjMap VSet)
variable {G : AdjMap} {u v w x y : V} {s : VSet}

/-- A well-formed adjacency map satisfies the map invariant. -/
theorem graphInv_adjmap_invar (h : P.graphInv G) : P.adjmap.invar G := h.1

/-- Every stored neighbourhood of a well-formed graph is well formed. -/
theorem graphInv_vset_invar (h : P.graphInv G)
    (hlook : P.adjmap.lookup G v = some s) : P.vset.invar s :=
  h.2 v s hlook

/-- A vertex the map doesn't store has the empty represented set as its neighbourhood. -/
theorem neighb_of_lookup_none (hlook : P.adjmap.lookup G v = none) :
    P.neighb G v = P.vset.empty := by
  unfold neighb
  rw [hlook]
  rfl

/-- A stored neighbourhood is the neighbourhood, with no default involved. -/
theorem neighb_of_lookup_some (hlook : P.adjmap.lookup G v = some s) :
    P.neighb G v = s := by
  unfold neighb
  rw [hlook]
  rfl

/-- In a well-formed adjacency map, the neighbourhood function is well formed at every vertex,
including vertices the map doesn't store, because it returns the empty set there. This is
Isabelle's `neighbourhood_invars'`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Pair_Graph_Specs`,
`neighbourhood_invars'`)][abdulaziz2025graphtraversalafp]. -/
theorem neighb_invar (h : P.graphInv G) : P.vset.invar (P.neighb G v) := by
  cases hlook : P.adjmap.lookup G v with
  | none =>
      rw [P.neighb_of_lookup_none hlook]
      exact P.vset.invar_empty
  | some s =>
      rw [P.neighb_of_lookup_some hlook]
      exact h.2 v s hlook

/-- The edges read straight off an adjacency map: `(u, v)` qualifies when the map stores a
neighbourhood at `u` and the represented membership test accepts `v` in it, and a missing key
qualifies nothing. Isabelle's `set_of_map` in `Pair_Graph_Specs.thy` is never mentioned again
there, so the source has no lemma about it; `setOfMap_eq_digraphAbs` below is the relation the
definition was presumably there to have. One difference has to be flagged rather than smoothed
over: the Isabelle term pattern-matches on the lookup with no `None` branch at all, and HOL
fills a missing pattern with an unspecified value, so membership at an unstored key isn't
`False` there and the equality below isn't provable of the term as written. The explicit `none
=> False` branch here is the intended reading.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Pair_Graph_Specs`,
`set_of_map`)][abdulaziz2025graphtraversalafp]. -/
def setOfMap (m : AdjMap) : DGraph V :=
  {e | match P.adjmap.lookup m e.1 with
       | some vs => P.vset.isin vs e.2 = true
       | none => False}

/-- Membership in `setOfMap` needs a stored neighbourhood, and then the
represented membership test on it. -/
theorem mem_setOfMap_iff :
    (u, v) ∈ P.setOfMap G ↔
      ∃ s, P.adjmap.lookup G u = some s ∧ P.vset.isin s v = true := by
  unfold setOfMap
  cases h : P.adjmap.lookup G u with
  | none => simp [h]
  | some s => simp [h]

/-- Reading the edges off the map and abstracting through `neighb` give the
same graph, with no invariant assumed.  That last part is worth noticing.  At
a missing key `neighb` returns the empty represented set, whose invariant
holds outright, so the set specification already rules out members there;
at a stored key both definitions run the raw membership test on the same
set, however ill formed it may be.  `graphInv` is only needed once `tSet`
enters the statement, as it does in `are_connected_abs`. -/
theorem setOfMap_eq_digraphAbs : P.setOfMap G = P.digraphAbs G := by
  ext ⟨a, b⟩
  rw [P.mem_setOfMap_iff]
  cases h : P.adjmap.lookup G a with
  | none =>
      simp only [reduceCtorEq, false_and, exists_false, false_iff]
      change ¬ P.vset.isin (P.neighb G a) b = true
      rw [P.neighb_of_lookup_none h]
      intro hb
      have := (P.vset.set_isin P.vset.invar_empty).mp hb
      rw [P.vset.set_empty] at this
      exact this
  | some s =>
      simp only [Option.some.injEq, exists_eq_left']
      change P.vset.isin s b = true ↔ P.vset.isin (P.neighb G a) b = true
      rw [P.neighb_of_lookup_some h]

/-- The empty adjacency map is well formed, vacuously on the neighbourhood side. -/
theorem graphInv_empty : P.graphInv P.adjmap.empty := by
  refine ⟨P.adjmap.invar_empty, ?_⟩
  intro v s hlook
  rw [P.adjmap.lookup_empty] at hlook
  contradiction

/-- Every neighbourhood of the empty adjacency map is the empty represented set. -/
theorem neighb_empty : P.neighb P.adjmap.empty v = P.vset.empty :=
  P.neighb_of_lookup_none (P.adjmap.lookup_empty v)

/-- The empty adjacency map stores finitely many neighbourhoods, namely none. -/
theorem finiteGraph_empty : P.finiteGraph P.adjmap.empty := by
  have : {v | P.adjmap.lookup P.adjmap.empty v ≠ none} = ∅ := by
    ext v
    simp [P.adjmap.lookup_empty]
  rw [finiteGraph, this]
  exact Set.finite_empty

/-! The next four lemmas are the whole interface between the map specification
and edge operations.  The first two are just the two halves of the
pointwise `lookup_update`; everything after them talks about
neighbourhoods. -/

/-- Updating a well-formed map at `u` stores the new neighbourhood at `u`. -/
theorem lookup_update_self (h : P.adjmap.invar G) :
    P.adjmap.lookup (P.adjmap.update u s G) u = some s :=
  (P.adjmap.lookup_update (k := u) (v := s) h).1

/-- Updating a well-formed map at `u` leaves lookup at any `x ≠ u` unchanged. -/
theorem lookup_update_of_ne (h : P.adjmap.invar G) (hne : x ≠ u) :
    P.adjmap.lookup (P.adjmap.update u s G) x = P.adjmap.lookup G x :=
  (P.adjmap.lookup_update (k := u) (v := s) h).2 hne

/-- After an update at `u` in a well-formed map, the neighbourhood of `u` is the set that was
stored. -/
theorem neighb_update_self (h : P.adjmap.invar G) :
    P.neighb (P.adjmap.update u s G) u = s :=
  P.neighb_of_lookup_some (P.lookup_update_self h)

/-- An update at `u` in a well-formed map leaves the neighbourhood of any `x ≠ u` unchanged,
missing keys included. -/
theorem neighb_update_of_ne (h : P.adjmap.invar G) (hne : x ≠ u) :
    P.neighb (P.adjmap.update u s G) x = P.neighb G x := by
  unfold neighb
  rw [P.lookup_update_of_ne h hne]

/-- Updating one neighbourhood of a well-formed map to a well-formed set keeps the map well formed.
Adding an edge is this update, and so is deleting one whose source is stored. -/
theorem graphInv_update (h : P.graphInv G) (hs : P.vset.invar s) :
    P.graphInv (P.adjmap.update u s G) := by
  refine ⟨P.adjmap.invar_update h.1, ?_⟩
  intro z t hz
  by_cases hzu : z = u
  · subst hzu
    rw [P.lookup_update_self h.1] at hz
    injection hz with hz
    rwa [← hz]
  · rw [P.lookup_update_of_ne h.1 hzu] at hz
    exact h.2 z t hz

/-- Under the graph invariant, `v` lies in the abstraction of the represented neighbourhood of `u`
exactly when `(u, v)` is an edge of the abstract graph. `Basic` defines `digraphAbs` through
the represented membership test, as Isabelle does, so this lemma is where the graph invariant
gets spent to trade that test for `tSet`. This is Isabelle's `are_connected_abs`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Pair_Graph_Specs`,
`are_connected_abs`)][abdulaziz2025graphtraversalafp]. -/
theorem are_connected_abs (h : P.graphInv G) :
    v ∈ P.vset.tSet (P.neighb G u) ↔ (u, v) ∈ P.digraphAbs G :=
  (P.vset.set_isin (P.neighb_invar h)).symm

/-- A member of a represented neighbourhood of a well-formed map is a neighbour in the abstract
graph.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Pair_Graph_Specs`,
`are_connected_absD`)][abdulaziz2025graphtraversalafp]. -/
theorem are_connected_absD (h : P.graphInv G)
    (hv : v ∈ P.vset.tSet (P.neighb G u)) : (u, v) ∈ P.digraphAbs G :=
  (P.are_connected_abs h).mp hv

/-- A neighbour in the abstract graph of a well-formed map lies in the abstraction of the
represented neighbourhood.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Pair_Graph_Specs`,
`are_connected_absI`)][abdulaziz2025graphtraversalafp]. -/
theorem are_connected_absI (h : P.graphInv G) (he : (u, v) ∈ P.digraphAbs G) :
    v ∈ P.vset.tSet (P.neighb G u) :=
  (P.are_connected_abs h).mpr he

/-- Under the graph invariant, the represented neighbourhood of `u` abstracts to the neighbourhood
of `u` in the abstract graph. This is Isabelle's `neighbourhood_abs`, and it's the statement
that lets later arguments stop mentioning the map.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Pair_Graph_Specs`,
`neighbourhood_abs`)][abdulaziz2025graphtraversalafp]. -/
theorem neighbourhood_abs (h : P.graphInv G) :
    P.vset.tSet (P.neighb G u) = neighbourhood (P.digraphAbs G) u :=
  Set.ext fun _ => P.are_connected_abs h

/-- In a well-formed adjacency map, a vertex whose represented neighbourhood abstracts to a
nonempty set is a vertex of the abstract graph. This is Isabelle's `neighbourhood_absD`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Pair_Graph_Specs`,
`neighbourhood_absD`)][abdulaziz2025graphtraversalafp]. -/
theorem neighbourhood_absD (h : P.graphInv G)
    (hne : P.vset.tSet (P.neighb G u) ≠ ∅) : u ∈ dVs (P.digraphAbs G) := by
  obtain ⟨v, hv⟩ := Set.nonempty_iff_ne_empty.mpr hne
  exact mem_dVs_of_edge_left (P.are_connected_absD h hv)

/-- Choosing from a neighbourhood that isn't the empty representation, in a well-formed map,
chooses an actual neighbour: `(u, P.vset.sel (P.neighb G u))` is an abstract edge. Depth-first
search picks its next vertex exactly this way, and the specification doesn't say which
neighbour it gets. -/
theorem sel_neighb_mem_digraphAbs (h : P.graphInv G)
    (hne : P.neighb G u ≠ P.vset.empty) :
    (u, P.vset.sel (P.neighb G u)) ∈ P.digraphAbs G :=
  P.are_connected_absD h (P.vset.choose' hne (P.neighb_invar h))

/-- The empty adjacency map represents the empty graph, which has no vertices either. -/
theorem digraphAbs_empty : P.digraphAbs P.adjmap.empty = ∅ := by
  ext ⟨a, b⟩
  simp only [Set.mem_empty_iff_false, iff_false]
  intro h
  have hb := P.are_connected_absI P.graphInv_empty h
  rw [P.neighb_empty, P.vset.set_empty] at hb
  exact hb

/-- In a well-formed adjacency map, a vertex with an abstract edge leaving it is stored in the map.
The neighbourhood function hides missing keys behind the empty set, so this needs a small
argument rather than a definition chase. -/
theorem lookup_ne_none_of_mem_digraphAbs (h : P.graphInv G)
    (he : (u, v) ∈ P.digraphAbs G) : P.adjmap.lookup G u ≠ none := by
  intro hnone
  have hv := P.are_connected_absI h he
  rw [P.neighb_of_lookup_none hnone, P.vset.set_empty] at hv
  exact hv

/-- A well-formed adjacency map that stores finitely many neighbourhoods, over a vertex-set type
whose values all abstract to finite sets, represents a graph with finitely many edges. All
three hypotheses are needed, and the vertex type itself may still be infinite. This is
Isabelle's `finite_graph`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Pair_Graph_Specs`,
lemma `finite_graph`)][abdulaziz2025graphtraversalafp]. -/
theorem digraphAbs_finite (h : P.graphInv G) (hfin : P.finiteGraph G)
    (hvs : P.finiteVSets) : (P.digraphAbs G).Finite := by
  have hfin' : {v | P.adjmap.lookup G v ≠ none}.Finite := hfin
  refine Set.Finite.subset
    (hfin'.biUnion fun a _ => (Set.finite_singleton a).prod (hvs (P.neighb G a))) ?_
  rintro ⟨a, b⟩ hab
  exact Set.mem_biUnion (P.lookup_ne_none_of_mem_digraphAbs h hab)
    ⟨rfl, P.are_connected_absI h hab⟩

/-- The same three hypotheses give finitely many vertices in the abstract graph, which is the form
termination arguments consume. This is Isabelle's `finite_vertices`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Pair_Graph_Specs`,
`finite_vertices`)][abdulaziz2025graphtraversalafp]. -/
theorem finite_vertices (h : P.graphInv G) (hfin : P.finiteGraph G)
    (hvs : P.finiteVSets) : (dVs (P.digraphAbs G)).Finite :=
  finite_dVs_of_finite (P.digraphAbs_finite h hfin hvs)

/-- Adding an edge is one map update, whether or not the source was stored:
the neighbourhood function already supplies the empty set in the second case.
Isabelle's `add_edge` cases on the lookup and its automation redoes this
observation in each lemma.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Pair_Graph_Specs`,
`add_edge`)][abdulaziz2025graphtraversalafp]; the one-update equation is observed here. -/
theorem addEdge_eq_update :
    P.addEdge G u v = P.adjmap.update u (P.vset.insert v (P.neighb G u)) G := by
  unfold addEdge neighb
  cases P.adjmap.lookup G u <;> rfl

/-- Deleting an edge whose source isn't stored leaves the map unchanged. -/
theorem deleteEdge_of_lookup_none (hlook : P.adjmap.lookup G u = none) :
    P.deleteEdge G u v = G := by
  unfold deleteEdge
  rw [hlook]

/-- Deleting an edge whose source is stored is one map update, at the neighbourhood with the target
deleted. -/
theorem deleteEdge_of_lookup_some (hlook : P.adjmap.lookup G u = some s) :
    P.deleteEdge G u v = P.adjmap.update u (P.vset.delete v s) G := by
  unfold deleteEdge
  rw [hlook]

/-- Adding an edge to a well-formed adjacency map keeps it well formed, whether or not the source
was stored and whether or not the edge was already present. This is Isabelle's
`adjmap_inv_insert`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Pair_Graph_Specs`,
`adjmap_inv_insert`)][abdulaziz2025graphtraversalafp]. -/
theorem graphInv_addEdge (h : P.graphInv G) : P.graphInv (P.addEdge G u v) := by
  rw [P.addEdge_eq_update]
  exact P.graphInv_update h (P.vset.invar_insert (P.neighb_invar h))

/-- Deleting an edge from a well-formed adjacency map keeps it well formed, including when the
source isn't stored at all. This is Isabelle's `adjmap_inv_delete`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Pair_Graph_Specs`,
`adjmap_inv_delete`)][abdulaziz2025graphtraversalafp]. -/
theorem graphInv_deleteEdge (h : P.graphInv G) : P.graphInv (P.deleteEdge G u v) := by
  cases hlook : P.adjmap.lookup G u with
  | none =>
      rw [P.deleteEdge_of_lookup_none hlook]
      exact h
  | some s =>
      rw [P.deleteEdge_of_lookup_some hlook]
      exact P.graphInv_update h (P.vset.invar_delete (h.2 u s hlook))

/-- Adding an edge to a well-formed representation inserts exactly that edge into the abstract
graph, with no side condition about the source being stored or the edge being new. This is
Isabelle's `digraph_abs_insert`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Pair_Graph_Specs`,
`digraph_abs_insert`)][abdulaziz2025graphtraversalafp]. -/
theorem digraph_abs_insert (h : P.graphInv G) :
    P.digraphAbs (P.addEdge G u v) = insert (u, v) (P.digraphAbs G) := by
  ext ⟨a, b⟩
  simp only [Set.mem_insert_iff]
  rw [← P.are_connected_abs (P.graphInv_addEdge h), ← P.are_connected_abs h,
    P.addEdge_eq_update]
  by_cases ha : a = u
  · subst ha
    rw [P.neighb_update_self h.1, P.vset.set_insert (P.neighb_invar h)]
    simp [eq_comm]
  · rw [P.neighb_update_of_ne h.1 ha]
    simp [ha]

/-- Deleting an edge from a well-formed representation removes exactly that edge from the abstract
graph. When the source isn't stored there's nothing to delete, and the abstract graph already
lacks the edge, so the equation holds without a side condition. This is Isabelle's
`digraph_abs_delete`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Pair_Graph_Specs`,
`digraph_abs_delete`)][abdulaziz2025graphtraversalafp]. -/
theorem digraph_abs_delete (h : P.graphInv G) :
    P.digraphAbs (P.deleteEdge G u v) = P.digraphAbs G \ {(u, v)} := by
  cases hlook : P.adjmap.lookup G u with
  | none =>
      rw [P.deleteEdge_of_lookup_none hlook]
      have hnot : (u, v) ∉ P.digraphAbs G := by
        intro he
        exact P.lookup_ne_none_of_mem_digraphAbs h he hlook
      exact (Set.sdiff_singleton_eq_self hnot).symm
  | some s =>
      ext ⟨a, b⟩
      simp only [Set.mem_sdiff, Set.mem_singleton_iff]
      rw [← P.are_connected_abs (P.graphInv_deleteEdge h), ← P.are_connected_abs h,
        P.deleteEdge_of_lookup_some hlook]
      by_cases ha : a = u
      · subst ha
        rw [P.neighb_update_self h.1, P.neighb_of_lookup_some hlook,
          P.vset.set_delete (h.2 a s hlook)]
        simp
      · rw [P.neighb_update_of_ne h.1 ha]
        simp [ha]

/-- Adding an edge to a well-formed map that stores finitely many neighbourhoods keeps the stored
keys finite, since it stores at most one new key. -/
theorem finiteGraph_addEdge (h : P.graphInv G) (hfin : P.finiteGraph G) :
    P.finiteGraph (P.addEdge G u v) := by
  have hfin' : {z | P.adjmap.lookup G z ≠ none}.Finite := hfin
  refine Set.Finite.subset (hfin'.insert u) ?_
  intro z hz
  by_cases hzu : z = u
  · subst hzu
    exact Or.inl rfl
  · right
    have hz' : P.adjmap.lookup (P.addEdge G u v) z ≠ none := hz
    rwa [P.addEdge_eq_update, P.lookup_update_of_ne h.1 hzu] at hz'

/-- Deleting an edge keeps the stored keys finite, since it stores no new key at all. -/
theorem finiteGraph_deleteEdge (h : P.graphInv G) (hfin : P.finiteGraph G) :
    P.finiteGraph (P.deleteEdge G u v) := by
  have hfin' : {z | P.adjmap.lookup G z ≠ none}.Finite := hfin
  refine Set.Finite.subset hfin' ?_
  intro z hz
  have hz' : P.adjmap.lookup (P.deleteEdge G u v) z ≠ none := hz
  cases hlook : P.adjmap.lookup G u with
  | none =>
      rwa [P.deleteEdge_of_lookup_none hlook] at hz'
  | some s =>
      by_cases hzu : z = u
      · subst hzu
        change P.adjmap.lookup G z ≠ none
        rw [hlook]
        simp
      · rwa [P.deleteEdge_of_lookup_some hlook, P.lookup_update_of_ne h.1 hzu] at hz'

end PairGraphData

end AbstractDataType


section ConcreteInstance

/-! ## A concrete adjacency map

The source entry doesn't instantiate its specifications. This section doesn't close that
executability gap; it shows inhabitation, so the interfaces aren't vacuous and the
abstraction theorems apply to a real value. Vertex sets are `Finset`s and the adjacency
map is a function to `Option (Finset V)`, so every specification field is a short
calculation, and both representation invariants are `True` because neither type can hold
a malformed value.

The caveats belong in the open, and there are several. The packaged graph is
noncomputable, because choosing an element of a `Finset` uses classical choice: a
`Finset` doesn't remember an order to choose by. It asks for `DecidableEq V` and
`Inhabited V`, which the abstract graph interface doesn't. A `Finset` isn't a balanced
tree and a function isn't an efficient map, so nothing here is evidence about running
time; and finiteness of the stored keys stays a propositional hypothesis about the
function, not data a program could enumerate. Executable implementations discharge the
same specification fields with an ordered or hashed vertex type, and they live in their
own modules. -/

/-- An element of a nonempty `Finset`, chosen classically, and the default vertex otherwise. The
`Inhabited` hypothesis is what Isabelle gets silently from every type being inhabited, because
`SetChooseData.sel` is total. No order on `V` is involved, so nothing says which element comes
back. -/
noncomputable def finsetSel {V : Type*} [Inhabited V] (s : Finset V) : V :=
  if h : s.Nonempty then Classical.choose h else default

/-- The chosen element of a nonempty `Finset` belongs to that `Finset`. -/
theorem finsetSel_mem {V : Type*} [Inhabited V] {s : Finset V} (h : s ≠ ∅) :
    finsetSel s ∈ s := by
  have hne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr h
  simp only [finsetSel, hne, dite_true]
  exact Classical.choose_spec hne

/-- `Finset`s satisfy the basic set specification, with `erase` for delete, the coercion to `Set`
as the abstraction and `True` as the invariant. This is the shared base for the concrete
instance: the graph adds choice to it below, and a search that needs the binary set operations
adds a `Set2Ops` to this same value. -/
def finsetSetData (V : Type*) [DecidableEq V] : SetData V (Finset V) where
  empty := ∅
  insert x s := insert x s
  delete x s := s.erase x
  isin s x := decide (x ∈ s)
  tSet s := s
  invar _ := True
  set_empty := by simp
  set_isin := by intro s x _; simp
  set_insert := by intro s x _; rw [Finset.coe_insert, Set.insert_eq]
  set_delete := by intro s x _; simp
  invar_empty := trivial
  invar_insert := fun _ => trivial
  invar_delete := fun _ => trivial

/-- `Finset`s with choice, for the graph interface. Only `sel` is new here, and it's the
noncomputable part; the binary set operations aren't part of this value, just as they aren't
part of `SetChooseData`. -/
noncomputable def finsetSetChooseData (V : Type*) [DecidableEq V] [Inhabited V] :
    SetChooseData V (Finset V) where
  toSetData := finsetSetData V
  sel := finsetSel
  choose := by
    intro s hs
    simp [finsetSetData, finsetSel_mem hs]

/-- Functions to `Option` satisfy the map specification, with `True` as the invariant. This
implementation does use `Function.update`, and therefore `DecidableEq K`; that's a choice of
the concrete map, not an assumption of `MapData`, whose pointwise fields are exactly the two
facts a function update satisfies. In a tree implementation the same two fields are where the
real work would sit. -/
def functionMapData (K α : Type*) [DecidableEq K] :
    MapData K α (K → Option α) where
  empty := fun _ => none
  update k v m := Function.update m k (some v)
  delete k m := Function.update m k none
  lookup m k := m k
  invar _ := True
  lookup_empty _ := rfl
  lookup_update := by
    intro m k v _
    exact ⟨Function.update_self k (some v) m,
      fun hne => Function.update_of_ne hne (some v) m⟩
  lookup_delete := by
    intro m k _
    exact ⟨Function.update_self k none m,
      fun hne => Function.update_of_ne hne none m⟩
  invar_empty := trivial
  invar_update := fun _ => trivial
  invar_delete := fun _ => trivial

/-- The concrete adjacency map: a function from vertices to optional finite neighbourhoods,
packaged with the `Finset` vertex sets. The value is noncomputable because choice on a `Finset`
is, and it needs `DecidableEq V` and `Inhabited V`. -/
noncomputable def finsetPairGraph (V : Type*) [DecidableEq V] [Inhabited V] :
    PairGraphData V (V → Option (Finset V)) (Finset V) where
  adjmap := functionMapData V (Finset V)
  vset := finsetSetChooseData V

variable {V : Type*} [DecidableEq V] [Inhabited V] {G : V → Option (Finset V)}
variable {u v : V}

/-- Every concrete graph is well formed, since neither component type has a
malformed inhabitant. -/
theorem finsetPairGraph_graphInv : (finsetPairGraph V).graphInv G :=
  ⟨trivial, fun _ _ _ => trivial⟩

/-- Concrete neighbourhoods are finite, which is half of what the termination
arguments assume.  The other half, finitely many stored keys, stays a real
hypothesis: a function can store a neighbourhood at every vertex. -/
theorem finsetPairGraph_finiteVSets : (finsetPairGraph V).finiteVSets :=
  fun s => s.finite_toSet

/-- The abstraction of a concrete neighbourhood is its coercion to a `Set`. -/
theorem finsetPairGraph_tSet (s : Finset V) :
    (finsetPairGraph V).vset.tSet s = s := rfl

/-- `(u, v)` is an edge of the graph a concrete adjacency function represents exactly when the
function stores a neighbourhood at `u` that contains `v`. -/
theorem finsetPairGraph_mem_digraphAbs :
    (u, v) ∈ (finsetPairGraph V).digraphAbs G ↔
      ∃ s, G u = some s ∧ v ∈ s := by
  rw [← (finsetPairGraph V).are_connected_abs finsetPairGraph_graphInv]
  cases h : G u with
  | none =>
      have : (finsetPairGraph V).neighb G u = ∅ :=
        (finsetPairGraph V).neighb_of_lookup_none h
      rw [this, finsetPairGraph_tSet]
      simp
  | some s =>
      have : (finsetPairGraph V).neighb G u = s :=
        (finsetPairGraph V).neighb_of_lookup_some h
      rw [this, finsetPairGraph_tSet]
      simp

/-- The edge-insertion equation for the concrete graph, with no invariant left to discharge: adding
`(u, v)` inserts exactly that edge into the abstract graph. -/
theorem finsetPairGraph_digraph_abs_insert :
    (finsetPairGraph V).digraphAbs ((finsetPairGraph V).addEdge G u v) =
      insert (u, v) ((finsetPairGraph V).digraphAbs G) :=
  (finsetPairGraph V).digraph_abs_insert finsetPairGraph_graphInv

/-- Finitely many stored neighbourhoods make the concrete abstract graph finite. That's the only
hypothesis left, since `Finset` neighbourhoods are finite and every concrete map is well
formed; a function can still store something at every vertex of an infinite type. -/
theorem finsetPairGraph_digraphAbs_finite (hfin : (finsetPairGraph V).finiteGraph G) :
    ((finsetPairGraph V).digraphAbs G).Finite :=
  (finsetPairGraph V).digraphAbs_finite finsetPairGraph_graphInv hfin
    finsetPairGraph_finiteVSets

end ConcreteInstance

end Cslib.Algorithms.Lean.RepresentedGraph
