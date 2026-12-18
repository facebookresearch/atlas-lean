/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.DirectedAdjacency
public import Mathlib.Combinatorics.Digraph.Orientation
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Directed adjacency graphs as Mathlib simple graphs

This module bridges directed adjacency graphs to Mathlib digraphs and simple graphs.

## Main results

- `toSimpleGraph` forgets direction, multiplicity and self-loops.
- For symmetric loopless graphs, simple-graph adjacency and reachability agree
  with the directed notions.
- On a finite vertex type, the adjacency entry count is the sum of adjacency-list
  lengths; when adjacency lists are duplicate-free, it is the number of ordered
  pairs `(s, t)` with an edge from `s` to `t` (self-loops included); and when the
  graph is also symmetric and loopless, it is twice the number of simple-graph
  edges.

## Cost model

`adjacencyEntryCount` counts adjacency-list entries with multiplicity; there is
no other cost.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean

universe u

namespace DirectedAdjacency

variable {V : Type u} {graph : DirectedAdjacency V} {source target : V}

/-- **Decidable edge relation.** For a directed adjacency graph on a type with
decidable equality, edge existence between two vertices is decidable. -/
instance instDecidableRelEdge [DecidableEq V] (graph : DirectedAdjacency V) :
    DecidableRel graph.Edge :=
  fun source target => inferInstanceAs (Decidable (target ∈ graph.adjacency source))

/-- **Simple graph of a directed adjacency graph.** The associated simple graph
forgets edge direction, multiplicity and self-loops. -/
def toSimpleGraph (graph : DirectedAdjacency V) : SimpleGraph V :=
  graph.toDigraph.toSimpleGraphInclusive

/-- **Adjacency in the associated simple graph.** Two vertices are adjacent when
they are distinct and an edge runs between them in either direction. -/
@[simp] theorem toSimpleGraph_adj :
    graph.toSimpleGraph.Adj source target ↔
      source ≠ target ∧ (graph.Edge source target ∨ graph.Edge target source) :=
  Iff.rfl

/-- **Decidable simple-graph adjacency.** For a vertex type with decidable
equality, adjacency in the associated simple graph is decidable. -/
instance instDecidableRelToSimpleGraphAdj [DecidableEq V] (graph : DirectedAdjacency V) :
    DecidableRel graph.toSimpleGraph.Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.fromRel graph.Edge).Adj)

/-- **Adjacency agrees with edges for symmetric loopless graphs.** For a
symmetric loopless directed adjacency graph, simple-graph adjacency is exactly
the directed edge relation. -/
theorem toSimpleGraph_adj_iff_edge (symm : Std.Symm graph.Edge)
    (loopless : Std.Irrefl graph.Edge) :
    graph.toSimpleGraph.Adj source target ↔ graph.Edge source target := by
  rw [toSimpleGraph_adj]
  constructor
  · rintro ⟨_, edge | edge⟩
    · exact edge
    · exact symm.symm _ _ edge
  · intro edge
    refine ⟨?_, Or.inl edge⟩
    intro h
    subst h
    exact loopless.irrefl _ edge

/-- **Graphs with the same adjacency coincide.** A simple graph whose adjacency
is the directed edge relation equals the associated simple graph. -/
theorem eq_toSimpleGraph_of_adj_iff (G : SimpleGraph V)
    (adj : ∀ source target, graph.Edge source target ↔ G.Adj source target) :
    G = graph.toSimpleGraph := by
  apply SimpleGraph.adj_inj.mp
  funext s t
  apply propext
  rw [toSimpleGraph_adj]
  constructor
  · intro h
    exact ⟨G.ne_of_adj h, Or.inl ((adj s t).mpr h)⟩
  · rintro ⟨_, edge | edge⟩
    · exact (adj s t).mp edge
    · exact (G.adj_comm t s).mp ((adj t s).mp edge)

/-- **The simple graph as an edge-set graph.** For a symmetric directed
adjacency graph, the associated simple graph is built from its edge relation. -/
theorem toSimpleGraph_eq_fromEdgeSet (symm : Std.Symm graph.Edge) :
    graph.toSimpleGraph = SimpleGraph.fromEdgeSet (Sym2.fromRel symm) := by
  apply SimpleGraph.adj_inj.mp
  funext s t
  apply propext
  rw [toSimpleGraph_adj, SimpleGraph.fromEdgeSet_adj, Sym2.fromRel_prop]
  constructor
  · rintro ⟨hne, edge | edge⟩
    · exact ⟨edge, hne⟩
    · exact ⟨symm.symm _ _ edge, hne⟩
  · rintro ⟨edge, hne⟩
    exact ⟨hne, Or.inl edge⟩

/-- **Reachability agrees for symmetric graphs.** For a symmetric directed
adjacency graph, simple-graph reachability is directed reachability. -/
theorem reachable_toSimpleGraph_iff (symm : Std.Symm graph.Edge) :
    graph.toSimpleGraph.Reachable source target ↔ graph.Reachable source target := by
  rw [toSimpleGraph_eq_fromEdgeSet symm,
    SimpleGraph.reachable_fromEdgeSet_fromRel_eq_reflTransGen]
  exact Iff.rfl

/-- **The vertex enumeration covers all vertices.** The vertex list, seen as a
finset, is the universal finset. -/
private theorem vertices_toFinset [Fintype V] [DecidableEq V] :
    graph.vertices.toFinset = Finset.univ := by
  ext v
  simp [List.mem_toFinset, Finset.mem_univ, graph.vertices_complete v]

/-- **Entry count as a sum of adjacency-list lengths.** On a finite vertex type, the
adjacency entry count is the sum over all vertices of their adjacency-list lengths,
duplicate entries counted with multiplicity. -/
theorem adjacencyEntryCount_eq_sum [Fintype V] :
    graph.adjacencyEntryCount = ∑ vertex, (graph.adjacency vertex).length := by
  classical
  have h := (List.sum_toFinset (fun vertex => (graph.adjacency vertex).length)
    graph.vertices_nodup).symm
  rw [vertices_toFinset] at h
  exact h

/-- **Entry count as a directed-edge count.** On a finite vertex type, when every
adjacency list is duplicate-free, the entry count is the number of ordered pairs
`(s, t)` with an edge from `s` to `t`, self-loops included. -/
theorem adjacencyEntryCount_eq_card_edges [Fintype V] [DecidableEq V]
    (nodup : ∀ vertex, (graph.adjacency vertex).Nodup) :
    graph.adjacencyEntryCount =
      (Finset.univ.filter fun pair : V × V => graph.Edge pair.1 pair.2).card := by
  rw [adjacencyEntryCount_eq_sum, Finset.card_filter, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro v _
  rw [← List.toFinset_card_of_nodup (nodup v)]
  have h : (graph.adjacency v).toFinset =
      Finset.univ.filter (fun w => graph.Edge v w) := by
    ext w
    simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  rw [h, Finset.card_filter]

/-- **Entry count is twice the simple-edge count.** For a symmetric loopless
graph on a finite vertex type with duplicate-free adjacency lists, the entry count
is twice the number of simple-graph edges. -/
theorem adjacencyEntryCount_eq_two_mul_card_edgeFinset [Fintype V] [DecidableEq V]
    (symm : Std.Symm graph.Edge) (loopless : Std.Irrefl graph.Edge)
    (nodup : ∀ vertex, (graph.adjacency vertex).Nodup) :
    graph.adjacencyEntryCount = 2 * graph.toSimpleGraph.edgeFinset.card := by
  rw [adjacencyEntryCount_eq_card_edges nodup, SimpleGraph.two_mul_card_edgeFinset]
  congr 1
  apply Finset.filter_congr
  intro p _
  exact (toSimpleGraph_adj_iff_edge (source := p.1) (target := p.2) symm loopless).symm

end DirectedAdjacency

end Cslib.Algorithms.Lean
