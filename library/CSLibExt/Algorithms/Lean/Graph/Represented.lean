/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.Represented.Basic
public import CSLibExt.Algorithms.Lean.Graph.Represented.BreadthFirstSearch
public import CSLibExt.Algorithms.Lean.Graph.Represented.Concrete
public import CSLibExt.Algorithms.Lean.Graph.Represented.DepthFirstSearch
public import CSLibExt.Algorithms.Lean.Graph.Represented.DirectedAdjacency
public import CSLibExt.Algorithms.Lean.Graph.Represented.Graph
public import CSLibExt.Algorithms.Lean.Graph.Represented.Refinement
public import CSLibExt.Algorithms.Lean.Graph.Represented.StdTree
public import CSLibExt.Algorithms.Lean.Graph.Represented.TransitiveClosure

/-!
# Directed graphs behind a representation

This development keeps a directed graph in two forms at once.  The abstract
graph is a set of ordered pairs over a vertex type that may be infinite and
carries no order, hashing, or decidable equality.  The represented graph is
an adjacency map, supplied through set and map interfaces whose specification
fields are hypotheses of a structure value rather than global assumptions.
Searches run on the representation and are proved correct against the
abstraction, so an implementation inherits the results by discharging the
same fields.

Vertices are implicit in the edges throughout.  No graph here can record an
isolated vertex, a singleton walk has to name a vertex that an edge touches,
and reachability from a vertex to itself requires that vertex to be in the
graph.  Finiteness is likewise a hypothesis about one graph — finitely many
stored neighbourhoods, each of them finite — and never a restriction on the
vertex type.

Import a submodule directly when only part of this is wanted:

* `Represented.Basic` defines the abstract vocabulary and the set, map, and
  adjacency-map interfaces.  It proves little, on purpose, so that importing
  the definitions doesn't drag in either search.
* `Represented.Graph` proves the theory of those definitions: walks as lists
  of vertices, reachability, cycle removal to a distinct walk, and the
  abstraction theorems for adjacency maps.
* `Represented.DepthFirstSearch` is depth-first search with its five
  invariants.  A reported failure rules out a distinct walk to the target,
  and a success leaves one on the stack.
* `Represented.BreadthFirstSearch` covers distances first, then multi-source
  breadth-first search building a DAG of parents rather than a tree.  The
  level characterization of each iterate is what the three correctness
  theorems read off.
* `Represented.Concrete` instantiates both searches with an adjacency
  function whose neighbourhoods are `Finset`s, implementing the frontier
  operations the abstract interface takes as fields.  Choice is classical
  there, so nothing in it evaluates.
* `Represented.StdTree` is the executable instance, on `Std` extensional
  trees.  Its fueled runs use fuel counted from the stored keys and
  neighbourhoods, and theorems identify them with the abstract searches
  rather than proving a second algorithm correct.
* `Represented.Refinement` relates implementations by their abstractions and
  transfers the searches across representations.  Breadth-first states
  transfer outright; depth-first stacks need compatible choice, while the
  depth-first answer doesn't.
* `Represented.TransitiveClosure` computes reachability from a list of
  sources with a work list, and identifies the result with what the two
  searches find.
* `Represented.DirectedAdjacency` bridges to `DirectedAdjacency`, whose
  vertex list enumerates a whole finite vertex type.  The bridge lands on
  the subtype of vertices that an edge touches, and it preserves edges,
  walks of every length, and reachability.  Only the `Std` version computes.

No module here proves a running-time or complexity bound.  The abstract
searches are noncomputable because their fuel comes from a measure built out
of set cardinality, and the executable runs are the same fueled recursions
with fuel a program can count; that's an equality of results, not a claim
about speed.

## References

M. Abdulaziz, *Elementary Graph Traversal Algorithms*, Archive of Formal
Proofs (entry dated 2025-01-14, BSD)
(https://www.isa-afp.org/entries/Graph_Algorithms.html), for the pair graph,
the walk library, the adjacency-map specification, distances, and both
searches.  Each submodule names the theories it draws on, including the
ones that entry imports, and the transitive-closure module names the
separate entry its work-list shape follows.
-/

@[expose] public section

set_option autoImplicit false
