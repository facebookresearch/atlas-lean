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
  theorems read off.  At iterate `k`, the parent edges are exactly the graph
  edges whose source has finite source distance, whose destination is one
  farther away, and whose destination distance is at most `k`; an edge
  between unreachable vertices has `⊤ = ⊤ + 1`, but the destination bound
  keeps it out of the DAG.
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

The raw executable runs take no proofs, so they evaluate outside the
source conditions their correctness theorems need.  `treeDFSRun` accepts
arbitrary `s` and `t`; correctness requires
`s ∈ dVs ((treePairGraph V).digraphAbs G)`, with no condition on `t`.
Without it, an empty graph with `s = t` still returns `reachable`, because
the initial stack head is the target, although abstract reachability
requires `s` to be a vertex.  `treeBFSRun` accepts absent, mixed, and empty
source sets; correctness requires
`{x | x ∈ srcs} ⊆ dVs ((treePairGraph V).digraphAbs G)`, which empty
sources satisfy.  An absent source starts in the frontier, moves into
`visited` on the first step, and remains a parent-map key with an empty
neighbourhood, but it discovers nothing and contributes no abstract parent
edge.  The run docstrings give the exact fuel, frontier, and final-state
behavior, and the tests pin representative cases down.

No module here proves a running-time or complexity bound.  The abstract
searches are noncomputable because their fuel comes from a measure built out
of set cardinality, and the executable runs are the same fueled recursions
with fuel a program can count; that's an equality of results, not a claim
about speed.

## References

* [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theories `Pair_Graph`, `Vwalk`,
  `Dist`, `Pair_Graph_Specs`, `DFS` and `BFS_2`; theory `DFS`, `DFS_correct_1` and
  `DFS_correct_2`; theory `BFS_2`, `BFS_correct_1`, `BFS_correct_2` and
  `BFS_correct_3`)][abdulaziz2025graphtraversalafp], for the pair graph, the walk library, the
  adjacency-map specification, distances, and both searches.

* [L. Noschinski and R. Neumann, *Graph Theory* (theory `Rtrancl_On`, `rtrancl_on` and
  `symcl`)][noschinskiNeumannGraphTheory], for the domain-restricted closure that theory
  `Pair_Graph` imports.

Each submodule names the theories it draws on, and adapted declarations give the theory and
Isabelle declaration in their own `Source:` paragraphs. The instances, fuel a program can count,
data refinement, and the `DirectedAdjacency` bridge are derived in the submodules that state
them. The transitive-closure module also names the separate entry its work-list shape follows,
marked as not read there.
-/

@[expose] public section

set_option autoImplicit false
