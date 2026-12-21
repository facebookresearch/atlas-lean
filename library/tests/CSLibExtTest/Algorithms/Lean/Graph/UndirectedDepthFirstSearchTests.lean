/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.UndirectedDepthFirstSearch
public meta import CSLibExt.Algorithms.Lean.Graph.DepthFirstSearch
public import Mathlib.Tactic.FinCases

/-!
# Tests for the depth-first search of an undirected graph

On the triangle with adjacency lists `0: [1, 2]`, `1: [0, 2]` and `2: [0, 1]`, the search from
`0` gives `0`, `1` and `2` the numbers `1`, `2` and `3`, builds the tree arcs `0 → 1` and
`1 → 2` and the frond `2 ⇢ 0`, and passes over the entries `0` in the list of `1` and `1` in the
list of `2` (each the father) and `2` in the list of `0` (numbered above `0` by then). The
left-first search of the same lists from `0` discovers `0, 1, 2` and records the same
`(child, parent)` pairs. On a single vertex with an empty list, the search is one call that
numbers the vertex.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.UndirectedDepthFirstSearchTests

open UndirectedDepthFirstSearch

/-! ### The triangle -/

/-- The triangle on `Fin 3`, with adjacency lists `0: [1, 2]`, `1: [0, 2]` and `2: [0, 1]`. -/
def triangle : DirectedAdjacency (Fin 3) where
  vertices := [0, 1, 2]
  vertices_nodup := by decide
  vertices_complete := by intro v; fin_cases v <;> simp
  adjacency v := if v = 0 then [1, 2] else if v = 1 then [0, 2] else [0, 1]

/-- These lists form an adjacency structure of the complete graph on three vertices. -/
example : IsAdjacencyStructure (⊤ : SimpleGraph (Fin 3)) triangle where
  nodup := by intro v; fin_cases v <;> decide
  edge_iff := by
    intro v w
    fin_cases v <;> fin_cases w <;> simp [DirectedAdjacency.Edge, triangle]

/-- The state in which the search of `triangle` from `0` returns. -/
def triangleResult : SearchState (Fin 3) where
  number := Function.update (Function.update (Function.update (fun _ => 0) 0 1) 1 2) 2 3
  counter := 3
  parents := [(1, 0), (2, 1)]
  fronds := [(2, 0)]

/-- The search of `triangle` from `0` returns in `triangleResult`: in `DFS(1, 0)` the entry `0`
is passed over as the father, in `DFS(2, 1)` the entry `0` gives the frond `2 ⇢ 0` and the entry
`1` is passed over as the father, and back in `DFS(0, 0)` the entry `2` is passed over. -/
theorem triangle_isSearchResult : IsSearchResult triangle 0 triangleResult :=
  .intro
    (.tree (by decide)
      (.intro
        (.skip (by decide) (by decide)
          (.tree (by decide)
            (.intro
              (.frond (by decide) (by decide) (by decide)
                (.skip (by decide) (by decide) .nil)))
            .nil)))
      (.skip (by decide) (by decide) .nil))

/-- The tree arcs `0 → 1` and `1 → 2` and the frond `2 ⇢ 0` are the arcs of the directed graph
of the result; the edge between `0` and `1` is directed from `0` to `1` only. -/
example : triangleResult.toDigraph.Adj 0 1 ∧ triangleResult.toDigraph.Adj 1 2 ∧
    triangleResult.toDigraph.Adj 2 0 ∧ ¬ triangleResult.toDigraph.Adj 1 0 := by
  simp [SearchState.toDigraph, DepthFirstSearch.ParentRel, triangleResult]

-- The left-first search of the same lists from `0` discovers `0, 1, 2` and records the same
-- `(child, parent)` pairs; each number in `triangleResult` is one more than the position of its
-- vertex in that discovery order.
#guard (DepthFirstSearch.dfs triangle [0]).preorder == [0, 1, 2]
#guard (DepthFirstSearch.dfs triangle [0]).parents == triangleResult.parents
#guard ([0, 1, 2] : List (Fin 3)).map triangleResult.number ==
  ([0, 1, 2] : List (Fin 3)).map fun v => (DepthFirstSearch.dfs triangle [0]).preorder.idxOf v + 1

/-! ### A single vertex -/

/-- One vertex with an empty adjacency list. -/
def single : DirectedAdjacency Unit where
  vertices := [()]
  vertices_nodup := by decide
  vertices_complete := by intro v; simp
  adjacency := fun _ => []

/-- The search of `single` is the call `DFS((), 0)`, which numbers the vertex `1` and scans an
empty list. -/
example : IsSearchResult single ()
    { number := Function.update (fun _ => 0) () 1, counter := 1, parents := [], fronds := [] } :=
  .intro .nil

end Cslib.Algorithms.Lean.UndirectedDepthFirstSearchTests
