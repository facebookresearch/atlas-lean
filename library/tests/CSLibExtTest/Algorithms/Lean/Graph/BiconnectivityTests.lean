/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.Biconnectivity
public import Mathlib.Tactic.FinCases

/-!
# Tests for Tarjan's biconnectivity algorithm

* On the triangle with adjacency lists `0: [1, 2]`, `1: [0, 2]` and `2: [0, 1]`, the algorithm
  outputs one component, `{(0, 1), (1, 2), (2, 0)}`: the call for `0` builds the tree arcs
  `0 → 1` and `1 → 2` and the frond `2 ⇢ 0`, and on its return from `1` pops `(2, 0)` and
  `(1, 2)` off the stack, then `(0, 1)`.
* On the path `0 - 1 - 2`, with lists `0: [1]`, `1: [0, 2]` and `2: [1]`, it outputs the two
  components `{(1, 2)}` and `{(0, 1)}`, in this order.
* On the graph with triangles `0 - 1 - 2 - 0` and `1 - 3 - 4 - 1`, the bridge `0 - 5`, the
  separate edge `6 - 7` and the isolated vertex `8`, all lists in ascending order, it outputs
  `{(1, 3), (3, 4), (4, 1)}`, then `{(0, 1), (1, 2), (2, 0)}`, then `{(0, 5)}` and `{(6, 7)}`.
  The first component is closed at the tree arc `1 → 3` with `LOWPT(3) = NUMBER(1)`, leaving the
  edges of the first triangle on the stack; the second is closed at `0 → 1`, the root, and
  empties the stack before the outer loop starts the search from `6`.
* On two vertices with no edge, the outer loop calls `BICONNECT` on each vertex and the output
  is empty, and so it is on the empty vertex type.
* `State.closeComponent` stops popping at the first edge whose first vertex is numbered below
  `w`, pops one more entry, and adds `(v, w)`.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.BiconnectivityTests

open Biconnectivity UndirectedDepthFirstSearch

/-! ### The triangle -/

/-- The triangle on `Fin 3`, with adjacency lists `0: [1, 2]`, `1: [0, 2]` and `2: [0, 1]`. -/
def triangle : DirectedAdjacency (Fin 3) where
  vertices := [0, 1, 2]
  vertices_nodup := by decide
  vertices_complete := by intro v; fin_cases v <;> simp
  adjacency v := if v = 0 then [1, 2] else if v = 1 then [0, 2] else [0, 1]

/-- These lists form an adjacency structure of the complete graph on three vertices. -/
theorem triangle_isAdjacencyStructure : IsAdjacencyStructure (⊤ : SimpleGraph (Fin 3)) triangle
    where
  nodup := by intro v; fin_cases v <;> decide
  edge_iff := by
    intro v w
    fin_cases v <;> fin_cases w <;> simp [DirectedAdjacency.Edge, triangle]

/-- The algorithm outputs the single component `{(0, 1), (1, 2), (2, 0)}` on the triangle. In
`BICONNECT(1, 0)` the entry `0` is passed over as the father; in `BICONNECT(2, 1)` the entry `0`
gives a frond and the entry `1` is passed over; back in `BICONNECT(0, 0)` the component is closed
after the tree arc `0 → 1` and the entry `2` is passed over; the outer loop passes over `1` and
`2`. -/
theorem triangle_isOutput :
    IsOutput (⊤ : SimpleGraph (Fin 3)) triangle [{(0, 1), (1, 2), (2, 0)}] :=
  ⟨triangle_isAdjacencyStructure, _,
    .call (by decide)
      (.intro
        (.tree (by decide)
          (.intro
            (.skip (by decide) (by decide)
              (.tree (by decide)
                (.intro
                  (.frond (by decide) (by decide) (by decide)
                    (.skip (by decide) (by decide) .nil)))
                .nil)))
          (.skip (by decide) (by decide) .nil)))
      (.skip (by decide) (.skip (by decide) .nil)),
    by decide⟩

/-! ### A path -/

/-- The path `0 - 1 - 2`, with adjacency lists `0: [1]`, `1: [0, 2]` and `2: [1]`. -/
def path : DirectedAdjacency (Fin 3) where
  vertices := [0, 1, 2]
  vertices_nodup := by decide
  vertices_complete := by intro v; fin_cases v <;> simp
  adjacency v := if v = 0 then [1] else if v = 1 then [0, 2] else [1]

/-- The path graph `0 - 1 - 2`. -/
def pathGraph : SimpleGraph (Fin 3) :=
  SimpleGraph.fromRel fun v w => v.val + 1 = w.val

/-- These lists form an adjacency structure of the path graph. -/
theorem path_isAdjacencyStructure : IsAdjacencyStructure pathGraph path where
  nodup := by intro v; fin_cases v <;> decide
  edge_iff := by
    intro v w
    fin_cases v <;> fin_cases w <;> simp [DirectedAdjacency.Edge, path, pathGraph]

/-- The algorithm outputs the two components `{(1, 2)}` and `{(0, 1)}` on the path, in the order
in which they are started: the first is closed on the return from `2` to `1`, the second on the
return from `1` to `0`. -/
theorem path_isOutput : IsOutput pathGraph path [{(1, 2)}, {(0, 1)}] :=
  ⟨path_isAdjacencyStructure, _,
    .call (by decide)
      (.intro
        (.tree (by decide)
          (.intro
            (.skip (by decide) (by decide)
              (.tree (by decide)
                (.intro (.skip (by decide) (by decide) .nil))
                .nil)))
          .nil))
      (.skip (by decide) (.skip (by decide) .nil)),
    by decide⟩

/-! ### Two blocks sharing a vertex, a bridge, a separate edge and an isolated vertex -/

/-- The edges of `blocks`: the triangles `0 - 1 - 2 - 0` and `1 - 3 - 4 - 1`, the bridge `0 - 5`
and the edge `6 - 7`; the vertex `8` is isolated. -/
def blocksEdges : List (ℕ × ℕ) := [(0, 1), (0, 2), (1, 2), (1, 3), (1, 4), (3, 4), (0, 5), (6, 7)]

/-- The graph on `Fin 9` with the edges `blocksEdges`. -/
def blocksGraph : SimpleGraph (Fin 9) :=
  SimpleGraph.fromRel fun v w => (v.val, w.val) ∈ blocksEdges

/-- The adjacency lists of `blocksGraph`, each in ascending order: `0: [1, 2, 5]`,
`1: [0, 2, 3, 4]`, `2: [0, 1]`, `3: [1, 4]`, `4: [1, 3]`, `5: [0]`, `6: [7]`, `7: [6]`, `8: []`. -/
def blocks : DirectedAdjacency (Fin 9) where
  vertices := [0, 1, 2, 3, 4, 5, 6, 7, 8]
  vertices_nodup := by decide
  vertices_complete := by intro v; fin_cases v <;> simp
  adjacency v :=
    ([[1, 2, 5], [0, 2, 3, 4], [0, 1], [1, 4], [1, 3], [0], [7], [6], []] :
      List (List (Fin 9))).getD v.val []

/-- These lists form an adjacency structure of `blocksGraph`. -/
theorem blocks_isAdjacencyStructure : IsAdjacencyStructure blocksGraph blocks where
  nodup := by intro v; fin_cases v <;> decide
  edge_iff := by
    intro v w
    fin_cases v <;> fin_cases w <;> simp [DirectedAdjacency.Edge, blocks, blocksGraph, blocksEdges]

/-- The algorithm outputs `{(1, 3), (3, 4), (4, 1)}`, `{(0, 1), (1, 2), (2, 0)}`, `{(0, 5)}` and
`{(6, 7)}`, in this order. In `BICONNECT(2, 1)` and `BICONNECT(4, 3)` the entries `0` and `1`
give the fronds `2 ⇢ 0` and `4 ⇢ 1`. Back in `BICONNECT(1, 0)` after the tree arc `1 → 3`,
`LOWPT(3) = 2 = NUMBER(1)` closes the first component, which pops `(4, 1)` and `(3, 4)`, then
`(1, 3)`, and leaves `(2, 0)`, `(1, 2)` and `(0, 1)` on the stack. Back in `BICONNECT(0, 0)`
after `0 → 1`, the second component pops them all; after `0 → 5` the bridge is a component of its
own. The outer loop then calls `BICONNECT(6, 0)`, which closes `{(6, 7)}`, and `BICONNECT(8, 0)`,
which scans an empty list. -/
theorem blocks_isOutput :
    IsOutput blocksGraph blocks
      [{(1, 3), (3, 4), (4, 1)}, {(0, 1), (1, 2), (2, 0)}, {(0, 5)}, {(6, 7)}] :=
  ⟨blocks_isAdjacencyStructure, _,
    .call (by decide)
      (.intro
        (.tree (by decide)
          (.intro
            (.skip (by decide) (by decide)
              (.tree (by decide)
                (.intro
                  (.frond (by decide) (by decide) (by decide)
                    (.skip (by decide) (by decide) .nil)))
                (.tree (by decide)
                  (.intro
                    (.skip (by decide) (by decide)
                      (.tree (by decide)
                        (.intro
                          (.frond (by decide) (by decide) (by decide)
                            (.skip (by decide) (by decide) .nil)))
                        .nil)))
                  (.skip (by decide) (by decide) .nil)))))
          (.skip (by decide) (by decide)
            (.tree (by decide)
              (.intro (.skip (by decide) (by decide) .nil))
              .nil))))
      (.skip (by decide) (.skip (by decide) (.skip (by decide) (.skip (by decide)
        (.skip (by decide)
          (.call (by decide)
            (.intro
              (.tree (by decide)
                (.intro (.skip (by decide) (by decide) .nil))
                .nil))
            (.skip (by decide)
              (.call (by decide) (.intro .nil) .nil)))))))),
    by decide⟩

/-! ### Graphs with no edges -/

/-- Two vertices with empty adjacency lists. -/
def twoPoints : DirectedAdjacency Bool where
  vertices := [false, true]
  vertices_nodup := by decide
  vertices_complete := by intro v; cases v <;> simp
  adjacency := fun _ => []

/-- The outer loop calls `BICONNECT` on both vertices, and no component is started. -/
theorem twoPoints_isOutput : IsOutput (⊥ : SimpleGraph Bool) twoPoints [] :=
  ⟨⟨fun _ => List.nodup_nil, fun _ _ => by simp [DirectedAdjacency.Edge, twoPoints]⟩, _,
    .call (by decide) (.intro .nil) (.call (by decide) (.intro .nil) .nil), rfl⟩

/-- The empty vertex type, with its empty vertex list. -/
def noVertices : DirectedAdjacency Empty where
  vertices := []
  vertices_nodup := List.nodup_nil
  vertices_complete := fun v => v.elim
  adjacency := fun _ => []

/-- On the empty vertex type the outer loop makes no call and the output is empty. -/
theorem noVertices_isOutput : IsOutput (⊥ : SimpleGraph Empty) noVertices [] :=
  ⟨⟨fun _ => List.nodup_nil, fun v => v.elim⟩, _, .nil, rfl⟩

/-! ### Closing a component -/

/-- A state with numbers `0 ↦ 1`, `1 ↦ 2`, `2 ↦ 3` and the stack `(2, 0), (1, 2), (0, 1)`, top
first. -/
def stacked : State (Fin 3) where
  number v := v.val + 1
  lowpt v := v.val + 1
  counter := 3
  stack := [(2, 0), (1, 2), (0, 1)]
  components := []

-- At the tree arc `0 → 1`, the edges `(2, 0)` and `(1, 2)` have first vertex numbered at least
-- `NUMBER(1) = 2` and are popped, then `(0, 1)` is popped too.
example : (stacked.closeComponent 0 1).stack = [] ∧
    (stacked.closeComponent 0 1).components = [{(0, 1), (1, 2), (2, 0)}] := by decide
-- At the tree arc `1 → 2`, only `(2, 0)` has first vertex numbered at least `NUMBER(2) = 3`;
-- it is popped, then the next entry `(1, 2)`.
example : (stacked.closeComponent 1 2).stack = [(0, 1)] ∧
    (stacked.closeComponent 1 2).components = [{(1, 2), (2, 0)}] := by decide

end Cslib.Algorithms.Lean.BiconnectivityTests
