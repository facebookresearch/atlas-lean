/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.EvenShiloachHeapCost
meta import CSLibExt.Algorithms.Lean.Graph.EvenShiloachHeapCost

/-! Query and cost tests for the level heaps, including duplicates and isolated vertices. -/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.EvenShiloach

private def star : DirectedAdjacency (Fin 4) where
  vertices := List.finRange 4
  vertices_nodup := List.nodup_finRange _
  vertices_complete := List.mem_finRange
  adjacency
    | 0 => [1, 1, 2]
    | 1 => [0, 0]
    | 2 => [0]
    | _ => []

private def events : List (HeapEvent (Fin 4)) :=
  [.query 3, .query 0, .raise 1 3, .query 0, .delete 0 2, .query 0, .query 2,
    .delete 1 0, .query 0]

private def initial (v : Fin 4) : ℕ :=
  min 3 (((BreadthFirstSearch.bfs star 0).distance v).getD 3)

-- Five comparisons to build, two to raise, and three for each undirected deletion.
-- The live key at infinity still wins against vacant slots.
#guard Heap.execute star 2 initial events ==
  ([(3, none), (1, some 1), (1, some 2), (3, some 1), (3, none), (3, none)], 13)

-- A rise at the center notifies both leaves, once each despite the duplicates.
#guard Heap.execute star 1 (fun v => min 2 (((BreadthFirstSearch.bfs star 1).distance v).getD 2))
  [.raise 0 2, .query 1, .query 2, .delete 1 0, .query 1] ==
    ([(2, some 0), (2, some 0), (2, none)], 10)

private def singleton : DirectedAdjacency (Fin 1) where
  vertices := [0]
  vertices_nodup := by decide
  vertices_complete := by decide
  adjacency _ := []

example : Heap.execute singleton 0 (fun _ => 0) [.query 0] = ([(1, none)], 0) := by
  decide

example : ¬ValidHeapEvents star 2 initial [.delete 0 1, .delete 1 0] := by
  simp [ValidHeapEvents, Heap.valid, Heap.legal, Heap.step, Heap.start, star]

example : ¬ValidHeapEvents star 2 initial [.raise 1 4] := by
  simp [ValidHeapEvents, Heap.valid, Heap.legal]

example : ¬ValidHeapEvents star 2 initial [.raise 1 2, .raise 1 2] := by
  simp [ValidHeapEvents, Heap.valid, Heap.legal, Heap.step]

example : ∃ r : HeapRun star 2 initial events, r.answersCorrect ∧ r.comparisons ≤ 56 := by
  have hs : ∀ u v, star.Edge u v → star.Edge v u := by
    unfold DirectedAdjacency.Edge
    decide
  have hl : ∀ v, ¬star.Edge v v := by
    unfold DirectedAdjacency.Edge
    decide
  have hv : ValidHeapEvents star 2 initial events := by
    simp only [ValidHeapEvents, Heap.valid, Heap.legal, Heap.step, Heap.start, events,
      initial, BreadthFirstSearch.bfs_eq_bfsModel]
    decide
  obtain ⟨r, hr, hc⟩ := heapMaintenance_bound star 0 2 hs hl events hv
  exact ⟨r, hr, hc.trans (by decide)⟩

end Cslib.Algorithms.Lean.EvenShiloach
