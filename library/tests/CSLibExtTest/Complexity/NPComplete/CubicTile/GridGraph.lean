/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CubicTile.GridGraph

open MetaMathlibExt.Complexity.NPComplete.CubicTile

open Classical in
-- Width and height one already give the full graph guarantees.
example (bits : List Bool) :
    (gridGraph 1 1 bits).IsRegularOfDegree 3 ∧ (gridGraph 1 1 bits).IsHamiltonian ∧
      (gridGraph 1 1 bits).IsPlanar :=
  ⟨cubic (by decide) (by decide) bits, hamiltonian (by decide) (by decide) bits,
    planar_gridGraph (by decide) (by decide) bits⟩

-- All four blocks are counted even with both kinds of seams present.
example (bits : List Bool) :
    (∃ s : Finset (Fin (order 2 2)), 36716 ≤ s.card ∧
      (gridGraph 2 2 bits).IsIndepSet (s : Set _)) ↔ GridSat 2 2 bits :=
  feasible_iff (m := 2) (n := 2) (by decide) (by decide) bits

open Classical in
-- The extra neighbor of each vertex lies outside the two cycle edges.
example (bits : List Bool) (i : Fin (order 1 1)) :
    ∃ j, (gridGraph 1 1 bits).Adj i j ∧ ¬(SimpleGraph.cycleGraph (order 1 1)).Adj i j := by
  obtain ⟨j, hj, he⟩ := grid_neighbors (m := 1) (n := 1) (by decide) (by decide) bits i
  refine ⟨j, ?_, ?_⟩
  · rw [← SimpleGraph.mem_neighborFinset, he]
    exact Finset.mem_insert_self ..
  · rwa [← SimpleGraph.mem_neighborFinset]
