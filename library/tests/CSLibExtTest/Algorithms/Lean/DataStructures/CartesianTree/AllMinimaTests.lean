/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DataStructures.CartesianTree.AllMinima

/-! # Tests for Cartesian trees whose nodes hold all minima -/

namespace CSLibExtTest.Algorithms.Lean.DataStructures.CartesianTree.AllMinimaTests

open Cslib.Algorithms.Lean.CartesianTree

-- The LCP array of `banana$` with its suffix array as leaves: the root holds the three zeros.
example : buildAllMinima [0, 1, 3, 0, 0, 2] [6, 5, 3, 1, 0, 4, 2] =
    .node 0 [.leaf 6, .node 1 [.leaf 5, .node 3 [.leaf 3, .leaf 1]], .leaf 0,
      .node 2 [.leaf 4, .leaf 2]] := by
  rfl

-- Equal keys share one node; increasing keys give a path.
example : buildAllMinima [4, 4, 4] [0, 1, 2, 3] =
    .node 4 [.leaf 0, .leaf 1, .leaf 2, .leaf 3] := by
  rfl

example : buildAllMinima [1, 2] [0, 1, 2] = .node 1 [.leaf 0, .node 2 [.leaf 1, .leaf 2]] := by
  rfl

-- The empty list has a single leaf.
example : IsAllMinima ([] : List ℕ) [7] (.leaf 7) := .leaf 7

-- The relation holds for the computed tree.
example : IsAllMinima [2, 1, 1] ['a', 'b', 'c', 'd']
    (.node 1 [.node 2 [.leaf 'a', .leaf 'b'], .leaf 'c', .leaf 'd']) :=
  isAllMinima_iff.mpr ⟨rfl, rfl⟩

-- With a wrong number of leaves there is no tree.
example (t : MultiwayTree ℕ ℕ) : ¬ IsAllMinima [1] [0] t := fun h => by
  simpa using h.length_eq

-- Two nodes with the same key on a right edge are not a tree with all minima.
example : ¬ IsAllMinima [1, 1] [0, 1, 2] (.node 1 [.leaf 0, .node 1 [.leaf 1, .leaf 2]]) := by
  rw [isAllMinima_iff]
  rintro ⟨-, h⟩
  have h' : buildAllMinima [1, 1] [0, 1, 2] = .node 1 [.leaf 0, .leaf 1, .leaf 2] := rfl
  rw [h'] at h
  simp at h

end CSLibExtTest.Algorithms.Lean.DataStructures.CartesianTree.AllMinimaTests
