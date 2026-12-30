/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Geometry.EmptyConvexPolygon

open MathlibExt.Geometry.EmptyConvexPolygonNumberErdosProblem216Wanted
open scoped EuclideanGeometry

-- The definition itself has no lower bound on the number of vertices.
example : EmptyConvexPolygonNumberExists 0 := by
  refine ⟨0, fun s _ _ => ⟨∅, ?_⟩⟩
  simp [IsEmptyConvexPolygon]

-- At the first excluded size the negation gives counterexamples above any bound.
example (N : ℕ) : ∃ s : Finset ℝ², N ≤ s.card ∧ EuclideanGeometry.NonTrilinear (s : Set ℝ²) ∧
    ∀ t, ¬ IsEmptyConvexPolygon s t 7 := by
  by_contra! h
  exact emptyConvexPolygonNumberExistsFromSeven_refuted ⟨7, le_rfl, N, h⟩
