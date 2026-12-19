/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Geometry.MinkowskiBoundary
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # The linear-time Minkowski sum of two convex polygons -/

open scoped Pointwise
open Cslib.Algorithms.Lean.Geometry Cslib.Algorithms.Lean.Geometry.MinkowskiPolygons

-- The scan keeps the edge of least angle: the fourth one, pointing east.
example : (firstEdgeIndex [((0 : ℝ), 1), (-1, 0), (0, -1), (1, 0)]).ret = 3 := by
  norm_num [firstEdgeIndex, scanFirstEdge, Earlier, upper, cross]

-- Merge the edges of the unit square with those of the triangle `(0, 0)`, `(1, 0)`, `(0, 1)`,
-- both starting east: the east and south edges are co-directed and are added, giving the
-- pentagon `[0, 1]² + triangle`, whose last edge returns to the start.
example : (walkMergedEdges 7 ((0 : ℝ), 0) [(1, 0), (0, 1), (-1, 0), (0, -1)]
    [(1, 0), (-1, 1), (0, -1)]).ret = [(0, 0), (2, 0), (2, 1), (1, 2), (0, 2)] := by
  norm_num [walkMergedEdges, Earlier, upper, cross]

-- Without enough fuel the walk stops early.
example : (walkMergedEdges 2 ((0 : ℝ), 0) [(1, 0), (0, 1), (-1, 0), (0, -1)]
    [(1, 0), (-1, 1), (0, -1)]).ret = [(0, 0), (2, 0)] := by
  norm_num [walkMergedEdges, Earlier, upper, cross]

/-- The unit square, counterclockwise. -/
private noncomputable def square : TangentPolygon ℝ 4 := #v[(0, 0), (1, 0), (1, 1), (0, 1)]

/-- A right triangle, listed clockwise. -/
private noncomputable def triangle : TangentPolygon ℝ 3 := #v[(0, 0), (0, 1), (1, 0)]

private theorem square_isCyclicConvex : square.IsCyclicConvex := by
  refine ⟨by norm_num, fun i j h ↦ ?_, Or.inl fun i j hji hjn ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all [square, Prod.ext_iff]
  · fin_cases i <;> fin_cases j <;> simp_all [square, direction, cross]

private theorem triangle_isCyclicConvex : triangle.IsCyclicConvex := by
  refine ⟨le_rfl, fun i j h ↦ ?_, Or.inr fun i j hji hjn ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all [triangle, Prod.ext_iff]
  · fin_cases i <;> fin_cases j <;> simp_all [triangle, direction, cross]

-- The clockwise triangle is accepted: the computed boundary of the sum is a counterclockwise
-- polygon with at most seven vertices whose hull is the sum of the two hulls.
example : ∃ (k : ℕ) (out : TangentPolygon ℝ k),
    (minkowskiBoundary square triangle).ret = out.toList ∧ Counterclockwise out ∧
      carrier out = carrier square + carrier triangle ∧ k ≤ 7 := by
  obtain ⟨-, -, C, -, h⟩ := minkowskiConvexPolygons_spec
  obtain ⟨k, out, hret, hccw, hcarrier, -, -, -, -, hk, -⟩ :=
    h 4 3 square triangle square_isCyclicConvex triangle_isCyclicConvex
  exact ⟨k, out, hret, hccw, hcarrier, hk⟩
