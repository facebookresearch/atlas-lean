/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Geometry.SegmentIntersection
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Topology.Algebra.Ring.Real
import MathlibExt.GraphTheory.PlanarQueueNumber.Faces.HalfPlanes

/-!
# Edge functions for a triangle

The edge-function test used in Pineda's *A parallel algorithm for polygon rasterization*
(SIGGRAPH 1988) uses the signed area along each directed edge. We use the convention that
`cross (v - u) (x - u)` is positive on the left of the directed edge from `u` to `v`. The test is
the characterization of triangles by oriented half-planes of
`PlanarQueueNumber.Geometry.Faces.triangle_mem_iff_edge_signs`, whose `cross` is the same
determinant on `ℝ × ℝ`.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Geometry

/-- **Edge-function test for a triangle.** If `a`, `b`, and `c` are counterclockwise and
noncollinear, a point `x` belongs to their closed triangle (the convex hull of the vertices)
exactly when all three directed edge values are nonnegative. It belongs to the topological
interior of that hull exactly when all three are positive. The edge value for `u` to `v` is
`cross (v - u) (x - u)`, twice the signed area of the triangle with vertices `u`, `v`, `x`. -/
theorem triangle_mem_iff_edge_signs (a b c x : ℝ × ℝ) (h : 0 < cross (b - a) (c - a)) :
    (x ∈ _root_.convexHull ℝ {a, b, c} ↔
      0 ≤ cross (b - a) (x - a) ∧ 0 ≤ cross (c - b) (x - b) ∧ 0 ≤ cross (a - c) (x - c)) ∧
    (x ∈ interior (_root_.convexHull ℝ {a, b, c}) ↔
      0 < cross (b - a) (x - a) ∧ 0 < cross (c - b) (x - b) ∧ 0 < cross (a - c) (x - c)) := by
  exact PlanarQueueNumber.Geometry.Faces.triangle_mem_iff_edge_signs a b c x h

end Cslib.Algorithms.Lean.Geometry
