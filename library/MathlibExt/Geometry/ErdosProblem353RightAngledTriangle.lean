/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/353.lean` (google-deepmind/formal-conjectures, commit
ee045733ed45dd6c40352d322ca2268ea8abc3a5):
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

module

public import MathlibExt.Geometry.ErdosProblem353RightAngledTriangle.Construction
public import MathlibExt.Geometry.ErdosProblem353RightAngledTriangle.Overlap

/-!
# Right-angled triangles of area one

Apply the compact-set overlap argument to a family of third-vertex maps.
For a distant center `c`, the displacement at `x` is perpendicular to the segment
from `c` to `x` and has length `2 / dist x c`. The resulting triangle has area one.
The inverse is 2-Lipschitz on the image of the compact subset, giving a lower
bound on the image's two-dimensional Hausdorff measure.

The compact-subset step adapts the argument from
`MathlibExt.Geometry.ErdosProblem353IsoscelesTriangleHolds`.
The definition and target statement retain the source record `FC-ErdosProblem353`
and their original attribution.
-/

@[expose] public section

open EuclideanGeometry MeasureTheory
open scoped EuclideanSpace

namespace MathlibExt.Geometry.ErdosProblem353Wanted

/-- Infinite-measure sets contain area-1 right-angled triangles. -/
def rightAngledTriangle : Prop :=
  ∀ A : Set ℝ², MeasurableSet A → volume A = ⊤ →
    ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A,
      IsRightAngled a b c ∧
      volume (convexHull ℝ {a, b, c}) = 1

/--
Resolved true: Every formalized target is proved. Koizumi (arXiv:2501.01914, Proc. Amer. Math.
Soc.) proved that every measurable planar set of infinite measure contains the vertices of an
isosceles trapezoid, an isosceles triangle, and a right-angled triangle of area 1; Kovač and
Predojević (arXiv:2412.11725) proved the cyclic-quadrilateral case. Their negative answer for
convex polygons with congruent sides concerns a source variant that is not formalized here
(erdosproblems.com/353, checked 2026-10-22: proved (Lean)). This target holds: Koizumi
(arXiv:2501.01914) gives the affirmative answer for right-angled triangles: such a set contains
the vertices of a right-angled triangle of area 1. Source: Junnosuke Koizumi, Isosceles
trapezoids of unit area with vertices in sets of infinite planar measure, arXiv:2501.01914
(trapezoid, isosceles-triangle, and right-triangle parts), Proc. Amer. Math. Soc. 153 (2025),
4753–4758, https://arxiv.org/abs/2501.01914; Kovač–Predojević [KoPr24], Polygons of unit area
with vertices in sets of infinite planar measure, arXiv:2412.11725 (cyclic-quadrilateral
positive and congruent-sides negative parts), https://arxiv.org/abs/2412.11725. Moved from
`OpenConjectures/Geometry/ErdosProblem353`.
-/
theorem rightAngledTriangle_holds : rightAngledTriangle := by
  intro A hA hvol
  have hpos : 0 < volume A := by rw [hvol]; exact ENNReal.zero_lt_top
  have hu : ¬ Bornology.IsBounded A := fun h => (h.measure_lt_top (μ := volume)).ne hvol
  let G := fun c : ℝ² => (exists_right_map c).choose
  have hG (c : ℝ²) := (exists_right_map c).choose_spec
  obtain ⟨c, hc, x, hx, hr, him⟩ := exists_distant_pair hA hpos hu G
    (fun c x h => ((hG c).1 x h).1) (fun c => (hG c).2)
  exact ⟨c, hc, x, hx, G c x, him, ((hG c).1 x hr).2⟩

end MathlibExt.Geometry.ErdosProblem353Wanted
