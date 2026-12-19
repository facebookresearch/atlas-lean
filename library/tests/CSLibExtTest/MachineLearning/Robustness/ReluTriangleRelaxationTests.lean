/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Robustness.ReluTriangleRelaxation

/-!
# Tests for the triangle convex-hull relaxation of an unstable ReLU neuron

On the interval `[l, u] = [-1, 2]`, which is not symmetric about `0`, the triangle is
`0 ≤ y`, `z ≤ y`, `y ≤ 2 / 3 * (z + 1)`, with vertices `(-1, 0)`, `(0, 0)` and `(2, 2)`.

* **Hull, not graph.** `(0, 1/2)` lies in the convex hull of the ReLU graph but not on the graph.
* **The slope `u / (u - l)` is exact.** `(1/2, 1)`, on the upper edge, lies in the convex hull,
  and `(0, 1)`, above it, lies outside even the closed convex hull.
* **The two other edges.** `(1, 1/2)`, below the line `y = z`, and `(-1/2, -1/4)`, below `y = 0`,
  lie outside the convex hull.
* **Vertices.** `(2, 2)` is an extreme point of the convex hull. `(1, 1)`, the midpoint of the
  vertices `(0, 0)` and `(2, 2)`, lies in the hull but is not an extreme point.
-/

namespace Cslib.MachineLearning.ReluTriangleRelaxationTests

open Cslib.MachineLearning.Robustness Set

/-- The four statements of `convexHull_reluGraph_eq_triangle` for `l = -1` and `u = 2`. -/
private theorem relu_hull :
    convexHull ℝ ((Icc (-1 : ℝ) 2).graphOn fun z ↦ max z 0) =
        {(z, y) : ℝ × ℝ | 0 ≤ y ∧ z ≤ y ∧ y ≤ 2 / (2 - -1) * (z - -1)} ∧
      closure (convexHull ℝ ((Icc (-1 : ℝ) 2).graphOn fun z ↦ max z 0)) =
        {(z, y) : ℝ × ℝ | 0 ≤ y ∧ z ≤ y ∧ y ≤ 2 / (2 - -1) * (z - -1)} ∧
      {(z, y) : ℝ × ℝ | 0 ≤ y ∧ z ≤ y ∧ y ≤ 2 / (2 - -1) * (z - -1)} =
        convexHull ℝ {(-1, 0), (0, 0), (2, 2)} ∧
      extremePoints ℝ {(z, y) : ℝ × ℝ | 0 ≤ y ∧ z ≤ y ∧ y ≤ 2 / (2 - -1) * (z - -1)} =
        {(-1, 0), (0, 0), (2, 2)} :=
  convexHull_reluGraph_eq_triangle (by norm_num) (by norm_num)

example : ((0 : ℝ), (1 / 2 : ℝ)) ∈ convexHull ℝ ((Icc (-1 : ℝ) 2).graphOn fun z ↦ max z 0) := by
  rw [relu_hull.1]
  norm_num

example : ((0 : ℝ), (1 / 2 : ℝ)) ∉ (Icc (-1 : ℝ) 2).graphOn fun z ↦ max z 0 := by
  norm_num

example : ((1 / 2 : ℝ), (1 : ℝ)) ∈ convexHull ℝ ((Icc (-1 : ℝ) 2).graphOn fun z ↦ max z 0) := by
  rw [relu_hull.1]
  norm_num

example :
    ((0 : ℝ), (1 : ℝ)) ∉ closure (convexHull ℝ ((Icc (-1 : ℝ) 2).graphOn fun z ↦ max z 0)) := by
  rw [relu_hull.2.1]
  norm_num

example : ((1 : ℝ), (1 / 2 : ℝ)) ∉ convexHull ℝ ((Icc (-1 : ℝ) 2).graphOn fun z ↦ max z 0) := by
  rw [relu_hull.1]
  norm_num

example :
    ((-1 / 2 : ℝ), (-1 / 4 : ℝ)) ∉ convexHull ℝ ((Icc (-1 : ℝ) 2).graphOn fun z ↦ max z 0) := by
  rw [relu_hull.1]
  norm_num

example : ((2 : ℝ), (2 : ℝ)) ∈
    extremePoints ℝ (convexHull ℝ ((Icc (-1 : ℝ) 2).graphOn fun z ↦ max z 0)) := by
  rw [relu_hull.1, relu_hull.2.2.2]
  simp

example : ((1 : ℝ), (1 : ℝ)) ∈ convexHull ℝ ((Icc (-1 : ℝ) 2).graphOn fun z ↦ max z 0) ∧
    ((1 : ℝ), (1 : ℝ)) ∉
      extremePoints ℝ (convexHull ℝ ((Icc (-1 : ℝ) 2).graphOn fun z ↦ max z 0)) := by
  rw [relu_hull.1, relu_hull.2.2.2]
  norm_num

end Cslib.MachineLearning.ReluTriangleRelaxationTests
