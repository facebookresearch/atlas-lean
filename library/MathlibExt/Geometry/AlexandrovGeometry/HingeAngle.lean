/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.AlexandrovGeometry.FourPointComparison
public import MathlibExt.Topology.MetricSpace.GeodesicSpace
public import Mathlib.Topology.Order.Basic

/-!
# Angle of a geodesic hinge

A hinge at a point `p` of a metric space is a pair of geodesic segments from `p` to two points
different from `p`. Its angle is the limit of the comparison angles at `p` of points of the two
segments as these points approach `p`, when this limit exists. `HasHingeAngle κ p x y γ η θ` says
that this limit, for curvature `κ`, exists and equals the real number `θ`. The unfolding lemma and
the bound `0 ≤ θ ≤ π` are in `MathlibExt.Geometry.AlexandrovGeometry.HingeAngleBasic`.

## References

- [S. Alexander, V. Kapovitch and A. Petrunin, *Alexandrov geometry: foundations*
  (§§6A–6C)][alexander2023foundationsv6]
-/

public section

namespace AlexandrovGeometry

open Filter Topology

/-- **Angle of a geodesic hinge.** For a metric space `X` with distance `d`, real numbers `κ` and
`θ`, points `p x y : X` and maps `γ η : ℝ → X`, `HasHingeAngle κ p x y γ η θ` says that `γ` and `η`
form a hinge at `p` and that the angle of this hinge exists and equals `θ`. Here `γ` and `η` form a
hinge at `p` when `γ` is a geodesic segment from `p` to `x` and `η` a geodesic segment from `p` to
`y` (`Metric.IsGeodesicSegment`: `γ 0 = p`, `γ (d(p, x)) = x` and `d(γ s, γ t) = |s - t|` for all
`s t ∈ [0, d(p, x)]`, and likewise for `η`), with `x ≠ p` and `y ≠ p`. The angle of the hinge is the
limit of the comparison angle at `p` of `γ s` and `η t` for curvature `κ`
(`AlexandrovGeometry.comparisonAngle κ p (γ s) (η t)`) as `(s, t)` tends to `(0, 0)` through the
pairs with `0 < s ≤ d(p, x)` and `0 < t ≤ d(p, y)` for which this comparison angle is admissible
(`AlexandrovGeometry.ModelAngleDefined κ p (γ s) (η t)`: the distances `d(γ s, η t)`, `d(p, γ s)`
and `d(p, η t)` satisfy the triangle inequalities, their sum is less than `2π/√κ` when `κ > 0`, and
`d(p, γ s)` and `d(p, η t)` are positive).

Source: [S. Alexander, V. Kapovitch and A. Petrunin, *Alexandrov geometry: foundations* (§6A,
p. 62, hinges; §6B, p. 63, model triangles and model angles; §6C, p. 64, the angle of a
hinge)][alexander2023foundationsv6]; published as [S. Alexander, V. Kapovitch and A. Petrunin,
*Alexandrov Geometry: Foundations*, Graduate Studies in Mathematics 236
(2024)][alexander2024foundations] (not read; unverified). -/
def HasHingeAngle {X : Type*} [MetricSpace X] (κ : ℝ) (p x y : X) (γ η : ℝ → X) (θ : ℝ) :
    Prop :=
  Metric.IsGeodesicSegment γ p x ∧ Metric.IsGeodesicSegment η p y ∧ x ≠ p ∧ y ≠ p ∧
    Tendsto (fun st : ℝ × ℝ => comparisonAngle κ p (γ st.1) (η st.2))
      (𝓝[{st : ℝ × ℝ | st.1 ∈ Set.Ioc 0 (dist p x) ∧ st.2 ∈ Set.Ioc 0 (dist p y) ∧
        ModelAngleDefined κ p (γ st.1) (η st.2)}] (0, 0)) (𝓝 θ)

end AlexandrovGeometry
