/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Geometry.AlexandrovGeometry.FourPointComparison
public import MathlibExt.Topology.MetricSpace.GeodesicSpace

/-!
# Point-on-side comparison from four-point comparison

In a metric space satisfying the four-point comparison for curvature `κ` at every quadruple of
points (`AlexandrovGeometry.IsAlex`), moving the second endpoint of a comparison angle at `x` from
`y` to a point `z` inside a geodesic segment from `x` to `y` does not decrease the comparison
angle, when the comparison angle at `x` of `p` and `y` is admissible.

## Main statements

* `AlexandrovGeometry.IsAlex.comparisonAngle_le_of_isGeodesicSegment`: point-on-side comparison.

## References

* [S. Alexander, V. Kapovitch and A. Petrunin,
  *Alexandrov geometry: foundations*][alexander2023foundationsv6]
-/

public section

namespace AlexandrovGeometry

/-- **Point-on-side comparison from four-point comparison.** Suppose that the metric space `X`
satisfies the four-point comparison for curvature `κ` at every quadruple of points (`IsAlex κ X`).
Let `γ` be a geodesic segment from `x` to `y` (`Metric.IsGeodesicSegment`), let `0 < t < d(x, y)`
and `z = γ(t)`, and let `p` be a point with `p ≠ y` and `p ≠ z` such that the comparison angle at
`x` of `p` and `y` is admissible (`ModelAngleDefined κ x p y`). Then the comparison angle at `x` of
`p` and `y` is at most the comparison angle at `x` of `p` and `z`:
`comparisonAngle κ x p y ≤ comparisonAngle κ x p z`.

Source: [S. Alexander, V. Kapovitch and A. Petrunin, *Alexandrov geometry: foundations*
(Theorem 8.14(b), p. 86, for spaces that are CBB(κ) in the sense of Definitions 8.1–8.2,
pp. 81–82, with the model triangles and model angles of Section 6B,
p. 63)][alexander2023foundationsv6]; the distinctness of `p` from `y` and from `z` is assumed as on
the ATLAS roadmap page *Point-on-side comparison from four-point comparison*. -/
theorem_wanted IsAlex.comparisonAngle_le_of_isGeodesicSegment {X : Type*} [MetricSpace X]
    {κ : ℝ} (hX : IsAlex κ X) {x y : X} {γ : ℝ → X} (hγ : Metric.IsGeodesicSegment γ x y)
    {t : ℝ} (ht₀ : 0 < t) (ht : t < dist x y) {p z : X} (hz : γ t = z) (hpy : p ≠ y)
    (hpz : p ≠ z) (hxpy : ModelAngleDefined κ x p y) :
    comparisonAngle κ x p y ≤ comparisonAngle κ x p z

end AlexandrovGeometry
