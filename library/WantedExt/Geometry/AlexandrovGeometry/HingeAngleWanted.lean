/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Geometry.AlexandrovGeometry.HingeAngle

/-!
# The angle of a geodesic hinge does not depend on the curvature

The target statement that neither the existence nor the value of the angle of a geodesic hinge
(`AlexandrovGeometry.HasHingeAngle`) depends on the curvature used for its comparison angles.

## References

- [S. Alexander, V. Kapovitch and A. Petrunin, *Alexandrov geometry: foundations*
  (§6C)][alexander2023foundationsv6]
-/

public section

namespace AlexandrovGeometry

/-- **The angle of a geodesic hinge does not depend on the curvature.** For a metric space `X`,
`p x y : X`, `γ η : ℝ → X` and real numbers `κ`, `κ'`, `θ`,
`AlexandrovGeometry.HasHingeAngle κ p x y γ η θ` holds if and only if
`AlexandrovGeometry.HasHingeAngle κ' p x y γ η θ` holds. Here `HasHingeAngle κ p x y γ η θ` says
that `γ` is a geodesic segment from `p` to `x` and `η` a geodesic segment from `p` to `y`
(`Metric.IsGeodesicSegment`), with `x ≠ p` and `y ≠ p`, and that the comparison angle at `p` of
`γ s` and `η t` for curvature `κ` (`AlexandrovGeometry.comparisonAngle κ p (γ s) (η t)`) tends to
`θ` as `(s, t)` tends to `(0, 0)` through the pairs with `0 < s ≤ d(p, x)` and `0 < t ≤ d(p, y)` for
which this comparison angle is admissible (`AlexandrovGeometry.ModelAngleDefined κ p (γ s) (η t)`).
So neither the existence of the angle of a hinge nor its value depends on `κ`.

Source: [S. Alexander, V. Kapovitch and A. Petrunin, *Alexandrov geometry: foundations* (§6C,
pp. 64–65, Lemma 6.4 and the remark after it)][alexander2023foundationsv6]; published as
[S. Alexander, V. Kapovitch and A. Petrunin, *Alexandrov Geometry: Foundations*, Graduate Studies in
Mathematics 236 (2024)][alexander2024foundations] (not read; unverified). -/
theorem_wanted hasHingeAngle_iff_hasHingeAngle {X : Type*} [MetricSpace X] (κ κ' : ℝ) {p x y : X}
    {γ η : ℝ → X} {θ : ℝ} :
    HasHingeAngle κ p x y γ η θ ↔ HasHingeAngle κ' p x y γ η θ

end AlexandrovGeometry
