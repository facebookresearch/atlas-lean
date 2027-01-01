/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
import MathlibExt.Geometry.Euclidean.IsoscelesApexAngle

/-!
# Distance from a symmetric parallax baseline

Two observers at `A` and `B`, with `dist A B = 2 * b` and `b > 0`, see a point source `S` with
`dist S A = dist S B`, at distance `d > 0` from the midpoint of `A` and `B`. The apex angle of the
isosceles triangle `A S B`, `EuclideanGeometry.angle_eq_two_mul_arctan_of_dist_eq`, is
`∠ A S B = 2 * arctan (b / d)`, so the parallax angle `p = ∠ A S B / 2` is `arctan (b / d)`.

## Main results

* `WantedExt.Physics.parallax_distance`: in `EuclideanSpace ℝ (Fin 3)`, with `b > 0` and `d > 0`,
  the parallax angle `p = ∠ A S B / 2` satisfies `0 < p < π / 2`, `p = arctan (b / d)` and
  `d = b / tan p`.
-/

namespace WantedExt.Physics

open Real EuclideanGeometry

/-- Two observers at `A` and `B` in Euclidean space, with baseline length `dist A B = 2 * b`,
`b > 0`, see the same stationary point source `S` in the perpendicular-bisector geometry:
`dist S A = dist S B`, at distance `d > 0` from the midpoint `midpoint ℝ A B` of the baseline. The
parallax angle `p` is half the angle between the two lines of sight, `p = ∠ A S B / 2`, in
radians. Then `0 < p < π / 2`, `p = arctan (b / d)` and `d = b / tan p`. The full angular
displacement is `∠ A S B = 2 * p`, not `p`.

The baseline and the distance are in the same unit: with the baseline in astronomical units the
formula returns a distance in astronomical units. This is a Euclidean model with a stationary
source and a known baseline, not an estimator for noisy fitted parallaxes, and `tan p` is not
replaced by `p`.

Source: Andrew Fraknoi, David Morrison and Sidney C. Wolff, *Astronomy 2e* (OpenStax, 2022),
§19.2. -/
public theorem parallax_distance {b d : ℝ} (hb : 0 < b) (hd : 0 < d)
    (A B S : EuclideanSpace ℝ (Fin 3)) (hAB : dist A B = 2 * b) (hS : dist S A = dist S B)
    (hSM : dist S (midpoint ℝ A B) = d) :
    let p : ℝ := ∠ A S B / 2
    0 < p ∧ p < π / 2 ∧ p = arctan (b / d) ∧ d = b / tan p := by
  intro p
  have hp : p = arctan (b / d) := by
    change ∠ A S B / 2 = _
    rw [angle_eq_two_mul_arctan_of_dist_eq hd hAB hS hSM]
    ring
  refine ⟨?_, ?_, hp, ?_⟩
  · rw [hp]
    exact arctan_pos.2 (div_pos hb hd)
  · rw [hp]
    exact arctan_lt_pi_div_two _
  · rw [hp, tan_arctan]
    field_simp

end WantedExt.Physics
