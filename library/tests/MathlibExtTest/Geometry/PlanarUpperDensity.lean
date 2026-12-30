/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.PlanarUpperDensity

/-!
# Tests for the upper density of a planar set

The empty set has upper density $0$ and the whole plane has upper density $1$ about every centre,
and the upper density of any set is the same about the origin and about any other point.
-/

open MeasureTheory Metric Filter MathlibExt.Geometry.PlanarUpperDensity

-- The empty set fills no part of any disk.
example (x : EuclideanSpace ℝ (Fin 2)) : upperDensity ∅ x = 0 := by
  simp [upperDensity_def]

-- The whole plane fills every disk of positive radius, so its upper density is `1`.
example (x : EuclideanSpace ℝ (Fin 2)) : upperDensity Set.univ x = 1 := by
  rw [upperDensity_def]
  have h : (fun R : ℝ => volume (Set.univ ∩ ball x R) / volume (ball x R)) =ᶠ[atTop]
      fun _ => (1 : ENNReal) := by
    filter_upwards [eventually_gt_atTop 0] with R hR
    rw [Set.univ_inter, ENNReal.div_self (measure_ball_pos volume x hR).ne' measure_ball_lt_top.ne]
  rw [limsup_congr h, limsup_const]

-- The upper density about a point equals the upper density about the origin.
example (A : Set (EuclideanSpace ℝ (Fin 2))) (x : EuclideanSpace ℝ (Fin 2)) :
    upperDensity A x = upperDensity A 0 :=
  upperDensity_eq A x 0
