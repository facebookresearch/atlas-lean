/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Euclidean.CoaxalCircles
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Tests for the coaxal circles criterion -/

open EuclideanGeometry EuclideanGeometry.Sphere

namespace CoaxalCirclesTests

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private noncomputable def circle (a r : ℝ) : Sphere Plane := ⟨EuclideanSpace.single 0 a, r⟩

private theorem center_ne {a b r s : ℝ} (h : a ≠ b) :
    (circle a r).center ≠ (circle b s).center := by
  intro he
  exact h (by simpa [circle, EuclideanSpace.single] using congrArg (fun x : Plane ↦ x 0) he)

-- The centers stay collinear, but only one radius makes all three circles tangent at the origin.
example (r : ℝ) (hr : 0 < r) :
    (radicalAxis (circle 1 1) (circle 2 2) = radicalAxis (circle 1 1) (circle 3 r) ∧
     radicalAxis (circle 1 1) (circle 3 r) = radicalAxis (circle 2 2) (circle 3 r)) ↔ r = 3 := by
  constructor
  · intro haxes
    have hp : (0 : Plane) ∈ radicalAxis (circle 1 1) (circle 2 2) := by
      rw [mem_radicalAxis_iff (center_ne (by norm_num))]
      norm_num [circle, power, EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs]
    rw [haxes.1, mem_radicalAxis_iff (center_ne (by norm_num))] at hp
    norm_num [circle, power, EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs] at hp
    nlinarith
  · rintro rfl
    have h := coaxal_circles_criterion (s := circle 1 1) (t := circle 2 2) (u := circle 3 3)
      finrank_euclideanSpace_fin (center_ne (by norm_num)) (center_ne (by norm_num))
      (center_ne (by norm_num)) (by norm_num [circle]) (by norm_num [circle]) hr
    apply (h.1.out 3 1).mp
    refine ⟨1, -2, 1, Or.inl one_ne_zero, by norm_num, fun x ↦ ?_⟩
    simp only [circle, power, dist_eq_norm, norm_sub_sq_real, EuclideanSpace.inner_single_right]
    norm_num [EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs]
    ring

end CoaxalCirclesTests
