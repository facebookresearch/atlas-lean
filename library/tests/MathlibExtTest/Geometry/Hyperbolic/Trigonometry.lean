/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Hyperbolic.Trigonometry
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-!
# Tests for hyperbolic trigonometry
-/

open MathlibExt.Hyperbolic Real

namespace MathlibExt.Hyperbolic.Hyperboloid.Test

variable {n : ℕ}

-- The unit tangent at the base point towards the point with space coordinates `u` is the
-- purely spatial vector `(0, u / ‖u‖)` (a unit vector for `u ≠ 0`).
private theorem unitTangent_origin_ofSpace (u : EuclideanSpace ℝ (Fin n)) :
    unitTangent (origin n) (ofSpace u) = (0, ‖u‖⁻¹ • u) := by
  have hd : sinh (dist (origin n) (ofSpace u)) = ‖u‖ := by
    rw [sinh_dist_origin, coe_ofSpace]
  rw [unitTangent, hd, coe_ofSpace, coe_origin]
  ext
  · simp [lorentzForm_apply]
  · simp

-- Angles at the base point are the Euclidean angles between the space coordinates.
example {u v : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) (hv : v ≠ 0) :
    angle (ofSpace u) (origin n) (ofSpace v) = InnerProductGeometry.angle u v := by
  rw [angle, unitTangent_origin_ofSpace u, unitTangent_origin_ofSpace v,
    InnerProductGeometry.angle, lorentzForm_apply]
  congr 1
  simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real, mul_zero, sub_zero]
  field_simp

-- The hyperbolic Pythagorean theorem for a right angle at the base point: if the space
-- coordinates `u, v` are orthogonal, `cosh d(u, v) = √(1 + ‖u‖²) √(1 + ‖v‖²)`.
example {u v : EuclideanSpace ℝ (Fin n)} (huv : inner ℝ u v = 0) :
    cosh (dist (ofSpace u) (ofSpace v)) = √(1 + ‖u‖ ^ 2) * √(1 + ‖v‖ ^ 2) := by
  have hangle : angle (ofSpace u) (origin n) (ofSpace v) = π / 2 := by
    rw [angle, unitTangent_origin_ofSpace u, unitTangent_origin_ofSpace v, lorentzForm_apply]
    simp [inner_smul_left, inner_smul_right, huv]
  rw [cosh_dist_eq_mul_of_angle_eq_pi_div_two hangle, dist_comm,
    cosh_dist_origin, cosh_dist_origin, coe_ofSpace, coe_ofSpace]

-- The angles of a nondegenerate triangle are all in `(0, π)` and their sum is below `π`.
example {x y z : Hyperboloid n} (hxy : x ≠ y)
    (h : (z : Minkowski n) ∉ Submodule.span ℝ {(x : Minkowski n), (y : Minkowski n)}) :
    angle y x z < π ∧ 0 < angle y x z := by
  have hs := (sin_angle_pos hxy h).1
  have hsum := angle_add_angle_add_angle_lt_pi hxy h
  refine ⟨by linarith [show 0 ≤ angle x y z from Real.arccos_nonneg _,
    show 0 ≤ angle x z y from Real.arccos_nonneg _], ?_⟩
  exact lt_of_le_of_ne (Real.arccos_nonneg _) fun h0 => by rw [← h0, sin_zero] at hs; simp at hs

-- The comparison angle of curvature `-1` agrees with the actual angle; in particular it is
-- symmetric in the two other points.
example (x y z : Hyperboloid n) :
    AlexandrovGeometry.comparisonAngle (-1) y x z =
      AlexandrovGeometry.comparisonAngle (-1) y z x := by
  rw [comparisonAngle_eq_angle, comparisonAngle_eq_angle, angle_comm]

-- Degenerate angles: `π / 2` at a repeated vertex, `0` between a segment and itself.
example (x y : Hyperboloid n) (h : x ≠ y) : angle x x y = π / 2 ∧ angle x y x = 0 :=
  ⟨angle_self_left x y, angle_self_of_ne h⟩

-- The second law of cosines: in a triangle, the angles determine the sides.
example {x y z x' y' z' : Hyperboloid n} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (hxy' : x' ≠ y') (hyz' : y' ≠ z') (hxz' : x' ≠ z')
    (hα : sin (angle y x z) ≠ 0) (hβ : sin (angle x y z) ≠ 0)
    (h1 : angle y x z = angle y' x' z') (h2 : angle x y z = angle x' y' z')
    (h3 : angle x z y = angle x' z' y') : dist x y = dist x' y' := by
  have e := cosh_dist_eq_of_angles hxy hyz hxz hα hβ
  rw [h1, h2, h3, ← cosh_dist_eq_of_angles hxy' hyz' hxz' (h1 ▸ hα) (h2 ▸ hβ)] at e
  have := Real.cosh_le_cosh.mp e.le
  have := Real.cosh_le_cosh.mp e.ge
  rw [abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg] at *
  linarith

-- The right-triangle identities need only pairwise distinct vertices and the right angle at `z`.
example {x y z : Hyperboloid n} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (hγ : angle x z y = π / 2) :
    Real.cosh (dist x y) = Real.cot (angle y x z) * Real.cot (angle x y z) :=
  Hyperboloid.cosh_dist_eq_cot_mul_cot_of_angle_eq_pi_div_two hxy hyz hxz hγ

-- The leg identity needs only the right angle.
example {x y z : Hyperboloid n} (hγ : angle x z y = π / 2) :
    Real.sinh (dist y z) = Real.sinh (dist x y) * Real.sin (angle y x z) :=
  (Hyperboloid.sinh_dist_eq_of_angle_eq_pi_div_two hγ).1

end MathlibExt.Hyperbolic.Hyperboloid.Test
