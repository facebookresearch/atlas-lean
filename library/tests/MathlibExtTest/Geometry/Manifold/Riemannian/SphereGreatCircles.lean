/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Manifold.Riemannian.SphereGreatCircles

/-!
# Tests for great circles of a round sphere
-/

@[expose] public section

open MathlibExt.Geometry.SphereGreatCircles
open scoped ContDiff RealInnerProductSpace

namespace MathlibExtTest.Geometry.Manifold.Riemannian.SphereGreatCircles

-- The two standard basis vectors of `ℝ³` are orthogonal unit vectors.
theorem norm_single (i : Fin 3) : ‖(EuclideanSpace.single i (1 : ℝ))‖ = 1 := by
  simp

theorem inner_single : ⟪EuclideanSpace.single (0 : Fin 3) (1 : ℝ),
    EuclideanSpace.single 1 (1 : ℝ)⟫ = 0 := by
  simp [EuclideanSpace.inner_single_left]

-- The unit-speed equator of the unit sphere in `ℝ³` stays on the sphere, has radial
-- acceleration, constant speed `1`, and period `2 π`.
example (t : ℝ) :
    greatCircleCurve (EuclideanSpace.single (0 : Fin 3) 1) (EuclideanSpace.single 1 1) 1 t ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  greatCircleCurve_mem_sphere one_pos (norm_single 0) (norm_single 1) inner_single 1 t

example : HasRadialAcceleration
    (greatCircleCurve (EuclideanSpace.single (0 : Fin 3) 1) (EuclideanSpace.single 1 1) 1) :=
  hasRadialAcceleration_greatCircleCurve _ _ 1

example (t : ℝ) : ‖deriv (fun s ↦ greatCircleCurve (EuclideanSpace.single (0 : Fin 3) 1)
    (EuclideanSpace.single 1 1) 1 s) t‖ = 1 := by
  rw [greatCircleCurve_speed one_pos (norm_single 0) (norm_single 1) inner_single 1 t]
  norm_num

example : Function.Periodic (greatCircleCurve (EuclideanSpace.single (0 : Fin 3) 1)
    (EuclideanSpace.single 1 1) 1) (2 * Real.pi) := by
  simpa using greatCircleCurve_periodic (EuclideanSpace.single (0 : Fin 3) 1)
    (EuclideanSpace.single 1 1) one_ne_zero

-- Its image is the great circle cut out by the plane of the first two coordinates.
example : Set.range (greatCircleCurve (EuclideanSpace.single (0 : Fin 3) 1)
    (EuclideanSpace.single 1 1) 1) =
    greatCircleSet 1 (Submodule.span ℝ {EuclideanSpace.single (0 : Fin 3) 1,
      EuclideanSpace.single 1 1}) :=
  range_greatCircleCurve one_pos (norm_single 0) (norm_single 1) inner_single one_ne_zero

-- The classification: a `C²` curve on the unit sphere with radial acceleration and nonzero
-- initial velocity is a great-circle curve.
example (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (hγ : ContDiff ℝ 2 γ)
    (hmem : ∀ t, γ t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hacc : HasRadialAcceleration γ) (hv : deriv γ 0 ≠ 0) :
    ∃ a w, a = ‖deriv γ 0‖ / 1 ∧ w = (1 / ‖deriv γ 0‖) • deriv γ 0 ∧ 0 < a ∧ ‖w‖ = 1 ∧
      ⟪γ 0, w⟫ = 0 ∧ ∀ t, γ t = greatCircleCurve (γ 0) w a t :=
  eq_greatCircleCurve one_pos γ hγ hmem hacc hv

-- The explicit great-circle curve through a point with a given tangent vector has the right
-- initial data.
example (p v : EuclideanSpace ℝ (Fin 3)) (hp : p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hv : v ∈ tangentSubspace p) (hvn : v ≠ 0) :
    greatCircleCurve p ((1 / ‖v‖) • v) (‖v‖ / 1) 0 = p ∧
      deriv (fun t ↦ greatCircleCurve p ((1 / ‖v‖) • v) (‖v‖ / 1) t) 0 = v :=
  ⟨(greatCircleCurve_spec one_pos hp hv hvn rfl rfl).1,
    (greatCircleCurve_spec one_pos hp hv hvn rfl rfl).2.1⟩

-- A constant curve has radial acceleration, and the classification does not apply to it.
example (x : EuclideanSpace ℝ (Fin 3)) : HasRadialAcceleration (fun _ ↦ x) := by
  intro t
  simp

end MathlibExtTest.Geometry.Manifold.Riemannian.SphereGreatCircles
