/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Manifold.Instances.SphereStereographicDist

/-!
# Tests for distances under stereographic projection
-/

@[expose] public section

open Metric
open scoped RealInnerProductSpace

namespace MathlibExtTest.Geometry.Manifold.Instances.SphereStereographicDist

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {v : E} (hv : ‖v‖ = 1)
include hv

-- The origin of the hyperplane goes to the antipode `-v`, at distance `2` from the pole.
example : ‖(stereoInvFun hv 0 : E) - v‖ = 2 := by
  have h := norm_stereoInvFun_sub_pole_sq hv 0
  rw [norm_zero] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).1 (h.trans (by norm_num))

-- The inverse projection does not increase distances, and it is continuous.
example (u w : (ℝ ∙ v)ᗮ) :
    dist ((stereographic hv).symm u) ((stereographic hv).symm w) ≤ dist u w := by
  simpa using (lipschitzWith_stereographic_symm hv).dist_le_mul u w

example : Continuous (stereographic hv).symm :=
  (lipschitzWith_stereographic_symm hv).continuous

-- Projection and inverse projection give the same distance formula, read in the two directions.
example {x y : sphere (0 : E) 1} (hx : (x : E) ≠ v) (hy : (y : E) ≠ v) :
    dist (stereographic hv x) (stereographic hv y) =
      2 * dist x y / √((1 - ⟪v, (x : E)⟫) * (1 - ⟪v, (y : E)⟫)) :=
  dist_stereographic hv hx hy

-- A point of the equator `⟪v, x⟫ = 0` projects to the sphere of radius `2`.
example {x : sphere (0 : E) 1} (hx : (x : E) ≠ v) (h0 : ⟪v, (x : E)⟫ = 0) :
    ‖stereographic hv x‖ = 2 := by
  have h := norm_stereographic_sq hv hx
  rw [h0] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).1 (h.trans (by norm_num))

end MathlibExtTest.Geometry.Manifold.Instances.SphereStereographicDist
