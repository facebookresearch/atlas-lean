/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Geometry.LineProjection

/-!
# Tests for the orthogonal line projection of a path

For a unit vector `u` of `ℝ^d`, the projection in direction `u` of the path `t ↦ t • u` on
`[0, 1]` is the same path. In the plane, the projection, in the direction of the first basis vector
`e₀`, of the path `t ↦ t • e₁` on `[0, 1]` is the zero path.
-/

namespace MathlibExtTest.Geometry.LineProjection

open scoped InnerProductSpace
open MathlibExt.Geometry.LineProjection

/-- The path `t ↦ t • v` on `[0, 1]`. -/
private noncomputable def ray {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    C(Set.Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin d)) :=
  ⟨fun t => (t : ℝ) • v, by fun_prop⟩

/-- For a unit vector `u`, the projection in direction `u` of the path `t ↦ t • u` sends every `t`
to `t • u`. -/
theorem lineProjection_ray_self {d : ℕ} {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1)
    (t : Set.Icc (0 : ℝ) 1) : lineProjection u (ray u) t = (t : ℝ) • u := by
  rw [lineProjection_apply]
  change ⟪u, (t : ℝ) • u⟫_ℝ • u = (t : ℝ) • u
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hu]
  simp

/-- In the plane, the projection in the direction of the first basis vector of the path
`t ↦ t • e₁` along the second basis vector sends every `t` to `0`. -/
theorem lineProjection_ray_orthogonal (t : Set.Icc (0 : ℝ) 1) :
    lineProjection (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2))
      (ray (EuclideanSpace.single 1 1)) t = 0 := by
  rw [lineProjection_apply]
  change ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
    (t : ℝ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)⟫_ℝ • _ = (0 : EuclideanSpace ℝ (Fin 2))
  simp [EuclideanSpace.inner_single_left]

end MathlibExtTest.Geometry.LineProjection
