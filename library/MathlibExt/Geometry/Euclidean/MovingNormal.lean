/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Manifold.Riemannian.SphereGreatCircles
public import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Orthogonal

/-!
# Common orthogonals of a moving plane

A regular curve on the unit sphere gives the normal of a plane through the origin. The
velocity of the normal cuts out a further subspace of that plane.
-/

@[expose] public section

open scoped ContDiff RealInnerProductSpace
open MathlibExt.Geometry.SphereGreatCircles

namespace MovingNormal

local notation "V" => EuclideanSpace ℝ (Fin 3)

/-- A smooth unit normal with nowhere vanishing derivative on a nonempty open interval.
Only the restriction of `normal` to `J` matters: by `Set.EqOn.deriv` two extensions agreeing
on the open interval have the same derivative there. -/
structure Motion where
  /-- Parameter interval. -/
  J : Set ℝ
  /-- Each parameter is an interior point. -/
  openJ : IsOpen J
  /-- The domain contains every point between any two of its points. -/
  interval : Set.OrdConnected J
  /-- The interval contains at least one parameter. -/
  inhabited : J.Nonempty
  /-- The normal in Euclidean three-space, with arbitrary values outside `J`. -/
  normal : ℝ → V
  /-- The normal is smooth on the interval. -/
  smooth : ContDiffOn ℝ ∞ normal J
  /-- The normal has unit length. -/
  unit : ∀ t ∈ J, ‖normal t‖ = 1
  /-- The normal has nonzero velocity. -/
  moving : ∀ t ∈ J, deriv normal t ≠ 0

/-- The plane perpendicular to `n.normal t` through the origin. This is the tangent
subspace `MathlibExt.Geometry.SphereGreatCircles.tangentSubspace` at that unit vector. -/
noncomputable def plane (n : Motion) (t : n.J) : Submodule ℝ V :=
  tangentSubspace (n := 2) (n.normal t)

/-- **The common orthogonal subspace of a moving plane.** Let a smooth unit normal in
Euclidean three-space have nonzero derivative throughout a nonempty open interval. At each
parameter `t` in the interval, `common n t` consists of the vectors perpendicular to both
`n.normal t` and its derivative.

Source: [J. W. Robbin and D. A. Salamon, *Introduction to Differential Geometry*, ETH Zürich
lecture notes, 12 January 2011 (§4.5, Exercise 4.63, equations (4.50)–(4.51),
p. 204)][robbinSalamon2011geometry] (not read; unverified). -/
noncomputable def common (n : Motion) (t : n.J) : Submodule ℝ V :=
  plane n t ⊓ LinearMap.ker (innerSL ℝ (deriv n.normal t)).toLinearMap

/-- For a smooth unit normal with nonzero derivative on a nonempty open interval, a vector
belongs to `plane n t` exactly when its dot product with the normal at `t` vanishes. It
belongs to `common n t` if and only if it also has zero dot product with the derivative.
At every `t` in the interval, the derivative itself belongs to the plane but not to `common`.

The membership tests specialize `Submodule.mem_orthogonal_singleton_iff_inner_left`,
`Submodule.mem_inf`, `LinearMap.mem_ker` and `inner_eq_zero_symm`. The derivative statements
use `Set.EqOn.deriv`, `HasDerivAt.norm_sq` and `inner_self_eq_zero`. -/
lemma tests (n : Motion) (t : n.J) :
    (∀ v, v ∈ plane n t ↔ ⟪v, n.normal t⟫ = 0) ∧
    (∀ v, v ∈ common n t ↔ v ∈ plane n t ∧ ⟪v, deriv n.normal t⟫ = 0) ∧
    deriv n.normal t ∈ plane n t ∧ deriv n.normal t ∉ common n t := by
  have hc (v : V) : v ∈ common n t ↔ v ∈ plane n t ∧ ⟪v, deriv n.normal t⟫ = 0 := by
    change (v ∈ plane n t ∧ ⟪deriv n.normal t, v⟫ = 0) ↔ _
    exact and_congr_right' inner_eq_zero_symm
  refine ⟨fun _ => Submodule.mem_orthogonal_singleton_iff_inner_left, hc, ?_, ?_⟩
  · have hd := (n.smooth.differentiableOn (by simp)).differentiableAt (n.openJ.mem_nhds t.2)
    have h : n.J.EqOn (fun s => ‖n.normal s‖ ^ 2) (fun _ => (1 : ℝ)) := by
      intro s hs
      simp only [n.unit s hs, one_pow]
    have he := h.deriv n.openJ t.2
    rw [hd.hasDerivAt.norm_sq.deriv, deriv_const] at he
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      ((mul_eq_zero_iff_left two_ne_zero).mp he)
  · intro h
    exact n.moving t t.2 (inner_self_eq_zero.mp ((hc _).mp h).2)

end MovingNormal
