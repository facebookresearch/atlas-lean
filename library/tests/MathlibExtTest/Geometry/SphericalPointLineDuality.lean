/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SphericalPointLineDuality
import Mathlib.Tactic.NormNum

open MathlibExt.Geometry MathlibExt.Geometry.SphericalPointLineDuality
open scoped RealInnerProductSpace

noncomputable section

namespace SphericalPointLineDualityTest

local notation "Space" => EuclideanSpace ℝ (Fin 3)
local notation "unitSphere" => (⟨0, 1⟩ : EuclideanGeometry.Sphere Space)

private def axis (i : Fin 3) : Space := EuclideanSpace.single i (1 : ℝ)

private theorem norm_axis (i : Fin 3) : ‖axis i‖ = 1 := by
  simp [axis, PiLp.norm_single]

private def n : Metric.sphere (0 : Space) 1 :=
  ⟨axis 0, mem_sphere_zero_iff_norm.mpr (norm_axis 0)⟩

private def contact : (unitSphere).orthRadius n.val :=
  ⟨axis 0, EuclideanGeometry.Sphere.self_mem_orthRadius unitSphere (axis 0)⟩

private theorem axis_one_tangent : axis 1 ∈ SphereGreatCircles.tangentSubspace (axis 0) := by
  rw [SphereGreatCircles.tangentSubspace,
      Submodule.mem_orthogonal_singleton_iff_inner_right]
  norm_num [axis, EuclideanSpace.inner_single_left, PiLp.single_apply]

-- The normal at the contact point cuts out the equator, not the whole sphere.
example : axis 1 ∈ pointDual contact :=
  ⟨mem_sphere_zero_iff_norm.mpr (norm_axis 1), axis_one_tangent⟩

example : axis 0 ∉ pointDual contact := by
  intro h
  change axis 0 ∈ Metric.sphere (0 : Space) 1 ∩
    (SphereGreatCircles.tangentSubspace (axis 0) : Set Space) at h
  have hz : ⟪axis 0, axis 0⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp h.2
  exact (one_ne_zero : (1 : ℝ) ≠ 0)
    (by simpa only [real_inner_self_eq_norm_sq, norm_axis, one_pow] using hz)

private def coordinateLine : TangentPlaneLine n := by
  let D : Submodule ℝ Space := ℝ ∙ axis 1
  refine ⟨AffineSubspace.mk' (axis 0) D, ?_, AffineSubspace.mk'_nonempty _ _, ?_⟩
  · change AffineSubspace.mk' (axis 0) D ≤ (unitSphere).orthRadius (axis 0)
    rw [EuclideanGeometry.Sphere.orthRadius]
    change AffineSubspace.mk' (axis 0) D ≤
      AffineSubspace.mk' (axis 0) (ℝ ∙ (axis 0 - (0 : Space)))ᗮ
    rw [sub_zero, AffineSubspace.mk'_le_mk'_iff]
    exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr axis_one_tangent)
  · rw [AffineSubspace.direction_mk']
    exact finrank_span_singleton (norm_ne_zero_iff.mp (by rw [norm_axis]; exact one_ne_zero))

-- A line through the contact point in direction e₁ has e₂ as one of its two normals.
private theorem axis_two_mem_lineDual : axis 2 ∈ lineDual coordinateLine := by
  refine ⟨mem_sphere_zero_iff_norm.mpr (norm_axis 2), ?_⟩
  change axis 2 ∈ (Submodule.span ℝ (coordinateLine.val : Set Space))ᗮ
  apply (Submodule.mem_orthogonal' _ _).mpr
  intro q hq
  have hle : Submodule.span ℝ (coordinateLine.val : Set Space) ≤
      SphereGreatCircles.tangentSubspace (axis 2) := by
    rw [Submodule.span_le]
    intro s hs
    change s ∈ AffineSubspace.mk' (axis 0) (ℝ ∙ axis 1) at hs
    have hd : s - axis 0 ∈ ℝ ∙ axis 1 := AffineSubspace.mem_mk'.mp hs
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hd
    have hs' : s = a • axis 1 + axis 0 := by rw [ha, sub_add_cancel]
    change s ∈ SphereGreatCircles.tangentSubspace (axis 2)
    rw [SphereGreatCircles.tangentSubspace,
      Submodule.mem_orthogonal_singleton_iff_inner_right, hs', inner_add_right, real_inner_smul_right]
    norm_num [axis, EuclideanSpace.inner_single_left, PiLp.single_apply]
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hle hq)

example : lineDual coordinateLine = {axis 2, -axis 2} := by
  obtain ⟨v, _, _, h⟩ := lineDual_eq_pair coordinateLine
  have hv := axis_two_mem_lineDual
  rw [h] at hv
  rcases (show axis 2 = v ∨ axis 2 = -v from by simpa only [Set.mem_insert_iff,
    Set.mem_singleton_iff] using hv) with e | e
  · simpa only [e] using h
  · rw [h, e, neg_neg, Set.pair_comm]

end SphericalPointLineDualityTest
