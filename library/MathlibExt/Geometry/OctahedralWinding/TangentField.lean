/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.OctahedralWinding.RadialExtension
import Mathlib.Tactic

/-!
# The field induced by a constant vector

For a smooth embedding of the unit two-sphere into Euclidean three-space,
apply the differential of its radial extension to the fixed north vector.
The immersion condition ensures that the field on the image vanishes
exactly at the images of north and south. To differentiate a smooth
extension of the field at a pole along the surface, subtract a multiple
of the radial vector first. The term involving second derivatives of the
radial extension then vanishes.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace MathlibExt.Geometry.OctahedralWinding

open scoped Manifold
open InscribedRegularOctahedronWanted

local notation "Space3" => EuclideanSpace ℝ (Fin 3)

variable {f : Sphere2 → Space3} {T : Coord 3 → Coord 3}

/-- The radial derivative of a smooth sphere embedding annihilates
the fixed north vector exactly at the two poles. -/
public theorem tangent_zero (hf : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f)
    (s : Sphere2) : fderiv ℝ (radial f) s north = 0 ↔ s = north ∨ s = -north := by
  constructor
  · intro h
    have hv := radial_kernel hf s north h
    have hn := congrArg norm hv
    rw [norm_smul, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs] at hn
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hn.symm with he | he
    · rw [he, one_smul] at hv
      exact .inl (Subtype.ext hv.symm)
    · rw [he, neg_smul, one_smul] at hv
      exact .inr (Subtype.ext (by rw [coe_neg_sphere, hv, neg_neg]))
  · rintro (rfl | rfl)
    · exact radial_self hf north
    · simpa using radial_self hf (-north)

private lemma projected_derivative (hf : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f)
    (s : Sphere2) (v : Space3) :
    fderiv ℝ (radial f) s (fderiv ℝ project s v) = fderiv ℝ (radial f) s v := by
  simpa [radial_self hf] using congrArg (fderiv ℝ (radial f) s) (project_split s v)

/-- Suppose a smooth field agrees along a smooth sphere embedding with
the radial derivative applied to the north vector. At a unit point `s`
with `north = c • s`, the derivative of the field acts by `-c` on every
vector in the range of the radial derivative at `s`. -/
public theorem tangent_derivative (hf : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f)
    (hT : ContDiff ℝ ∞ T)
    (ht : ∀ s : Sphere2, T (coords (f s)) = fderiv ℝ (radial f) s north)
    (s : Sphere2) {c : ℝ} (hc : (north : Space3) = c • (s : Space3)) (v : Space3) :
    fderiv ℝ T (coords (f s)) (fderiv ℝ (radial f) s v) =
      (-c) • fderiv ℝ (radial f) s v := by
  let A (x : Space3) := fderiv ℝ (radial f) (project x)
  have hs := ne_zero_of_mem_unit_sphere s
  have hP := project_smooth hs
  have hp : project s = s := by simp [project]
  have hA : ContDiffAt ℝ ∞ A s := by
    apply ContDiffAt.comp (g := fderiv ℝ (radial f)) (f := project) _ _ hP
    rw [hp]
    exact (radial_smooth hf hs).fderiv_right (by simp)
  have h : T ∘ radial f = fun x => A x ((north : Space3) - (c • project) x) := by
    funext x
    change T (coords (f (direction x))) = _
    rw [ht, Pi.smul_apply, map_sub, map_smul]
    have h0 : A x (project x) = 0 := radial_self hf (direction x)
    rw [h0, smul_zero, sub_zero]
    rfl
  have ha := (hA.differentiableAt (by simp)).hasFDerivAt
  have hb := ((hP.differentiableAt (by simp)).hasFDerivAt.const_smul c).const_sub
    (north : Space3)
  have hd := (ha.clm_apply hb).fderiv
  have hx : (c • project) (s : Space3) = (north : Space3) := by rw [Pi.smul_apply, hp, ← hc]
  rw [← h, fderiv_comp _ (hT.differentiable (by simp) _)
    ((radial_smooth hf hs).differentiableAt (by simp)), hx, sub_self, map_zero, add_zero] at hd
  have hr : radial f s = coords (f s) := by simp [radial]
  have he : A s = fderiv ℝ (radial f) s := by simp [A, hp]
  rw [hr, he] at hd
  simpa [projected_derivative hf] using congrArg
    (fun L : Space3 →L[ℝ] Coord 3 => L v) hd

end MathlibExt.Geometry.OctahedralWinding
