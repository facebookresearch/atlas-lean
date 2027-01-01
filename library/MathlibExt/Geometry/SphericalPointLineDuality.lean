/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Euclidean.Sphere.OrthRadius
public import MathlibExt.Geometry.Manifold.Riemannian.SphereGreatCircles

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Point–line duality on the sphere

The affine plane is tangent to the unit sphere with center zero. For a point of the plane,
its dual is the great circle perpendicular to its radius direction. For a line of the plane,
its dual is the intersection of the unit sphere with the orthogonal complement of the linear
span of the line's points. This is a pair of antipodal points, not a choice of one normal.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Geometry.SphericalPointLineDuality

open scoped RealInnerProductSpace

local notation "Space" => EuclideanSpace ℝ (Fin 3)
local notation "Sphere" => Metric.sphere (0 : Space) 1
local notation "unitSphere" => (⟨0, 1⟩ : EuclideanGeometry.Sphere Space)

/-- An affine line in the tangent plane at the unit point `n`. It is a nonempty affine subspace
of direction dimension one contained in Mathlib's `orthRadius` plane at `n`. No direction is
excluded, and the line need not pass through `n`.

Source: E. Ackerman, K. Buchin, C. Knauer, R. Pinchasi, and G. Rote, *There Are Not Too Many
Magic Configurations*, Discrete & Computational Geometry 39 (2008), 3–16, §1, p. 5 and Fig. 2,
<https://doi.org/10.1007/s00454-007-9023-0>. -/
def TangentPlaneLine (n : Sphere) :=
  {L : AffineSubspace ℝ Space // L ≤ (unitSphere).orthRadius n.val ∧ (L : Set Space).Nonempty ∧
     Module.finrank ℝ L.direction = 1}

/-- The great circle dual to a point `p` of the tangent plane is cut out by the plane through
zero perpendicular to the radius direction `p`.

Source: Ackerman, Buchin, Knauer, Pinchasi, and Rote, *There Are Not Too Many Magic
Configurations*, §1, Fig. 2(a), p. 5, <https://doi.org/10.1007/s00454-007-9023-0>. -/
def pointDual {n : Sphere} (p : (unitSphere).orthRadius n.val) : Set Space :=
  SphereGreatCircles.greatCircleSet 1 (SphereGreatCircles.tangentSubspace p.val)

/-- The dual of an affine line in the tangent plane is the unit sphere intersected with the
orthogonal complement of the linear span of the line's points. This intersection keeps both
unit normals.

Source: Ackerman, Buchin, Knauer, Pinchasi, and Rote, *There Are Not Too Many Magic
Configurations*, §1, Fig. 2(b), p. 5, <https://doi.org/10.1007/s00454-007-9023-0>. -/
def lineDual {n : Sphere} (L : TangentPlaneLine n) : Set Space :=
  Metric.sphere (0 : Space) 1 ∩ ↑(Submodule.span ℝ (L.val : Set Space))ᗮ

private theorem inner_eq_one_of_mem_tangentPlane {n : Sphere} {p : Space}
    (hp : p ∈ (unitSphere).orthRadius n.val) : ⟪n.val, p⟫ = 1 := by
  have hn : ‖n.val‖ = 1 := mem_sphere_zero_iff_norm.mp n.property
  have hsub := EuclideanGeometry.Sphere.mem_orthRadius_iff_inner_right.mp hp
  change ⟪n.val - (0 : Space), p - n.val⟫ = 0 at hsub
  rw [sub_zero, inner_sub_right, real_inner_self_eq_norm_sq, hn, one_pow] at hsub
  exact sub_eq_zero.mp hsub

/-- The plane defining the dual great circle of a tangent-plane point has dimension two.

Source: derived here from the tangent-plane equation and the dimension formula for an
orthogonal complement. -/
theorem finrank_pointDualPlane {n : Sphere} (p : (unitSphere).orthRadius n.val) :
    Module.finrank ℝ (SphereGreatCircles.tangentSubspace p.val) = 2 := by
  have hp : p.val ≠ 0 := by
    intro hz
    simpa [hz] using inner_eq_one_of_mem_tangentPlane p.property
  apply Submodule.finrank_add_finrank_orthogonal'
  rw [finrank_span_singleton hp, finrank_euclideanSpace_fin]

private theorem span_line_eq {n : Sphere} (L : TangentPlaneLine n) {p : Space} (hp : p ∈ L.val) :
    Submodule.span ℝ (L.val : Set Space) = L.val.direction ⊔ ℝ ∙ p := by
  apply le_antisymm
  · rw [Submodule.span_le]
    intro q hq
    change q ∈ L.val.direction ⊔ ℝ ∙ p
    have hv : q - p ∈ L.val.direction := AffineSubspace.vsub_mem_direction hq hp
    have hv' : q - p ∈ L.val.direction ⊔ ℝ ∙ p := Submodule.mem_sup_left hv
    have hp' : p ∈ L.val.direction ⊔ ℝ ∙ p :=
      Submodule.mem_sup_right (Submodule.mem_span_singleton_self p)
    have hq' := (L.val.direction ⊔ ℝ ∙ p).add_mem hv' hp'
    simpa only [sub_add_cancel] using hq'
  · refine sup_le ?_ (Submodule.span_le.mpr ?_)
    · intro v hv
      have hmem : v + p ∈ L.val := AffineSubspace.vadd_mem_of_mem_direction hv hp
      have hdiff := (Submodule.span ℝ (L.val : Set Space)).sub_mem
        (Submodule.subset_span hmem) (Submodule.subset_span hp)
      simpa only [add_sub_cancel_right] using hdiff
    · exact Set.singleton_subset_iff.mpr (Submodule.subset_span hp)

private theorem finrank_line_span {n : Sphere} (L : TangentPlaneLine n) :
    Module.finrank ℝ (Submodule.span ℝ (L.val : Set Space)) = 2 := by
  obtain ⟨p, hp⟩ := L.property.2.1
  have hpdir : p ∉ L.val.direction := by
    intro h
    have hd : L.val.direction ≤ SphereGreatCircles.tangentSubspace n.val := by
      have hd' := AffineSubspace.direction_le L.property.1
      rw [EuclideanGeometry.Sphere.direction_orthRadius] at hd'
      change L.val.direction ≤ (ℝ ∙ (n.val - (0 : Space)))ᗮ at hd'
      rw [sub_zero] at hd'
      exact hd'
    have hz := Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hd h)
    have hone := inner_eq_one_of_mem_tangentPlane (L.property.1 hp)
    rw [hz] at hone
    exact zero_ne_one hone
  rw [span_line_eq L hp, Submodule.finrank_sup_span_singleton hpdir, L.property.2.2]

/-- The dual of a tangent-plane line consists of exactly two antipodal unit vectors. The
choice of `u` only orders the pair, and `u ≠ -u` ensures the two points are distinct.

Source: the dual pair is described in Ackerman, Buchin, Knauer, Pinchasi, and Rote,
*There Are Not Too Many Magic Configurations*, §1, Fig. 2(b), p. 5. The dimension and
normalization argument is derived here. -/
theorem lineDual_eq_pair {n : Sphere} (L : TangentPlaneLine n) :
    ∃ u : Space, ‖u‖ = 1 ∧ u ≠ -u ∧ lineDual L = {u, -u} := by
  let K := (Submodule.span ℝ (L.val : Set Space))ᗮ
  have hK : Module.finrank ℝ K = 1 :=
    Submodule.finrank_add_finrank_orthogonal' (by rw [finrank_line_span L,
      finrank_euclideanSpace_fin])
  have hKne : K ≠ ⊥ := by
    intro h
    have hK' : Module.finrank ℝ (⊥ : Submodule ℝ Space) = 1 := h ▸ hK
    exact Nat.zero_ne_one (by simpa only [finrank_bot] using hK')
  obtain ⟨w, hwK, hw⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKne
  let u := ‖w‖⁻¹ • w
  have huK : u ∈ K := K.smul_mem _ hwK
  have hwu : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hun : ‖u‖ = 1 := by
    rw [show u = ‖w‖⁻¹ • w from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hwu), inv_mul_cancel₀ (ne_of_gt hwu)]
  have hu : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hun]; exact one_ne_zero)
  have hs : K = ℝ ∙ u := eq_span_singleton_of_mem_of_finrank_eq_one hK huK hu
  refine ⟨u, hun, ?_, ?_⟩
  · intro h
    have hz : (2 : ℝ) • u = 0 := by
      rw [two_smul]
      exact (eq_neg_iff_add_eq_zero.mp h)
    exact hu ((smul_eq_zero.mp hz).resolve_left two_ne_zero)
  · ext x
    change x ∈ Metric.sphere (0 : Space) 1 ∩ (K : Set Space) ↔ x ∈ ({u, -u} : Set Space)
    simp only [Set.mem_inter_iff, mem_sphere_zero_iff_norm,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hx, hxK⟩
      change x ∈ K at hxK
      rw [hs, Submodule.mem_span_singleton] at hxK
      obtain ⟨a, rfl⟩ := hxK
      have ha : |a| = 1 := by simpa [norm_smul, hun, Real.norm_eq_abs] using hx
      rcases (abs_eq (zero_le_one : (0 : ℝ) ≤ 1)).mp ha with rfl | rfl
      · left; simp
      · right; simp
    · rintro (rfl | rfl)
      · exact ⟨hun, huK⟩
      · exact ⟨by simpa only [norm_neg] using hun, K.neg_mem huK⟩

end MathlibExt.Geometry.SphericalPointLineDuality
