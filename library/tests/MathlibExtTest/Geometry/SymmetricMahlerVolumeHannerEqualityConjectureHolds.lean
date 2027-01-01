/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SymmetricMahlerVolumeHannerEqualityConjectureHolds
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Tests for the equality cases of the symmetric Mahler inequality

Both directions of
`MathlibExt.Geometry.SymmetricMahlerVolumeWanted.hannerEqualityConjecture_holds` are used: the
volume product is computed for a cube, a cross-polytope and a prism over an octahedron, the unit
disc is shown not to be a Hanner polytope, and the polar of a Hanner polytope is shown to be one.
-/


open MeasureTheory MetaMathlibExt
open scoped ENNReal RealInnerProductSpace

namespace MathlibExtTest.Geometry.SymmetricMahlerVolumeHannerEqualityConjectureHolds

open MathlibExt.Geometry.SymmetricMahlerVolumeWanted

/-- A Hanner polytope satisfies the hypotheses of the theorem, so its volume product is `4ⁿ/n!`. -/
private theorem volumeProduct_eq {n : ℕ} {K : Set (AmbientSpace n)} (hK : IsHannerPolytope K) :
    (n.factorial : ℝ≥0∞) * volume K * volume (polarSet K) = 4 ^ n :=
  (hannerEqualityConjecture_holds n hK.dimension_pos K hK.convex hK.isCompact hK.zero_mem_interior
    (isOriginSymmetric_iff_neg_eq.2 hK.neg_eq_self)).2 hK

/-- The cube `[-1, 1]³`. -/
example : (6 : ℝ≥0∞) * volume (ConvexCovering.coordinateCube 3) *
    volume (polarSet (ConvexCovering.coordinateCube 3)) = 64 := by
  have h := volumeProduct_eq (hannerCube_isHannerPolytope 2)
  rw [hannerCube_eq_coordinateCube] at h
  norm_num [Nat.factorial] at h
  exact h

/-- The four-dimensional cross-polytope. -/
example : (24 : ℝ≥0∞) * volume (hannerCrossPolytope 3) *
    volume (polarSet (hannerCrossPolytope 3)) = 256 := by
  have h := volumeProduct_eq (hannerCrossPolytope_isHannerPolytope 3)
  norm_num [Nat.factorial] at h
  exact h

/-- The prism over the octahedron has normalized volume product `256`. -/
example : (24 : ℝ≥0∞) * volume (hannerInfinitySum (hannerCrossPolytope 2) hannerUnitSegment) *
    volume (polarSet (hannerInfinitySum (hannerCrossPolytope 2) hannerUnitSegment)) = 256 := by
  have h := volumeProduct_eq (.infinitySum (by norm_num) (by norm_num)
    (hannerCrossPolytope_isHannerPolytope 2) .unitSegment)
  norm_num [Nat.factorial] at h
  exact h

/-- The unit disc is not a Hanner polytope, since its normalized volume product `2π²` is not
`16`. -/
example : ¬ IsHannerPolytope (Metric.closedBall (0 : AmbientSpace 2) 1) := by
  intro hK
  have h := volumeProduct_eq hK
  rw [polarSet_closedUnitBall, EuclideanSpace.volume_closedBall_fin_two] at h
  have h' := congrArg ENNReal.toReal h
  simp only [Nat.factorial, ENNReal.toReal_mul, ENNReal.toReal_pow] at h'
  norm_num [NNReal.coe_real_pi] at h'
  rw [ENNReal.toReal_ofReal Real.pi_pos.le] at h'
  nlinarith [Real.pi_gt_three]

/-- The bipolar theorem for closed convex sets containing the origin. -/
private theorem polarSet_polarSet {n : ℕ} {K : Set (AmbientSpace n)} (hK : Convex ℝ K)
    (hc : IsClosed K) (h0 : 0 ∈ K) : polarSet (polarSet K) = K := by
  refine Set.Subset.antisymm (fun x hx => ?_) fun x hx y hy => ?_
  · by_contra hxK
    obtain ⟨f, u, hf, hu⟩ := geometric_hahn_banach_closed_point hK hc hxK
    have hu0 : 0 < u := by simpa using hf 0 h0
    set z := (InnerProductSpace.toDual ℝ (AmbientSpace n)).symm f
    have hz : ∀ v, ⟪z, v⟫ = f v := fun v => InnerProductSpace.toDual_symm_apply
    have hzK : u⁻¹ • z ∈ polarSet K := fun v hv => by
      rw [real_inner_smul_right, real_inner_comm, hz, inv_mul_le_one₀ hu0]
      exact (hf v hv).le
    have := hx _ hzK
    rw [real_inner_smul_left, hz, inv_mul_le_one₀ hu0] at this
    exact absurd hu (not_lt.2 this)
  · rw [real_inner_comm]
    exact hy x hx

/-- The polar of a Hanner polytope is a Hanner polytope: the volume product of the polar body is
that of `K` by the bipolar theorem, and the theorem is applied once in each direction. -/
private theorem polar_isHannerPolytope {n : ℕ} {K : Set (AmbientSpace n)}
    (hK : IsHannerPolytope K) : IsHannerPolytope (polarSet K) := by
  have h2 := polarSet_polarSet hK.convex hK.isCompact.isClosed hK.zero_mem
  have hneg : ∀ {x}, -x ∈ K ↔ x ∈ K := hK.neg_mem_iff
  have hclosed : IsClosed (polarSet K) := by
    have : polarSet K = ⋂ x ∈ K, {y | ⟪x, y⟫ ≤ 1} := by ext; simp [mem_polarSet]
    rw [this]
    exact isClosed_biInter fun x _ => isClosed_le (by fun_prop) continuous_const
  have hconv : Convex ℝ (polarSet K) := fun a ha b hb s t hs ht hst x hx => by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    nlinarith [ha x hx, hb x hx]
  have hbdd : Bornology.IsBounded (polarSet K) := by
    obtain ⟨r, hr, hball⟩ :=
      Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hK.zero_mem_interior)
    refine (Metric.isBounded_closedBall (x := (0 : AmbientSpace n)) (r := 2 / r)).subset
      fun y hy => ?_
    rw [mem_closedBall_zero_iff]
    by_contra hlt
    have hypos : 0 < ‖y‖ := (by positivity : (0 : ℝ) < 2 / r).trans (not_le.1 hlt)
    have hmem : (r / 2 / ‖y‖) • y ∈ K := hball <| by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ hypos.ne']
      linarith
    have := hy _ hmem
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq] at this
    have h3 : r / 2 / ‖y‖ * ‖y‖ ^ 2 = r / 2 * ‖y‖ := by field_simp
    rw [h3] at this
    rw [not_le, div_lt_iff₀ hr] at hlt
    linarith
  have hint : (0 : AmbientSpace n) ∈ interior (polarSet K) := by
    obtain ⟨R, hR, hball⟩ := hK.isCompact.isBounded.subset_closedBall_lt 0 (0 : AmbientSpace n)
    refine mem_interior.2 ⟨Metric.ball 0 R⁻¹, fun y hy x hx => ?_, Metric.isOpen_ball,
      Metric.mem_ball_self (by positivity)⟩
    have hx' := mem_closedBall_zero_iff.1 (hball hx)
    have hy' := (mem_ball_zero_iff.1 hy).le
    calc ⟪x, y⟫ ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
      _ ≤ R * R⁻¹ := mul_le_mul hx' hy' (norm_nonneg _) hR.le
      _ = 1 := mul_inv_cancel₀ hR.ne'
  have hsymm : IsOriginSymmetric (polarSet K) := fun y =>
    ⟨fun hy x hx => by simpa using hy (-x) (hneg.2 hx),
      fun hy x hx => by simpa using hy (-x) (hneg.2 hx)⟩
  refine (hannerEqualityConjecture_holds n hK.dimension_pos _ hconv
    (Metric.isCompact_of_isClosed_isBounded hclosed hbdd) hint hsymm).1 ?_
  rw [h2, mul_right_comm]
  exact volumeProduct_eq hK

/-- The polar of the prism over the octahedron is a Hanner polytope. -/
example : IsHannerPolytope
    (polarSet (hannerInfinitySum (hannerCrossPolytope 2) hannerUnitSegment)) :=
  polar_isHannerPolytope (.infinitySum (by norm_num) (by norm_num)
    (hannerCrossPolytope_isHannerPolytope 2) .unitSegment)

end MathlibExtTest.Geometry.SymmetricMahlerVolumeHannerEqualityConjectureHolds
