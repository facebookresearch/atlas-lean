/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Spherical.Girard

/-!
# Tests for Girard's theorem
-/

@[expose] public section

open InnerProductGeometry MeasureTheory
open scoped RealInnerProductSpace

namespace MathlibExtTest.Geometry.Spherical.Girard

-- Girard's theorem for an arbitrary spherical triangle.
example (T : SphericalTriangle) :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere T.region =
      ENNReal.ofReal (T.alpha + T.beta + T.gamma - Real.pi) :=
  T.toSphere_region

-- A triangle with three right angles has area `π / 2`, an eighth of the sphere.
example : ∃ T : SphericalTriangle,
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere T.region =
      ENNReal.ofReal (Real.pi / 2) := by
  obtain ⟨T, hα, hβ, hγ⟩ := SphericalTriangle.exists_of_angles (Real.pi / 2) (Real.pi / 2)
    (Real.pi / 2) ⟨by positivity, le_rfl⟩ ⟨by positivity, le_rfl⟩ ⟨by positivity, le_rfl⟩
    (by linarith [Real.pi_pos])
  refine ⟨T, ?_⟩
  rw [T.toSphere_region, hα, hβ, hγ]
  ring_nf

-- The lune between two orthogonal great circles has area `π`, a quarter of the sphere.
example : (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere
    {p | 0 ≤ ⟪(p : EuclideanSpace ℝ (Fin 3)), EuclideanSpace.single 0 1⟫ ∧
      0 ≤ ⟪(p : EuclideanSpace ℝ (Fin 3)), EuclideanSpace.single 1 1⟫} =
      ENNReal.ofReal Real.pi := by
  have h : EuclideanSpace.cross (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) ≠
      (0 : EuclideanSpace ℝ (Fin 3)) := by
    intro h
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h
    simp [EuclideanSpace.cross_apply, crossProduct] at this
  rw [toSphere_lune h,
    (inner_eq_zero_iff_angle_eq_pi_div_two _ _).mp (by simp [EuclideanSpace.inner_single_left])]
  ring_nf

-- The closed triangle contains its vertices, independently of any area computation.
example (T : SphericalTriangle) :
    (⟨T.x, by simp [T.norm_x]⟩ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∈ T.region ∧
      (⟨T.y, by simp [T.norm_y]⟩ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∈ T.region := by
  refine ⟨⟨by simp, T.positive.le, by simp⟩, ⟨by simp, by simp, ?_⟩⟩
  rw [← EuclideanSpace.inner_cross_permutation]
  exact T.positive.le

-- The antipode of the vertex `x` is not in the triangle.
example (T : SphericalTriangle) :
    (⟨-T.x, by simp [T.norm_x]⟩ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∉ T.region :=
  fun h ↦ by
    have := h.2.1
    simp only [inner_neg_left, neg_nonneg] at this
    exact absurd T.positive (not_lt.mpr this)

open Set Metric Real
open scoped ENNReal

private abbrev V3 := EuclideanSpace ℝ (Fin 3)
private abbrev V2 := EuclideanSpace ℝ (Fin 2)
private noncomputable abbrev S := sphere (0 : V3) 1

-- A non-coordinate normal: a closed hemisphere has half the sphere's area, and its
-- great-circle boundary has area zero.
private noncomputable def tilted : V3 := !₂[3/5, 0, 4/5]

private theorem tilted_norm : ‖tilted‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  norm_num [tilted, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

example : (volume : Measure V3).toSphere {p : S | inner ℝ (p : V3) tilted ∈ Icc 0 1} =
      ENNReal.ofReal (2 * π) ∧
    (volume : Measure V3).toSphere {p : S | inner ℝ (p : V3) tilted = 0} = 0 := by
  constructor
  · simpa only [sub_zero, mul_one] using toSphere_zone tilted tilted_norm
      (a := 0) (b := 1) (by norm_num) le_rfl
  · simpa using toSphere_zone tilted tilted_norm (a := 0) (b := 0) (by norm_num) (by norm_num)

-- Under the disk law even directions not aligned with a coordinate axis have half their
-- probability in the central interval of length one.
example (u : V2) (hu : ‖u‖ = 1) :
    projectedSphereLaw {y : V2 | inner ℝ y u ∈ Icc (-(1/2 : ℝ)) (1/2)} = (1/2 : ℝ≥0∞) := by
  have mh : Measurable (fun y : V2 => inner ℝ y u) :=
    (continuous_id.inner continuous_const).measurable
  have h := congrArg (fun m : Measure ℝ => m (Icc (-(1/2 : ℝ)) (1/2)))
    (projected_disk_marginals.2.2 u hu)
  rw [Measure.map_apply mh measurableSet_Icc, smul_apply, smul_eq_mul,
    Measure.restrict_apply measurableSet_Icc, inter_eq_left.mpr (Icc_subset_Icc (by norm_num)
      (by norm_num)), Real.volume_Icc] at h
  exact h.trans (by norm_num [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)])

-- Doubling the disk and translating it moves the center and doubles the marginal width.
example (b v : V2) (hv : ‖v‖ = 1) :
    Measure.map (fun y : V2 => inner ℝ (b + (2 : ℝ) • y) v) projectedSphereLaw =
      Measure.map (fun t : ℝ => inner ℝ b v + 2 * t)
        (ENNReal.ofReal (1/2) • volume.restrict (Icc (-1 : ℝ) 1)) := by
  simpa [ContinuousLinearMap.adjoint_id, norm_smul, hv] using
    projectedSphereLaw_affine_marginal ((2 : ℝ) • ContinuousLinearMap.id ℝ V2) b v

-- A collapsed affine image is a point mass, including after translation.
example (b v : V2) : Measure.map (fun _ : V2 => inner ℝ b v) projectedSphereLaw =
    Measure.dirac (inner ℝ b v) := by
  let _ : IsProbabilityMeasure projectedSphereLaw := projected_disk_marginals.1
  simp [Measure.map_const]

end MathlibExtTest.Geometry.Spherical.Girard
