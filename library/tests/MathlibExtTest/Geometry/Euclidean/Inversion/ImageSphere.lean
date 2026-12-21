/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Euclidean.Inversion.ImageSphere
import Mathlib.Geometry.Euclidean.Inversion.ImageHyperplane
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! # Tests for the sphere image under inversion -/

namespace MathlibExt.Geometry.Euclidean

open EuclideanGeometry Set Metric

private theorem inversion_zero_real (R x : ℝ) (hx : x ≠ 0) : inversion (0 : ℝ) R x = R ^ 2 / x := by
  simp only [inversion, vsub_eq_sub, vadd_eq_add, sub_zero, add_zero, Real.dist_eq, smul_eq_mul,
    div_pow, sq_abs]
  field_simp

-- Compute both images of the endpoints directly. These tests are independent of the new theorem.
example : inversion (0 : ℝ) 2 '' sphere 0 1 = sphere 0 4 := by
  rw [Real.sphere_eq_pair _ (by norm_num), Real.sphere_eq_pair _ (by norm_num)]
  simp only [image_insert_eq, image_singleton]
  norm_num [inversion_zero_real]

-- Outside: {1,3} goes to {1,1/3}, so the center is 2/3 and radius is 1/3.
-- The original center goes instead to 1/2.
example : inversion (0 : ℝ) 1 '' sphere 2 1 = sphere (2 / 3) (1 / 3) ∧
    0 ∉ sphere (2 / 3 : ℝ) (1 / 3) ∧ 2 / 3 ≠ inversion (0 : ℝ) 1 2 := by
  rw [Real.sphere_eq_pair 2 (by norm_num), Real.sphere_eq_pair (2 / 3) (by norm_num)]
  simp only [image_insert_eq, image_singleton, mem_insert_iff, mem_singleton_iff]
  norm_num [inversion_zero_real, pair_comm]

-- Inside: {-1,3} goes to {-1,1/3}, so the center is -1/3 and radius is 2/3.
-- The original center is fixed, and the new center lies on the opposite ray.
example : inversion (0 : ℝ) 1 '' sphere 1 2 = sphere (-1 / 3) (2 / 3) ∧
    0 ∉ sphere (-1 / 3 : ℝ) (2 / 3) ∧ -1 / 3 ≠ inversion (0 : ℝ) 1 1 := by
  rw [Real.sphere_eq_pair 1 (by norm_num), Real.sphere_eq_pair (-1 / 3) (by norm_num)]
  simp only [image_insert_eq, image_singleton, mem_insert_iff, mem_singleton_iff]
  norm_num [inversion_zero_real]

-- In the through-center case Mathlib fixes the center, even though the punctured image removes it.
example : inversion (0 : ℝ) 1 '' (sphere 1 1 \ {0}) = {1 / 2} ∧
    inversion (0 : ℝ) 1 '' sphere 1 1 = {0, 1 / 2} := by
  have h : sphere (1 : ℝ) 1 = {0, 2} := by
    rw [Real.sphere_eq_pair _ (by norm_num)]
    norm_num
  have hpunctured : ({0, 2} : Set ℝ) \ {0} = {2} := by
    ext x
    simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨rfl | hx, hne⟩
      · exact (hne rfl).elim
      · exact hx
    · rintro rfl
      norm_num
  rw [h, hpunctured, image_singleton, image_insert_eq, image_singleton, inversion_self]
  norm_num [inversion_zero_real]

-- The punctured through-center case already follows from Mathlib, in any dimension.
example {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
    [NormedAddTorsor V P] {c y : P} {R : ℝ} (hR : R ≠ 0) (hy : y ≠ c) :
    inversion c R '' (sphere y (dist y c) \ {c}) =
      (AffineSubspace.perpBisector c (inversion c R y) : Set P) := by
  rw [← preimage_inversion_perpBisector_inversion hR hy, image_preimage_eq_inter_range,
    (inversion_surjective c hR).range_eq, inter_univ]

-- Public API client: the same numeric target is the codomain of a bijection.
example : BijOn (inversion (0 : ℝ) 1) (sphere 2 1) (sphere (2 / 3) (1 / 3)) := by
  have hne : dist (2 : ℝ) 0 ≠ 1 := by norm_num [Real.dist_eq]
  have h := bijOn_inversion_sphere_of_dist_ne (R := 1) (by norm_num) (by norm_num) hne
  norm_num [Real.dist_eq, vsub_eq_sub, vadd_eq_add, smul_eq_mul] at h ⊢
  exact h.1

end MathlibExt.Geometry.Euclidean
