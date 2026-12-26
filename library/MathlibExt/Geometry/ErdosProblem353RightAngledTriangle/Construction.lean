/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.TwoD
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import MathlibExt.MeasureTheory.Measure.Lebesgue.TriangleArea
import Mathlib.Geometry.Euclidean.Inversion.Basic

/-!
# An area-one right triangle from a distant center

At a point `x`, turn the vector from the center `c` to the unit-circle inverse of `x` by a
quarter turn and double it. Adding this offset to `x` gives a third vertex. The inversion
distance formula shows that outside the open ball of radius two the offset is Lipschitz
with constant one half. This gives a uniform estimate for the inverse of the vertex map.

See the right-angle case of [Erdős Problem 353](https://www.erdosproblems.com/353).
-/

open EuclideanGeometry MeasureTheory
open scoped EuclideanSpace

namespace MathlibExt.Geometry.ErdosProblem353Wanted

local notation "planeO" => (positiveOrientation : Orientation ℝ ℝ² (Fin 2))

private noncomputable def offset (c x : ℝ²) : ℝ² :=
  (2 : ℝ) • (planeO).rightAngleRotation (inversion c 1 x - c)

private noncomputable def vertex (c x : ℝ²) : ℝ² := x + offset c x

private lemma offset_formula (c x : ℝ²) :
    offset c x = (2 / dist x c ^ 2) • (planeO).rightAngleRotation (x - c) := by
  rw [offset, ← vsub_eq_sub, inversion_vsub_center, vsub_eq_sub, map_smul, smul_smul,
    div_pow, one_pow, mul_one_div]

private lemma vertex_dist (c x : ℝ²) : dist (vertex c x) x = 2 / dist x c := by
  rw [vertex, dist_eq_norm, add_sub_cancel_left, offset, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), LinearIsometryEquiv.norm_map,
    ← dist_eq_norm, dist_inversion_center, one_pow, mul_one_div]

private lemma offset_bound {c x y : ℝ²} (hx : 2 ≤ dist x c) (hy : 2 ≤ dist y c) :
    ‖offset c x - offset c y‖ ≤ dist x y / 2 := by
  have hxc : x ≠ c := dist_pos.mp (by linarith)
  have hyc : y ≠ c := dist_pos.mp (by linarith)
  have hfour : 4 ≤ dist x c * dist y c := by
    linarith [mul_le_mul hx hy (by norm_num) dist_nonneg]
  have hfac : 1 ^ 2 / (dist x c * dist y c) ≤ 1 / 4 :=
    (div_le_iff₀ (by linarith)).mpr (by linarith)
  rw [offset, offset, ← smul_sub, ← map_sub, sub_sub_sub_cancel_right, norm_smul,
    Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2), LinearIsometryEquiv.norm_map,
    ← dist_eq_norm, dist_inversion_inversion hxc hyc]
  linarith [mul_le_mul_of_nonneg_right hfac (dist_nonneg (x := x) (y := y))]

private lemma vertex_bounds {c x y : ℝ²} (hx : 2 ≤ dist x c) (hy : 2 ≤ dist y c) :
    dist x y ≤ 2 * dist (vertex c x) (vertex c y) ∧
      dist (vertex c x) (vertex c y) ≤ 3 / 2 * dist x y := by
  have h := offset_bound hx hy
  rw [dist_eq_norm] at h
  have he : vertex c x - vertex c y = x - y + (offset c x - offset c y) := by
    unfold vertex
    abel
  rw [dist_eq_norm, dist_eq_norm, he]
  have ht := norm_sub_le (x - y + (offset c x - offset c y)) (offset c x - offset c y)
  rw [add_sub_cancel_right] at ht
  constructor
  · linarith
  · linarith [norm_add_le (x - y) (offset c x - offset c y)]

private lemma vertex_right {c x : ℝ²} (hx : 2 ≤ dist x c) :
    IsRightAngled c x (vertex c x) := by
  have hp : 0 < dist x c := by linarith
  have hcv : c ≠ vertex c x := by
    have hsmall : 2 / dist x c ≤ 1 := (div_le_iff₀ hp).mpr (by simpa using hx)
    intro h
    have hd := vertex_dist c x
    rw [← h, dist_comm] at hd
    linarith
  have hxv : x ≠ vertex c x := by
    apply Ne.symm
    rw [← dist_pos, vertex_dist]
    positivity
  refine ⟨(dist_pos.mp hp).symm, hcv, hxv, Or.inr (Or.inl ?_)⟩
  rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two,
    vsub_eq_sub, vsub_eq_sub, vertex, add_sub_cancel_left, offset_formula, ← neg_sub x c,
    inner_neg_left, real_inner_smul_right, Orientation.inner_rightAngleRotation_right,
    Orientation.areaForm_apply_self]
  ring

private lemma volume_eq_area (c x v : ℝ²) :
    (volume (convexHull ℝ {c, x, v})).toReal = |orientedTriangleArea x v c| := by
  have hdet : (x - c).ofLp 0 * (v - c).ofLp 1 - (x - c).ofLp 1 * (v - c).ofLp 0 =
      Matrix.det !![x 0, v 0, c 0; x 1, v 1, c 1; 1, 1, 1] := by
    simp [Matrix.det_fin_three, PiLp.sub_apply]
    ring
  rw [toReal_volume_convexHull_triangle, orientedTriangleArea_eq_det, abs_div, hdet]
  norm_num

private lemma vertex_volume {c x : ℝ²} (hx : 2 ≤ dist x c) :
    volume (convexHull ℝ {c, x, vertex c x}) = 1 := by
  have harea : orientedTriangleArea x (vertex c x) c = 1 := by
    have he : vertex c x - c = x - c + offset c x := by
      unfold vertex
      abel
    rw [orientedTriangleArea, vsub_eq_sub, vsub_eq_sub, he, offset_formula, map_add,
      Orientation.areaForm_apply_self, zero_add, map_smul, smul_eq_mul,
      Orientation.areaForm_rightAngleRotation_right, real_inner_self_eq_norm_sq, ← dist_eq_norm]
    have hp : 0 < dist x c := by linarith
    field_simp
  apply (ENNReal.toReal_eq_one_iff _).mp
  rw [volume_eq_area, harea, abs_one]

/-- Outside the open ball of radius two about `c`, the third vertex of an area-one right
triangle can be chosen within distance `2 / dist x c` of `x`, with a 2-Lipschitz inverse. -/
public theorem exists_right_map (c : ℝ²) :
    ∃ G : ℝ² → ℝ²,
      (∀ x : ℝ², 2 ≤ dist x c → dist (G x) x ≤ 2 / dist x c ∧
        IsRightAngled c x (G x) ∧ volume (convexHull ℝ {c, x, G x}) = 1) ∧
      ∀ x y : ℝ², 2 ≤ dist x c → 2 ≤ dist y c →
        dist x y ≤ 2 * dist (G x) (G y) := by
  exact ⟨vertex c, fun x hx ↦ ⟨(vertex_dist c x).le, vertex_right hx, vertex_volume hx⟩,
    fun _ _ hx hy ↦ (vertex_bounds hx hy).1⟩

end MathlibExt.Geometry.ErdosProblem353Wanted
