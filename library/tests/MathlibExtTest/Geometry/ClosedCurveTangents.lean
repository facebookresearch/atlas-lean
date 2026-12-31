/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Geometry.ClosedCurveTangents
import MathlibExt.Geometry.Manifold.Riemannian.SphereGreatCircles
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.NormNum

/-! # Tangent directions of a variable-speed ellipse and an obstruction to periodicity -/

open MathlibExt.Geometry.FaryMilnorWanted.Geometry.FaryMilnorProblem
open MathlibExt.Geometry.SphereGreatCircles
open Set
open scoped ContDiff Real RealInnerProductSpace

namespace MathlibExtTest.Geometry.ClosedCurveTangents

private noncomputable def axis (i : Fin 3) : Metric.sphere (0 : Space) 1 :=
  ⟨EuclideanSpace.single i 1, by simp [EuclideanSpace.single]⟩

private theorem component (v : Space) (i : Fin 3) : ⟪v, (axis i).val⟫ = v i := by
  change ⟪v, EuclideanSpace.single i 1⟫ = v i
  rw [EuclideanSpace.inner_single_right]
  simp

private noncomputable def major : Space := EuclideanSpace.single 0 2

-- The trigonometric parametrization allows unequal axes of lengths two and one.
private noncomputable def ellipse : ℝ → Space :=
  greatCircleCurve (n := 2) major (axis 1).val 1

private theorem ellipse_velocity (t : ℝ) :
    velocity ellipse t = -Real.sin t • major + Real.cos t • (axis 1).val := by
  simpa only [velocity, ellipse, neg_mul, one_mul] using
    deriv_greatCircleCurve (n := 2) major (axis 1).val 1 t

private theorem ellipse_regular (t : ℝ) : velocity ellipse t ≠ 0 := by
  intro h
  have hs : Real.sin t = 0 := by
    simpa [ellipse_velocity, major, axis, EuclideanSpace.single, mul_eq_zero] using
      congrArg (fun v : Space => v 0) h
  have hc : Real.cos t = 0 := by
    simpa [ellipse_velocity, major, axis, EuclideanSpace.single] using
      congrArg (fun v : Space => v 1) h
  have hid := Real.sin_sq_add_cos_sq t
  simp [hs, hc] at hid

-- Along the second axis the component is positive at both endpoints of this period.
example : ∃ t ∈ Ioo 0 (2 * π), Real.cos t ≤ 0 ∧
    ‖NormedSpace.normalize (velocity ellipse t)‖ = 1 := by
  have hperiod : Function.Periodic ellipse (2 * π) := by
    simpa only [ellipse, div_one] using
      greatCircleCurve_periodic (n := 2) (a := 1) major (axis 1).val one_ne_zero
  have hsmooth : ContDiff ℝ ∞ ellipse :=
    contDiff_greatCircleCurve (n := 2) major (axis 1).val 1
  have hL : 0 < 2 * π := mul_pos zero_lt_two Real.pi_pos
  obtain ⟨t, ht, hunit, h⟩ := SpaceCurve.tangents_not_in_open_hemisphere
    hL hperiod hsmooth ellipse_regular (axis 1)
  have hy : velocity ellipse t 1 = Real.cos t := by
    simp [ellipse_velocity, major, axis, EuclideanSpace.single]
  rw [NormedSpace.normalize, real_inner_smul_left, component, hy] at h
  exact ⟨t, ht, nonpos_of_mul_nonpos_right h (inv_pos.mpr (norm_pos_iff.mpr
    (ellipse_regular t))), hunit⟩

-- The speed varies, while the normal component is always zero. Strict negativity fails.
example : ‖velocity ellipse 0‖ = 1 ∧ ‖velocity ellipse (π / 2)‖ = 2 ∧
    ∀ t, ⟪NormedSpace.normalize (velocity ellipse t), (axis 2).val⟫ = 0 := by
  refine ⟨?_, ?_, fun t => ?_⟩
  · simp [ellipse_velocity, axis, EuclideanSpace.single]
  · norm_num [ellipse_velocity, major, EuclideanSpace.single, Real.norm_eq_abs]
  · rw [NormedSpace.normalize, real_inner_smul_left, component]
    norm_num [ellipse_velocity, major, axis, EuclideanSpace.single]

-- Strict forward motion on the open interval alone precludes this period.
example {γ : ℝ → Space} {L : ℝ} (hL : 0 < L) (hγ : ContDiff ℝ ∞ γ)
    (hreg : ∀ t, velocity γ t ≠ 0) {e : Space} (he : ‖e‖ = 1)
    (hforward : ∀ t ∈ Ioo 0 L, 0 < ⟪velocity γ t, e⟫) : ¬Function.Periodic γ L := by
  intro hperiod
  have he' : e ∈ Metric.sphere (0 : Space) 1 := by simpa [Metric.mem_sphere] using he
  obtain ⟨t, ht, _, h⟩ := SpaceCurve.tangents_not_in_open_hemisphere
    hL hperiod hγ hreg ⟨e, he'⟩
  rw [NormedSpace.normalize, real_inner_smul_left] at h
  exact (mul_pos (inv_pos.mpr (norm_pos_iff.mpr (hreg t))) (hforward t ht)).not_ge h

end MathlibExtTest.Geometry.ClosedCurveTangents
