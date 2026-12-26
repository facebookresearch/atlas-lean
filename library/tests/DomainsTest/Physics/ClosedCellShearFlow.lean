/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.ClosedCellShearFlow
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.TwoDim
import Mathlib.MeasureTheory.Integral.CircleIntegral

/-! # Closed-cell shear flow on a circle of radius two -/

open Set MeasureTheory Complex
open MathlibExt.Geometry.HopfUmlaufsatzWanted.Geometry.HopfUmlaufsatz
open WantedExt.Physics

private noncomputable def wall : ℝ → Plane := orthonormalBasisOneI.repr ∘ circleMap 0 2

private theorem wall_velocity (p : ℝ) :
    velocity wall p = orthonormalBasisOneI.repr (circleMap 0 2 p * I) :=
  (orthonormalBasisOneI.repr.hasFDerivAt.comp_hasDerivAt p
    (hasDerivAt_circleMap 0 2 p)).deriv

private theorem wall_speed (p : ℝ) : ‖velocity wall p‖ = 2 := by
  rw [wall_velocity, LinearIsometryEquiv.norm_map, norm_mul, norm_circleMap_zero, norm_I]
  norm_num

private theorem wall_area : signedArea wall = 4 * Real.pi := by
  have hd (p : ℝ) : det2 (wall p) (velocity wall p) = 4 := by
    let w := circleMap 0 2 p
    have hn : normSq w = 4 := by rw [← Complex.sq_norm, norm_circleMap_zero]; norm_num
    rw [wall_velocity]
    simpa [wall, det2, orthonormalBasisOneI_repr_apply, Complex.normSq_apply, w] using hn
  simp [signedArea, hd, period]; ring

private theorem wall_smooth : ContDiff ℝ 1 wall :=
  orthonormalBasisOneI.repr.contDiff.comp (contDiff_circleMap _ _)

private theorem wall_periodic : Function.Periodic wall period :=
  fun p => congrArg orthonormalBasisOneI.repr (periodic_circleMap 0 2 p)

private theorem wall_regular (p : ℝ) : velocity wall p ≠ 0 :=
  norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 2).trans_eq (wall_speed p).symm)

private theorem wall_simple : InjOn wall (Ico 0 period) := fun _ hx _ hy he =>
  injOn_circleMap_of_abs_sub_le' (by norm_num : (2 : ℝ) ≠ 0) (by simp [period]) hx hy
    (orthonormalBasisOneI.repr.injective he)

-- Negative flow gives a negative moment about every center. For the same wall, unit thickness
-- and twist −3/4, the torsion law gives J = 16π.
example (O : Plane) :
    -3 * (∫ p in (0 : ℝ)..period, det2 (wall p - O) (velocity wall p)) = -24 * Real.pi ∧
    4 * signedArea wall ^ 2 / (∫ p in (0 : ℝ)..period, ‖velocity wall p‖) = 16 * Real.pi := by
  have H := closed_cell_shear_flow_and_torsion_constant wall (fun _ => 1) (fun _ => -3)
    2 (-3) (-3 / 4) wall_smooth wall_periodic wall_regular wall_simple
    (by rw [wall_area]; positivity) continuous_const (fun _ => rfl) (fun _ => zero_lt_one)
    (by norm_num) (fun _ => by norm_num) (by simp [wall_speed, wall_area, period]; ring)
  have hm (P : Plane) := (H.2.1 P).trans (by rw [wall_area]; ring :
    2 * signedArea wall * (-3) = -24 * Real.pi)
  refine ⟨hm O, ?_⟩
  have hJ := (hm 0).symm.trans H.2.2.2.2
  simp only [div_one] at hJ
  linarith only [hJ]

-- Even at zero flow and with nonconstant wall thickness the geometric conclusions retain their
-- full content: the enclosed area is 4π and the winding integral is 2π throughout the interior.
example : ∃ U : Set Plane, (volume U).toReal = 4 * Real.pi ∧ ∀ O ∈ U,
    (∫ p in (0 : ℝ)..period, det2 (wall p - O) (velocity wall p) / ‖wall p - O‖ ^ 2) =
      2 * Real.pi := by
  obtain ⟨⟨U, _, _, _, _, harea, hwind⟩, _⟩ := closed_cell_shear_flow_and_torsion_constant wall
    (fun p => 2 + Real.sin p) (fun _ => 0) 1 0 0 wall_smooth wall_periodic wall_regular
    wall_simple (by rw [wall_area]; positivity) (continuous_const.add Real.continuous_sin)
    (fun p => by simp [period, Real.sin_add_two_pi]) (fun p => by linarith [Real.neg_one_le_sin p])
    zero_lt_one (fun _ => zero_mul _) (by simp)
  exact ⟨U, harea.trans wall_area, hwind⟩
