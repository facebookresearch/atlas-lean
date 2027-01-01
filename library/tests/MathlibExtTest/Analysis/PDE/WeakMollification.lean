/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PDE.WeakMollification
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! A unit-mass bump centered at `+1` distinguishes inward from outward sampling on the line. -/

open MeasureTheory Metric Set
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.WeakMollification
  (inward_kernel inward_kernel_properties inward_kernel_supported)

private noncomputable def e : E 1 := EuclideanSpace.single 0 1

private noncomputable def bump : ContDiffBump e := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

private noncomputable def ψ : E 1 → ℝ := bump.normed volume

private lemma sample_support (x : E 1) :
    tsupport (fun y => inward_kernel ψ 2 (x - y)) ⊆ ball (x + (2 : ℝ) • e) 1 := by
  have directions : tsupport ψ ⊆ ball e (1 / 2) := by
    rw [ψ, bump.tsupport_normed_eq]
    exact closedBall_subset_ball (by norm_num [bump])
  apply inward_kernel_supported (by norm_num) _ directions
  intro w hw
  rw [mem_ball, dist_add_left, dist_smul₀]
  have hlt := mem_ball.mp hw
  norm_num at *
  linarith

-- Without reflection, the kernel at +2e would sample the positive center of the original bump.
example : 0 < ψ e ∧ inward_kernel ψ 2 ((2 : ℝ) • e) = 0 := by
  refine ⟨div_pos (bump.pos_of_mem_ball (mem_ball_self bump.rOut_pos)) bump.integral_pos, ?_⟩
  have hz : -((2 : ℝ) • e) ∉ tsupport (fun y => inward_kernel ψ 2 (0 - y)) := by
    intro h
    have hlt := mem_ball.mp (sample_support 0 h)
    rw [zero_add, dist_eq_norm, neg_sub_left, norm_neg, ← two_smul ℝ, norm_smul, norm_smul] at hlt
    norm_num [e] at hlt
  simpa using image_eq_zero_of_notMem_tsupport hz

-- Subtraction in x − y puts the full mass on the inward side of x, not near x − 2e.
example (x : E 1) : (∫ y in ball (x + (2 : ℝ) • e) 1, inward_kernel ψ 2 (x - y)) = 1 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy =>
    image_eq_zero_of_notMem_tsupport fun h => hy (sample_support x h)), integral_sub_left_eq_self]
  exact (inward_kernel_properties bump.contDiff_normed bump.hasCompactSupport_normed
    bump.nonneg_normed bump.integral_normed (by norm_num : (0 : ℝ) < 2)).2.2.2
