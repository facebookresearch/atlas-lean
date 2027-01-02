/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.BrennanIntegrabilityConjectureHolds
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Tests for Brennan's conjecture

These tests apply `MathlibExt.Analysis.BrennanIntegrabilityWanted.conjecture_holds` to the plane
slit along the nonpositive real axis, with the conformal map `w ↦ (√w - 1) / (√w + 1)` onto the unit
disk. The modulus of its derivative is unbounded at the tip of the slit. The exponents tested lie on
both sides of `2`. A second test derives the lower bound `4 ≤ B_Bre`.
-/

namespace MathlibExtTest.Analysis.BrennanIntegrabilityConjectureHolds

open Complex Metric Set
open MathlibExt.Analysis.BrennanIntegrabilityWanted
open scoped ENNReal

/-- The conformal map `w ↦ (√w - 1) / (√w + 1)` of the slit plane onto the unit disk. -/
noncomputable def slitMap (w : ℂ) : ℂ :=
  (w ^ (2⁻¹ : ℂ) - 1) / (w ^ (2⁻¹ : ℂ) + 1)

/-- The principal square root maps the slit plane into the right half-plane. -/
theorem re_sqrt_pos {w : ℂ} (hw : w ∈ slitPlane) : 0 < (w ^ (2⁻¹ : ℂ)).re := by
  have h0 := slitPlane_ne_zero hw
  have harg1 := neg_pi_lt_arg w
  have harg2 := lt_of_le_of_ne (arg_le_pi w) (mem_slitPlane_iff_arg.mp hw).1
  have h1 : log w * 2⁻¹ = ((Real.log ‖w‖ / 2 : ℝ) : ℂ) + ((arg w / 2 : ℝ) : ℂ) * I := by
    rw [log]; push_cast; ring
  rw [cpow_def_of_ne_zero h0, h1, exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩) <;>
  · simp
    linarith

theorem sqrt_add_one_ne_zero {w : ℂ} (hw : w ∈ slitPlane) : w ^ (2⁻¹ : ℂ) + 1 ≠ 0 := fun h => by
  have h1 := congrArg re h
  have h2 := re_sqrt_pos hw
  simp only [add_re, one_re, zero_re] at h1
  linarith

theorem hasDerivAt_slitMap {w : ℂ} (hw : w ∈ slitPlane) :
    HasDerivAt slitMap (w ^ (2⁻¹ - 1 : ℂ) / (w ^ (2⁻¹ : ℂ) + 1) ^ 2) w := by
  have h1 := (hasDerivAt_id' w).cpow_const (c := 2⁻¹) hw
  refine ((h1.sub_const 1).fun_div (h1.add_const 1) (sqrt_add_one_ne_zero hw)).congr_deriv ?_
  ring

/-- Points of the closed slit are boundary points of the slit plane in the extended plane. -/
theorem coe_mem_extendedBoundary {x : ℝ} (hx : x ≤ 0) :
    ((x : ℂ) : OnePoint ℂ) ∈ extendedBoundary slitPlane := by
  refine ⟨?_, fun h => ?_⟩
  · refine image_closure_subset_closure_image OnePoint.continuous_coe ⟨x, ?_, rfl⟩
    refine Metric.mem_closure_iff.mpr fun ε hε => ⟨x + ((ε / 2 : ℝ) : ℂ) * I, ?_, ?_⟩
    · exact mem_slitPlane_iff.mpr (Or.inr (by simp [hε.ne']))
    · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_mul, norm_I, mul_one, norm_real,
        Real.norm_eq_abs, abs_of_pos (half_pos hε)]
      exact half_lt_self hε
  · obtain ⟨z, hz, hzx⟩ := interior_subset h
    rw [OnePoint.coe_injective hzx] at hz
    rcases mem_slitPlane_iff.mp hz with h1 | h1
    · exact absurd h1 (not_lt.mpr (by simpa using hx))
    · exact h1 (by simp)

/-- The slit plane is an admissible domain. -/
theorem admissibleDomain_slitPlane : AdmissibleDomain slitPlane := by
  refine ⟨isOpen_slitPlane, ?_, ((0 : ℝ) : ℂ), coe_mem_extendedBoundary le_rfl, ((-1 : ℝ) : ℂ),
    coe_mem_extendedBoundary (by norm_num), fun h => ?_⟩
  · have := starConvex_one_slitPlane.contractibleSpace ⟨1, one_mem_slitPlane⟩
    exact (inferInstance : SimplyConnectedSpace slitPlane)
  · have h1 := OnePoint.coe_injective h
    norm_num at h1

/-- `slitMap` is a conformal bijection of the slit plane onto the unit disk. -/
theorem isConformalEquivToUnitDisk_slitMap : IsConformalEquivToUnitDisk slitPlane slitMap := by
  have hden : ∀ z ∈ ball (0 : ℂ) 1, 1 - z ≠ 0 := fun z hz h => by
    rw [mem_ball_zero_iff, ← sub_eq_zero.mp h, norm_one] at hz
    exact lt_irrefl _ hz
  have hre : ∀ z ∈ ball (0 : ℂ) 1, 0 < ((1 + z) / (1 - z)).re := fun z hz => by
    have h1 : 0 < normSq (1 - z) := normSq_pos.mpr (hden z hz)
    have h2 : normSq z < 1 := by
      rw [mem_ball_zero_iff] at hz
      rw [normSq_eq_norm_sq]
      nlinarith [norm_nonneg z]
    rw [normSq_apply] at h2
    rw [div_re, ← add_div]
    refine div_pos ?_ h1
    simp only [add_re, sub_re, one_re, add_im, sub_im, one_im]
    nlinarith
  refine ⟨admissibleDomain_slitPlane, ?_, fun w hw =>
    ⟨(hasDerivAt_slitMap hw).differentiableAt, ?_⟩⟩
  · refine InvOn.bijOn (f' := fun z => ((1 + z) / (1 - z)) ^ 2) ⟨fun w hw => ?_, fun z hz => ?_⟩
      (fun w hw => ?_) (fun z hz => ?_)
    · have h1 := sqrt_add_one_ne_zero hw
      have h2 : (1 + slitMap w) / (1 - slitMap w) = w ^ (2⁻¹ : ℂ) := by
        rw [slitMap]
        generalize w ^ (2⁻¹ : ℂ) = s at h1
        rw [one_add_div h1, one_sub_div h1, div_div_div_cancel_right₀ h1, div_eq_iff (by simp)]
        ring
      simp only [h2]
      exact cpow_ofNat_inv_pow w 2
    · have h1 := hden z hz
      have h2 : ((1 + z) / (1 - z) + 1) ≠ 0 := fun h => by
        have h3 := congrArg re h
        have h4 := hre z hz
        simp only [add_re, one_re, zero_re] at h3 h4
        linarith
      simp only [slitMap, sq_cpow_two_inv (hre z hz)]
      rw [div_eq_iff h2]
      field_simp
      ring
    · have h1 := re_sqrt_pos hw
      have h2 : 0 < ‖w ^ (2⁻¹ : ℂ) + 1‖ := norm_pos_iff.mpr (sqrt_add_one_ne_zero hw)
      rw [mem_ball_zero_iff, slitMap, norm_div, div_lt_one h2]
      refine lt_of_pow_lt_pow_left₀ 2 h2.le ?_
      rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
      simp only [add_re, sub_re, one_re, add_im, sub_im, one_im]
      nlinarith
    · have h1 := hre z hz
      set c := (1 + z) / (1 - z)
      rw [mem_slitPlane_iff]
      by_contra! h
      rw [sq, mul_re, mul_im] at h
      have h2 : c.im = 0 := by
        have : c.re * c.im = 0 := by linarith [h.2]
        exact (mul_eq_zero.mp this).resolve_left h1.ne'
      nlinarith [h.1]
  · rw [(hasDerivAt_slitMap hw).deriv]
    refine div_ne_zero ?_ (pow_ne_zero 2 (sqrt_add_one_ne_zero hw))
    rw [cpow_def_of_ne_zero (slitPlane_ne_zero hw)]
    exact exp_ne_zero _

/-- An exponent above `2`, near the endpoint `4`, on the slit plane. -/
example : derivativePowerIntegral slitPlane slitMap (39 / 10) < ∞ :=
  conjecture_holds (39 / 10) (by norm_num) (by norm_num) _ _ isConformalEquivToUnitDisk_slitMap

/-- An exponent below `2`, near the endpoint `4 / 3`, on the slit plane. -/
example : derivativePowerIntegral slitPlane slitMap (27 / 20) < ∞ :=
  conjecture_holds (27 / 20) (by norm_num) (by norm_num) _ _ isConformalEquivToUnitDisk_slitMap

/-- Brennan's exponent is at least `4`. -/
example : (4 : EReal) ≤ B_Bre := by
  refine le_of_forall_lt fun x hx => ?_
  obtain ⟨p, hxp, hp4⟩ := EReal.lt_iff_exists_real_btwn.mp hx
  have h1 : max p 2 < (4 : ℝ) := max_lt (EReal.coe_lt_coe_iff.mp hp4) (by norm_num)
  refine hxp.trans_le ((EReal.coe_le_coe_iff.mpr (le_max_left p 2)).trans (le_sSup ?_))
  exact ⟨max p 2, conjecture_holds _ (lt_max_of_lt_right (by norm_num)) h1, rfl⟩

end MathlibExtTest.Analysis.BrennanIntegrabilityConjectureHolds
