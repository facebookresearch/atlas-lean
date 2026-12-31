/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumMechanics.PositionVariance
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Position variance for states supported in a ball

Normalized states can have strictly positive variance as small as desired.

## i. Overview

Use a constant amplitude inside a ball of radius `r > 0` and zero outside.
Reflection symmetry puts the mean at the origin.

## ii. Key results

The variance lies in `(0, r²]`, so no single positive lower bound works for all states.

## iii. Table of contents

- A. Normalized indicator states

## iv. References

- Mathlib, `MeasureTheory.Function.LpSpace.Indicator`, for `indicatorConstLp`.
-/

open MeasureTheory QuantumMechanics QuantumMechanics.SpaceDHilbertSpace

/-! ## A. Normalized indicator states -/

example (r : ℝ) (hr : 0 < r) :
    ∃ ψ : SpaceDHilbertSpace 3, (∫ x, ‖ψ x‖ ^ 2) = 1 ∧
      Integrable (fun x => ‖x‖ ^ 2 * ‖ψ x‖ ^ 2) ∧
      let m := ∫ x, ‖ψ x‖ ^ 2 • x
      m = 0 ∧ (∫ x, ‖x - m‖ ^ 2 * ‖ψ x‖ ^ 2) ∈ Set.Ioc 0 (r ^ 2) := by
  let s := Metric.ball (0 : Space 3) r
  have hs : MeasurableSet s := Metric.isOpen_ball.measurableSet
  have hfin : volume s ≠ ⊤ := measure_ball_ne_top
  have hv : 0 < volume.real s :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 hr).ne' hfin
  let c : ℂ := Real.sqrt ((volume.real s)⁻¹)
  let ψ : SpaceDHilbertSpace 3 := indicatorConstLp 2 hs hfin c
  have hψ : ⇑ψ =ᵐ[volume] s.indicator (fun _ => c) := indicatorConstLp_coeFn
  have hd : (fun x => ‖ψ x‖ ^ 2) =ᵐ[volume] s.indicator (fun _ => (volume.real s)⁻¹) := by
    have hc : ‖c‖ ^ 2 = (volume.real s)⁻¹ := by
      rw [show c = (Real.sqrt ((volume.real s)⁻¹) : ℂ) from rfl, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (inv_pos.mpr hv).le]
    filter_upwards [hψ] with x hx
    rw [hx]
    by_cases h : x ∈ s <;> simp [h, hc]
  have hnorm : (∫ x, ‖ψ x‖ ^ 2) = 1 := by
    rw [integral_congr_ae hd, integral_indicator_const _ hs, smul_eq_mul, mul_inv_cancel₀ hv.ne']
  have hle : (fun x => ‖x‖ ^ 2 * ‖ψ x‖ ^ 2) ≤ᵐ[volume] fun x => r ^ 2 * ‖ψ x‖ ^ 2 := by
    filter_upwards [hd] with x hx
    by_cases h : x ∈ s
    · have hxr : ‖x‖ < r := by simpa [s, Metric.mem_ball] using h
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hxr.le 2) (sq_nonneg _)
    · simp [hx, h]
  have hρ := (memHS_iff.mp (memHS_coe ψ)).2
  have hb := hρ.const_mul (r ^ 2)
  have hsq : Continuous (fun x : Space 3 => ‖x‖ ^ 2) := by fun_prop
  have h₂ : Integrable (fun x => ‖x‖ ^ 2 * ‖ψ x‖ ^ 2) :=
    hb.mono_nonneg (hsq.aestronglyMeasurable.mul hρ.aestronglyMeasurable)
      (ae_of_all _ fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _)) hle
  have hm : (∫ x, ‖ψ x‖ ^ 2 • x) = 0 := by
    let F (x : Space 3) := s.indicator (fun _ => (volume.real s)⁻¹) x • x
    have hF : (∫ x, ‖ψ x‖ ^ 2 • x) = ∫ x, F x := by
      apply integral_congr_ae
      filter_upwards [hd] with x hx using congrArg (fun a : ℝ => a • x) hx
    have hodd : (fun x => -F x) = fun x => F (-x) := by
      funext x
      have h : -x ∈ s ↔ x ∈ s := by simp [s, Metric.mem_ball]
      by_cases hx : x ∈ s <;> simp [F, h, hx]
    rw [hF]
    have hneg : -(∫ x, F x) = ∫ x, F x := by
      rw [← integral_neg, hodd, integral_neg_eq_self]
    have hsum : (2 : ℝ) • (∫ x, F x) = 0 := by
      rw [two_smul]
      exact neg_eq_iff_add_eq_zero.mp hneg
    exact (smul_eq_zero.mp hsum).resolve_left two_ne_zero
  have hu := integral_mono_ae h₂ hb hle
  rw [integral_const_mul, hnorm, mul_one] at hu
  refine ⟨ψ, hnorm, h₂, hm, (position_variance_pos ψ hnorm h₂).2.2, ?_⟩
  simpa only [hm, sub_zero] using hu
