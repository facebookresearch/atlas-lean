/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# A half-annulus identity for boundary values

A logarithmic rectangle relates the two real-axis segments to the semicircular arcs.

## i. Overview

Pull back the Cauchy kernel at a real frequency by `z ↦ ω + exp z`. The Jacobian
cancels the pole. The rectangle of height π and real endpoints log ε and log R
parametrizes a half-annulus. Its lower and upper edges lie on the real axis,
where continuity is sufficient. No analytic continuation across the axis is needed.

## ii. Key results

* `rectangle` expresses the two radial integrals as a difference of angular integrals.
* `positive_ray` and `negative_ray` return to the frequency variable.

## iii. Table of contents

* A. Logarithmic coordinates
* B. Real-axis substitutions

## iv. References

* ATLAS, `WantedExt.Physics.kramers_kronig`, task `af_e480caba60fc99952dcbf3d7`.
* Mathlib, `Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn`.
-/

open Complex Set MeasureTheory Filter
open scoped Real Topology Interval

namespace Electromagnetism.KramersKronig

variable {χ : ℂ → ℂ} {ω ε R : ℝ}

/-! ## A. Logarithmic coordinates -/

/-- Angular integral on the upper semicircle, without the orientation factor `i`. -/
@[expose] public noncomputable def arc (χ : ℂ → ℂ) (ω r : ℝ) : ℂ :=
  ∫ θ in (0 : ℝ)..π, χ ((ω : ℂ) + r * exp (θ * I))

/-- Integral on a radial segment with logarithmic measure. -/
@[expose] public noncomputable def ray (f : ℝ → ℂ) (a b : ℝ) : ℂ :=
  ∫ x in Real.log a..Real.log b, f (Real.exp x)

/-- The difference of the two radial integrals equals the difference of the arc terms. -/
public lemma rectangle
    (hd : DifferentiableOn ℂ χ {z : ℂ | 0 < z.im})
    (hc : ContinuousOn χ {z : ℂ | 0 ≤ z.im})
    (ω : ℝ) (hε : 0 < ε) (hR : 0 < R) :
    ray (fun t => χ (↑(ω + t))) ε R - ray (fun t => χ (↑(ω - t))) ε R =
      I * arc χ ω ε - I * arc χ ω R := by
  let a := Real.log ε
  let b := Real.log R
  let g : ℂ → ℂ := fun z => (ω : ℂ) + exp z
  have hg : Differentiable ℂ g := differentiable_exp.const_add _
  have hgc : ContinuousOn (χ ∘ g) ([[a, b]] ×ℂ [[0, π]]) := by
    refine hc.comp hg.continuous.continuousOn ?_
    intro z hz
    have hi := hz.2
    rw [uIcc_of_le Real.pi_pos.le] at hi
    simp only [g, mem_ofPred_eq, add_im, ofReal_im, zero_add, exp_im]
    exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_mem_Icc hi)
  have hgd : DifferentiableOn ℂ (χ ∘ g)
      (Ioo (min a b) (max a b) ×ℂ Ioo (min 0 π) (max 0 π)) := by
    refine hd.comp hg.differentiableOn ?_
    intro z hz
    have hi := hz.2
    rw [min_eq_left Real.pi_pos.le, max_eq_right Real.pi_pos.le] at hi
    simp only [g, mem_ofPred_eq, add_im, ofReal_im, zero_add, exp_im]
    exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_mem_Ioo hi)
  have h := integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
    _ ⟨a, 0⟩ ⟨b, π⟩ hgc hgd
  have ha : exp (a : ℂ) = ε := by rw [← ofReal_exp, Real.exp_log hε]
  have hb : exp (b : ℂ) = R := by rw [← ofReal_exp, Real.exp_log hR]
  simp only [Function.comp_apply, g, ofReal_zero, zero_mul, add_zero, exp_add, exp_pi_mul_I,
    mul_neg_one, ha, hb, smul_eq_mul, ← sub_eq_add_neg] at h
  simp only [ray, arc, ofReal_add, ofReal_sub, ofReal_exp]
  exact eq_sub_of_add_eq (sub_eq_zero.mp h)

/-! ## B. Real-axis substitutions -/

/-- Boundary kernel in the physical frequency variable. -/
@[expose] public noncomputable def kernel (χ : ℂ → ℂ) (ω x : ℝ) : ℂ :=
  χ (x : ℂ) / ↑(x - ω)

/-- Exponential distance to the right of the excluded point. -/
public lemma positive_ray (χ : ℂ → ℂ) (ω : ℝ) (hε : 0 < ε) (hR : 0 < R) :
    ray (fun t => χ (↑(ω + t))) ε R = ∫ x in ω + ε..ω + R, kernel χ ω x := by
  have h := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
    (a := Real.log ε) (b := Real.log R) (g := kernel χ ω)
    (f := fun t => ω + Real.exp t) (f' := Real.exp)
    (continuous_const.add Real.continuous_exp).continuousOn
    (fun t _ => (Real.hasDerivAt_exp t).const_add _) (fun t _ => (Real.exp_pos t).le)
  rw [Real.exp_log hε, Real.exp_log hR] at h
  rw [← h]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [real_smul, Function.comp_apply, kernel, add_sub_cancel_left]
  exact (mul_div_cancel₀ _ (ofReal_ne_zero.mpr (Real.exp_pos t).ne')).symm

/-- Exponential distance to the left reverses the orientation of the real axis. -/
public lemma negative_ray (χ : ℂ → ℂ) (ω : ℝ) (hε : 0 < ε) (hR : 0 < R) :
    ray (fun t => χ (↑(ω - t))) ε R = ∫ x in ω - ε..ω - R, kernel χ ω x := by
  have h := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonpos
    (a := Real.log ε) (b := Real.log R) (g := kernel χ ω)
    (f := fun t => ω - Real.exp t) (f' := fun t => -Real.exp t)
    (continuous_const.sub Real.continuous_exp).continuousOn
    (fun t _ => (Real.hasDerivAt_exp t).const_sub _) (fun t _ => neg_nonpos.mpr (Real.exp_pos t).le)
  rw [Real.exp_log hε, Real.exp_log hR] at h
  rw [← h]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [real_smul, Function.comp_apply, kernel, sub_right_comm ω, sub_self, zero_sub]
  exact (mul_div_cancel₀ _ (ofReal_ne_zero.mpr (neg_ne_zero.mpr (Real.exp_pos t).ne'))).symm

end Electromagnetism.KramersKronig
