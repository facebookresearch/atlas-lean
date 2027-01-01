/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import MathlibExt.Analysis.Complex.DiskMoments
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic.Ring

/-!
# Logarithmic evaluation by area integration

The Cauchy mean formula on the circle of radius `r` evaluates the derivative at `r²u`.
Integrating in `r` then gives the change in the primitive between zero and `u`.
-/

public section

open Metric Set MeasureTheory Real
open scoped ComplexConjugate

namespace Complex

variable {u v : ℂ} {G : ℂ → ℂ}

private lemma one_sub_mul_conj_ne (hu : ‖u‖ < 1) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    1 - u * conj z ≠ 0 := by
  have h : ‖u * conj z‖ < 1 := by
    rw [norm_mul, norm_conj]
    exact (mul_le_of_le_one_right (norm_nonneg _) (mem_closedBall_zero_iff.mp hz)).trans_lt hu
  exact sub_ne_zero.mpr fun he => by rw [← he, norm_one] at h; exact lt_irrefl _ h

private lemma circleAverage_deriv_kernel (hG : AnalyticOnNhd ℂ G (closedBall 0 1))
    (hu : ‖u‖ < 1) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    circleAverage (fun z => u / (1 - u * conj z) * deriv G z) 0 r =
      u * deriv G ((r : ℂ) ^ 2 * u) := by
  have har : |r| = r := abs_of_pos hr.1
  have hc : DiffContOnCl ℂ (deriv G) (ball 0 |r|) :=
    (hG.deriv.differentiableOn.mono (closure_ball_subset_closedBall.trans
      (closedBall_subset_closedBall (har.trans_le hr.2)))).diffContOnCl
  have hw : (r : ℂ) ^ 2 * u ∈ ball (0 : ℂ) |r| := by
    rw [mem_ball_zero_iff, norm_mul, norm_pow, norm_real, Real.norm_eq_abs, har]
    exact (mul_lt_of_lt_one_right (pow_pos hr.1 2) hu).trans_le
      (pow_le_of_le_one hr.1.le hr.2 (by decide))
  rw [← hc.circleAverage_smul_div hw, ← smul_eq_mul, ← circleAverage_fun_smul]
  refine circleAverage_congr_sphere fun z hz => ?_
  have hn : ‖z‖ = r := by simpa [mem_sphere, har] using hz
  have hne : z ≠ 0 := norm_pos_iff.mp (hn.symm ▸ hr.1)
  have he : z - (r : ℂ) ^ 2 * u = z * (1 - u * conj z) := by
    rw [show (r : ℂ) ^ 2 = z * conj z by rw [mul_conj, normSq_eq_norm_sq, hn, ofReal_pow]]
    ring
  simp only [sub_zero, smul_eq_mul, he, div_mul_eq_div_div, div_self hne]
  ring

private lemma radial_deriv_integral (hG : AnalyticOnNhd ℂ G (closedBall 0 1)) (hu : ‖u‖ < 1) :
    (∫ r in (0 : ℝ)..1, (2 : ℝ) • r • (u * deriv G ((r : ℂ) ^ 2 * u))) = G u - G 0 := by
  let w (r : ℝ) := (r : ℂ) ^ 2 * u
  have hw : MapsTo w (uIcc 0 1) (closedBall 0 1) := by
    intro r hr
    rw [uIcc_of_le zero_le_one] at hr
    simp only [w, mem_closedBall_zero_iff, norm_mul, norm_pow, norm_real, Real.norm_eq_abs,
      abs_of_nonneg hr.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hr.1 hr.2)).trans hu.le
  have hd : ∀ r ∈ uIcc (0 : ℝ) 1, HasDerivAt (G ∘ w) ((2 : ℝ) • (r • (u * deriv G (w r)))) r := by
    intro r hr
    have hw' : HasDerivAt w (2 * (r : ℂ) * u) r := by
      simpa [w] using (((hasDerivAt_id' r).ofReal_comp.pow 2).mul_const u)
    rw [show (2 : ℝ) • (r • (u * deriv G (w r))) = deriv G (w r) * (2 * (r : ℂ) * u) by
      simp only [real_smul, ofReal_ofNat]; ring]
    exact (hG _ (hw hr)).differentiableAt.hasDerivAt.comp r hw'
  have hi : IntervalIntegrable (fun r : ℝ => (2 : ℝ) • (r • (u * deriv G (w r)))) volume 0 1 := by
    have hk := hG.deriv.continuousOn.comp (show ContinuousOn w (uIcc 0 1) by unfold w; fun_prop) hw
    apply ContinuousOn.intervalIntegrable
    have ht : ContinuousOn (fun r : ℝ => u * deriv G (w r)) (uIcc 0 1) :=
      (continuousOn_const (c := u)).mul hk
    have hs : ContinuousOn (fun r : ℝ => r • (u * deriv G (w r))) (uIcc 0 1) :=
      continuousOn_id.smul ht
    exact (continuousOn_const (c := (2 : ℝ))).smul hs
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa only [Function.comp_apply, show w 1 = u by simp [w], show w 0 = 0 by simp [w]] using he

/-- If `G` is analytic on a neighborhood of the closed unit disk and `‖u‖ < 1`, the area
integral of `u / (1 - u * conj z) * G'(z)` over that disk equals `π • (G u - G 0)`. -/
theorem integral_deriv_kernel (hG : AnalyticOnNhd ℂ G (closedBall 0 1)) (hu : ‖u‖ < 1) :
    ∫ z in closedBall (0 : ℂ) 1, u / (1 - u * conj z) * deriv G z = π • (G u - G 0) := by
  have hc : ContinuousOn (fun z => u / (1 - u * conj z) * deriv G z) (closedBall 0 1) :=
    (continuousOn_const.div (by fun_prop) (fun _ hz => one_sub_mul_conj_ne hu hz)).mul
      hG.deriv.continuousOn
  rw [integral_closedBall_eq_circleAverage zero_le_one hc, ← radial_deriv_integral hG hu,
    mul_comm, mul_smul,
    ← intervalIntegral.integral_smul]
  congr 1
  refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun r hr => ?_)
  rw [uIoc_of_le zero_le_one] at hr
  rw [circleAverage_deriv_kernel hG hu hr]

private lemma logKernel_mem_slitPlane (hv : ‖v‖ < 1) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    1 - conj v * z ∈ slitPlane := by
  refine mem_slitPlane_iff.mpr (Or.inl ?_)
  rw [sub_re, one_re, sub_pos]
  refine (re_le_norm _).trans_lt ?_
  rw [norm_mul, norm_conj]
  exact (mul_le_of_le_one_right (norm_nonneg _) (mem_closedBall_zero_iff.mp hz)).trans_lt hv

/-- For `‖u‖ < 1` and `‖v‖ < 1`, the area integral over the closed unit disk of the product
of `u / (1 - u * conj z)` and `conj v / (1 - conj v * z)` equals
`π • (-Complex.log (1 - conj v * u))`. -/
theorem integral_kernel_mul_kernel (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) :
    ∫ z in closedBall (0 : ℂ) 1, u / (1 - u * conj z) * (conj v / (1 - conj v * z)) =
      π • (-Complex.log (1 - conj v * u)) := by
  let F (z : ℂ) := -Complex.log (1 - conj v * z)
  have hF : AnalyticOnNhd ℂ F (closedBall 0 1) := by
    intro z hz
    have h : AnalyticAt ℂ (fun t => 1 - conj v * t) z :=
      analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
    exact (h.clog (logKernel_mem_slitPlane hv hz)).neg
  have h0 : F 0 = 0 := by simp [F]
  change _ = π • F u
  have he := integral_deriv_kernel hF hu
  rw [h0, sub_zero] at he
  rw [← he]
  refine setIntegral_congr_fun measurableSet_closedBall fun z hz => ?_
  have hd : HasDerivAt F (conj v / (1 - conj v * z)) z := by
    simpa [F, neg_div, Pi.neg_def] using ((((hasDerivAt_id' z).const_mul (conj v)).const_sub 1).clog
      (logKernel_mem_slitPlane hv hz)).neg
  rw [hd.deriv]

end Complex
