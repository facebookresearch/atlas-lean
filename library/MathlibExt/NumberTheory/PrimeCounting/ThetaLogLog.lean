/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Chebyshev
public import MathlibExt.NumberTheory.PrimeCounting.NormalizedThetaError
import MathlibExt.Analysis.LaplaceTransform.NewmanTauberian
import MathlibExt.NumberTheory.LSeries.InvRiemannZetaGrowth
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# A quantitative estimate for Chebyshev's theta function

Apply the finite-height Newman bound at height `(log T)²` to the normalized error on
logarithmic scale. A polynomial bound for the reciprocal zeta function on the line of
real part one suffices: the left edge need only be an inverse polynomial distance away.
-/

open Filter MeasureTheory Asymptotics Set Chebyshev Nat.Primes

namespace MetaMathlibExt
namespace ThetaEstimate

/-- For real `R ≥ 2` and complex `z` with `Re z ≥ 1/2` and `‖z - 1‖ ≤ 2 * R`, the zeta
function with its pole removed satisfies `‖riemannZeta₁ z‖ ≤ 20 * R²`. -/
public lemma zeta₁_bound {R : ℝ} (hR : 2 ≤ R) {z : ℂ} (hz : 1 / 2 ≤ z.re)
    (hz' : ‖z - 1‖ ≤ 2 * R) : ‖riemannZeta₁ z‖ ≤ 20 * R ^ 2 := by
  by_cases h : z = 1
  · rw [h, riemannZeta₁_one, norm_one]; nlinarith
  have h0 : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have he : riemannZeta₁ z = (z - 1) * riemannZeta z := by
    rw [riemannZeta_eq_inv_sub_mul h, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr h), one_mul]
  have hzsum : ‖z‖ ≤ 2 * R + 1 := by
    simpa using (norm_add_le (z - 1) 1).trans (add_le_add_left hz' ‖(1 : ℂ)‖)
  rw [he, norm_mul]
  have hq : ‖z‖ / z.re ≤ 4 * R + 2 := by
    rw [div_le_iff₀ (by linarith : 0 < z.re)]; nlinarith
  calc
    _ ≤ ‖z - 1‖ * (1 / ‖z - 1‖ + 1 + ‖z‖ / z.re) :=
      mul_le_mul_of_nonneg_left (norm_riemannZeta_le_of_re_pos (by linarith) h) h0.le
    _ = 1 + ‖z - 1‖ * (1 + ‖z‖ / z.re) := by field_simp; ring
    _ ≤ 1 + (2 * R) * (1 + (4 * R + 2)) := by gcongr
    _ ≤ _ := by nlinarith

private lemma derivative_bound {R : ℝ} (hR : 2 ≤ R) {s : ℂ}
    (hs : 3 / 4 ≤ s.re) (hs' : s.re ≤ 1) (hi : |s.im| ≤ R) :
    ‖deriv riemannZeta₁ s‖ ≤ 80 * R ^ 2 := by
  have hball : DiffContOnCl ℂ riemannZeta₁ (Metric.ball s (1 / 4)) :=
    differentiable_riemannZeta₁.differentiableOn.diffContOnCl
  rw [show 80 * R ^ 2 = 20 * R ^ 2 / (1 / 4) by ring]
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num) hball
  intro z hz
  rw [Metric.mem_sphere, dist_eq_norm] at hz
  apply zeta₁_bound hR
  · have h := abs_le.mp ((Complex.abs_re_le_norm (z - s)).trans hz.le)
    rw [Complex.sub_re] at h
    linarith
  · have h := Complex.norm_le_abs_re_add_abs_im (s - 1)
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero,
      abs_of_nonpos (sub_nonpos.mpr hs')] at h
    linarith [norm_sub_le_norm_sub_add_norm_sub z s (1 : ℂ)]

/-- There exists a real exponent `a ≥ 1` such that for all sufficiently large real `R`
and all complex `s` with `Re s = 1` and `|Im s| ≤ R`, the reciprocal of the zeta function
with its pole removed satisfies `‖(riemannZeta₁ s)⁻¹‖ ≤ R ^ a`. -/
public lemma line_bound : ∃ a : ℝ, 1 ≤ a ∧ ∀ᶠ R : ℝ in atTop, ∀ s : ℂ,
    s.re = 1 → |s.im| ≤ R → ‖(riemannZeta₁ s)⁻¹‖ ≤ R ^ a := by
  obtain ⟨C, A, hC, hA, h⟩ := exists_norm_inv_riemannZeta_le_rpow 1
  have hK : IsCompact (Icc (1 : ℝ) 1 ×ℂ Icc (-2 : ℝ) 2) :=
    isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn
    (differentiable_riemannZeta₁.continuous.continuousOn.inv₀ fun z hz =>
      riemannZeta₁_ne_zero_of_one_le_re hz.1.1)
  refine ⟨A + 1, by linarith, ?_⟩
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop C, eventually_ge_atTop D]
    with R hR hc hd s hs hi
  have hr : 0 < R := by linarith
  rw [Real.rpow_add hr, Real.rpow_one]
  rcases le_total |s.im| 2 with hsmall | hlarge
  · exact (hD s ⟨⟨hs.ge, hs.le⟩, abs_le.mp hsmall⟩).trans
      (hd.trans (le_mul_of_one_le_left hr.le (Real.one_le_rpow (by linarith) hA)))
  have hne : s ≠ 1 := by intro e; norm_num [e] at hlarge
  have hnorm : 1 ≤ ‖s - 1‖ := by
    have := Complex.abs_im_le_norm (s - 1)
    simp only [Complex.sub_im, Complex.one_im, sub_zero] at this
    linarith
  have hbound := h s hs.ge hs.le hlarge
  rw [riemannZeta_eq_inv_sub_mul hne, mul_inv_rev, inv_inv, norm_mul] at hbound
  exact (le_mul_of_one_le_right (norm_nonneg _) hnorm).trans (hbound.trans (by
    rw [mul_comm C]; gcongr))

/-- The pole-removed zeta function stays away from zero just to the left of the line. -/
private lemma strip_bound {R P δ : ℝ} (hR : 2 ≤ R) (hP : 1 ≤ P)
    (hd : 80 * R ^ 2 ≤ P) (hδ : δ = 1 / (4 * P ^ 2))
    (hline : ∀ s : ℂ, s.re = 1 → |s.im| ≤ R → ‖(riemannZeta₁ s)⁻¹‖ ≤ P)
    {s : ℂ} (hs : 3 / 4 ≤ s.re) (hs' : s.re ≤ 1) (hi : |s.im| ≤ R) (hw : 1 - s.re ≤ δ) :
    1 / (2 * P) ≤ ‖riemannZeta₁ s‖ := by
  let u := s + ((1 - s.re : ℝ) : ℂ)
  have hre : u.re = 1 := by simp [u]
  have him : u.im = s.im := by simp [u]
  have hp : 0 < P := by linarith
  have hm : ‖riemannZeta₁ u - riemannZeta₁ s‖ ≤ P * ‖u - s‖ := by
    refine Convex.norm_image_sub_le_of_norm_deriv_le (fun z _ => differentiable_riemannZeta₁ z)
      (fun z hz => ?_) (convex_segment s u) (left_mem_segment ℝ s u) (right_mem_segment ℝ s u)
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
    apply le_trans _ hd
    apply derivative_bound hR <;>
      simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero,
        hre, him]
    · nlinarith
    · nlinarith
    · rwa [← add_mul, hab, one_mul]
  have hlo : 1 / P ≤ ‖riemannZeta₁ u‖ := by
    have h := hline u hre (by rwa [him])
    rw [norm_inv, ← one_div, div_le_iff₀ (norm_pos_iff.mpr
      (riemannZeta₁_ne_zero_of_one_le_re hre.ge)), mul_comm] at h
    exact (div_le_iff₀ hp).mpr h
  have he : ‖u - s‖ ≤ δ := by
    dsimp only [u]
    rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hs')]
    exact hw
  have ht := hm.trans (mul_le_mul_of_nonneg_left he hp.le)
  rw [hδ, show P * (1 / (4 * P ^ 2)) = 1 / (4 * P) by field_simp] at ht
  have heq : 1 / P = 1 / (2 * P) + 2 * (1 / (4 * P)) := by ring
  linarith [norm_sub_norm_le (riemannZeta₁ u) (riemannZeta₁ s), norm_nonneg (riemannZeta₁ u -
    riemannZeta₁ s)]

private lemma continuation_bound {R P δ : ℝ} (hR : 2 ≤ R) (hP : 1 ≤ P)
    (hd : 80 * R ^ 2 ≤ P) (hδ : δ = 1 / (4 * P ^ 2))
    (hline : ∀ s : ℂ, s.re = 1 → |s.im| ≤ R → ‖(riemannZeta₁ s)⁻¹‖ ≤ P)
    (hc : ∀ s : ℂ, 3 / 4 ≤ s.re → ‖logDirichletCorrection s‖ ≤ P)
    {z : ℂ} (hl : -δ ≤ z.re) (hr : z.re ≤ 0) (hi : |z.im| ≤ R) :
    AnalyticAt ℂ normalizedThetaErrorContinuation z ∧
      ‖normalizedThetaErrorContinuation z‖ ≤ 8 * P ^ 2 := by
  have hp : 0 < P := by linarith
  have hsmall : δ ≤ 1 / 4 := by
    rw [hδ, div_le_iff₀ (by positivity)]; nlinarith
  have hs : 3 / 4 ≤ (z + 1).re := by simp; linarith
  have hs' : (z + 1).re ≤ 1 := by simpa
  have him : |(z + 1).im| ≤ R := by simpa
  have hz := strip_bound hR hP hd hδ hline hs hs' him (by simp; linarith)
  have hn := lt_of_lt_of_le (by positivity : 0 < 1 / (2 * P)) hz
  have he : 3 / 4 ≤ ‖z + 1‖ := hs.trans (Complex.re_le_norm _)
  have he' : 0 < ‖z + 1‖ := by linarith
  unfold normalizedThetaErrorContinuation shiftedLogDirichletContinuation logDirichletContinuation
  constructor
  · have hζ : AnalyticAt ℂ riemannZeta₁ (z + 1) :=
      differentiable_riemannZeta₁.differentiableOn.analyticOnNhd isOpen_univ _ (mem_univ _)
    have hcorr := logDirichletCorrection_analyticOn (z + 1) (show 1 / 2 < (z + 1).re by linarith)
    have hshift : AnalyticAt ℂ (fun w : ℂ => w + 1) z := analyticAt_id.add analyticAt_const
    have ha := ((hζ.deriv.div hζ (norm_pos_iff.mp hn)).neg.sub hcorr).comp
      (f := fun w : ℂ => w + 1) hshift
    exact (ha.sub analyticAt_const).div hshift (norm_pos_iff.mp he')
  · rw [norm_div, div_le_iff₀ he']
    have hb : ‖deriv riemannZeta₁ (z + 1) / riemannZeta₁ (z + 1)‖ ≤ 2 * P ^ 2 := by
      rw [norm_div]
      exact (div_le_div₀ (by positivity) ((derivative_bound hR hs hs' him).trans hd)
        (by positivity) hz).trans_eq (by field_simp)
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    apply le_trans (add_le_add_left (norm_sub_le _ _) 1)
    rw [norm_neg]
    nlinarith [hc _ hs, mul_le_mul_of_nonneg_left he (sq_nonneg P)]

private lemma kernel_bound {R P δ : ℝ} (hR : 2 ≤ R) (hP : 1 ≤ P)
    (hδ : δ = 1 / (4 * P ^ 2)) {z : ℂ} (hl : -δ ≤ z.re) (hr : z.re ≤ 0)
    (hi : |z.im| ≤ R) (he : z.re = -δ ∨ |z.im| = R)
    (hg : ‖normalizedThetaErrorContinuation z‖ ≤ 8 * P ^ 2) :
    ‖normalizedThetaErrorContinuation z * ((1 + z ^ 2 / (R : ℂ) ^ 2) / z)‖ ≤ 160 * P ^ 4 := by
  have hp : 0 < P := by linarith
  have hd : 0 < δ := by rw [hδ]; positivity
  have hd' : δ ≤ R := by
    have : δ ≤ 1 := by rw [hδ, div_le_one₀ (by positivity)]; nlinarith
    linarith
  have hz : δ ≤ ‖z‖ := by
    rcases he with h | h
    · simpa [h, abs_of_pos hd] using Complex.abs_re_le_norm z
    · exact hd'.trans (h ▸ Complex.abs_im_le_norm z)
  have hzu : ‖z‖ ≤ 2 * R := by
    have h := Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_nonpos hr] at h
    linarith
  have hFrac : ‖z ^ 2 / (R : ℂ) ^ 2‖ ≤ 4 := by
    rw [norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      div_le_iff₀ (by positivity)]
    nlinarith [pow_le_pow_left₀ (norm_nonneg z) hzu 2]
  rw [norm_mul, norm_div]
  have hnum := (norm_add_le (1 : ℂ) (z ^ 2 / (R : ℂ) ^ 2)).trans
    (add_le_add (norm_one.trans_le le_rfl) hFrac)
  calc
    _ ≤ 8 * P ^ 2 * ((1 + 4) / δ) := by gcongr
    _ = _ := by rw [hδ, div_div_eq_mul_div]; ring

private lemma remainder_bound {R P U : ℝ} (hR : 2 ≤ R) (hP : R ≤ P) (hU : P ^ 8 ≤ U) :
    2 * (160 * P ^ 4) / U + 2 * R * (160 * P ^ 4) * Real.exp (-(1 / (4 * P ^ 2)) * U) ≤
      1600 / R := by
  have hp : 1 ≤ P := by linarith
  have hu : 0 < U := lt_of_lt_of_le (by positivity) hU
  have he : Real.exp (-(1 / (4 * P ^ 2)) * U) ≤ 4 * P ^ 2 / U := by
    rw [neg_mul, Real.exp_neg, ← one_div, div_le_div_iff₀ (by positivity) hu]
    have h := Real.add_one_le_exp (1 / (4 * P ^ 2) * U)
    rw [one_mul]
    calc
      _ = 4 * P ^ 2 * (1 / (4 * P ^ 2) * U) := by field_simp
      _ ≤ _ := by gcongr; linarith
  calc
    _ ≤ 2 * (160 * P ^ 4) / U + 2 * R * (160 * P ^ 4) * (4 * P ^ 2 / U) := by gcongr
    _ = (320 * P ^ 4 + 1280 * R * P ^ 6) / U := by ring
    _ ≤ 1600 / R := by
      rw [div_le_div_iff₀ hu (by linarith : 0 < R)]
      calc
        _ ≤ (320 * P ^ 4 + 1280 * P * P ^ 6) * P := by gcongr
        _ = 320 * P ^ 5 + 1280 * P ^ 8 := by ring
        _ ≤ _ := by linarith [pow_le_pow_right₀ hp (show 5 ≤ (8 : ℕ) by decide)]

private noncomputable def integralH (T : ℝ) := ∫ t in (0 : ℝ)..T, normalizedThetaError t

/-- A single contour works throughout a short interval about `T`. -/
private lemma integral_bound : ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ U : ℝ, T - 1 ≤ U →
    |(normalizedThetaErrorContinuation 0).re - integralH U| ≤ C / Real.log T ^ 2 := by
  obtain ⟨a, ha, hline⟩ := line_bound
  obtain ⟨D, hD⟩ := logDirichletCorrection_bounded (σ := 3 / 4) (by norm_num)
  let B := Real.log 4 + 1
  have hB : 0 < B := by unfold B; linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
  refine ⟨20 * B + 1600, by positivity, ?_⟩
  have hlim : Tendsto (fun T : ℝ => Real.log T ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp Real.tendsto_log_atTop
  have hsmall := isLittleO_log_rpow_rpow_atTop (2 * (a + 3) * 8) (by norm_num : (0 : ℝ) < 1)
  filter_upwards [hlim.eventually hline, hlim.eventually_ge_atTop 80, hlim.eventually_ge_atTop D,
    eventually_ge_atTop 2, Real.tendsto_log_atTop.eventually_ge_atTop 1,
    hsmall.bound (by norm_num : (0 : ℝ) < 1 / 2)] with T hl hR hD' hT hlog hs U hU
  let R := Real.log T ^ 2
  let P := R ^ (a + 3)
  let δ := 1 / (4 * P ^ 2)
  have hr : 2 ≤ R := by unfold R; linarith
  have hr' : 1 ≤ R := by linarith
  have hd : 80 * R ^ 2 ≤ P := by
    calc
      _ ≤ R * R ^ 2 := by gcongr
      _ = R ^ (3 : ℝ) := by rw [Real.rpow_ofNat]; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hr' (by linarith)
  have hP : R ≤ P := by nlinarith
  have hp : 1 ≤ P := hr'.trans hP
  have hδ : 0 < δ := by unfold δ; positivity
  have hδR : δ < R := by
    have : δ ≤ 1 := by unfold δ; rw [div_le_one₀ (by positivity)]; nlinarith
    linarith
  have hu : P ^ 8 ≤ U := by
    have hlog' : 0 ≤ Real.log T := by linarith
    rw [Real.rpow_one, Real.norm_of_nonneg (Real.rpow_nonneg hlog' _),
      Real.norm_of_nonneg (by linarith : 0 ≤ T)] at hs
    rw [Real.rpow_mul hlog', Real.rpow_mul hlog', Real.rpow_ofNat, Real.rpow_ofNat] at hs
    exact hs.trans (by linarith)
  have hleft := @continuation_bound R P δ hr hp hd rfl
    (fun s h1 h2 => (hl s h1 h2).trans (Real.rpow_le_rpow_of_exponent_le hr' (by linarith)))
    (fun s h1 => (hD s h1).trans (hD'.trans hP))
  have h := newman_tauberian_bound (fun t => (normalizedThetaError t : ℂ)) B
    (Complex.measurable_ofReal.comp measurable_normalizedThetaError).aestronglyMeasurable hB.le
    (fun t _ => by simpa [B] using abs_normalizedThetaError_le t)
    normalizedThetaErrorContinuation hasLaplace_normalizedThetaError R δ (160 * P ^ 4) U
    hδ hδR (by positivity) (by linarith)
    (fun z hz _ hi => (le_total z.re 0).elim (fun h => (hleft hz h hi).1)
      (fun h => normalizedThetaErrorContinuation_analyticOn z h))
    (fun z hz hz' hi he => kernel_bound hr hp rfl hz hz' hi he (hleft hz hz' hi).2)
  rw [intervalIntegral.integral_ofReal, add_assoc] at h
  let w := normalizedThetaErrorContinuation 0 - (integralH U : ℂ)
  exact (Complex.abs_re_le_norm w).trans ((le_mul_of_one_le_left (norm_nonneg w)
    (show 1 ≤ 2 * Real.pi by linarith [Real.two_le_pi])).trans (h.trans
      ((add_le_add_right (remainder_bound hr hP hu) _).trans_eq (by rw [add_div]))))

/-- For all real endpoints `a` and `b`, the normalized Chebyshev error
`θ(exp t) exp(−t) − 1` is Lebesgue integrable on the interval from `a` to `b`. -/
public lemma integrableH (a b : ℝ) : IntervalIntegrable normalizedThetaError volume a b := by
  rw [intervalIntegrable_iff]
  exact (integrableOn_const (C := Real.log 4 + 1) measure_Ioc_lt_top.ne).mono'
    measurable_normalizedThetaError.aestronglyMeasurable
    (ae_of_all _ fun x => by simpa using abs_normalizedThetaError_le x)

/-- For real `s ≤ t`, the normalized Chebyshev error satisfies
`normalizedThetaError s ≤ normalizedThetaError t + log 4 * (t - s)`. -/
public lemma slow_decrease {s t : ℝ} (hst : s ≤ t) :
    normalizedThetaError s ≤ normalizedThetaError t + Real.log 4 * (t - s) := by
  have he : theta (Real.exp s) * Real.exp (-s) ≤ Real.log 4 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    exact theta_le_log4_mul_x (Real.exp_pos _).le
  have hf := mul_le_mul_of_nonneg_right (theta_mono (Real.exp_le_exp.mpr hst))
    (Real.exp_pos (-t)).le
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (s - t))
    (mul_nonneg (theta_nonneg (Real.exp s)) (Real.exp_pos (-s)).le)
  rw [mul_assoc _ _ (Real.exp _), ← Real.exp_add, show -s + (s - t) = -t by ring] at h
  unfold normalizedThetaError
  linarith [mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hst)]

private lemma mean_bounds (a b : ℝ) (hab : a ≤ b) :
    (b - a) * (normalizedThetaError a - Real.log 4 * (b - a)) ≤ integralH b - integralH a ∧
    integralH b - integralH a ≤ (b - a) * (normalizedThetaError b + Real.log 4 * (b - a)) := by
  have hlog := Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)
  unfold integralH
  rw [intervalIntegral.integral_interval_sub_left (integrableH 0 b) (integrableH 0 a)]
  constructor
  · have h := intervalIntegral.integral_mono_on hab (intervalIntegrable_const
      (c := normalizedThetaError a - Real.log 4 * (b - a))) (integrableH a b)
      (fun x hx => by linarith [slow_decrease hx.1, mul_le_mul_of_nonneg_left hx.2 hlog])
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using h
  · have h := intervalIntegral.integral_mono_on hab (integrableH a b) (intervalIntegrable_const
      (c := normalizedThetaError b + Real.log 4 * (b - a)))
      (fun x hx => by linarith [slow_decrease hx.2, mul_le_mul_of_nonneg_left hx.1 hlog])
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using h

private lemma point_bound : ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
    |normalizedThetaError T| ≤ C / Real.log T := by
  obtain ⟨C, hC, hint⟩ := integral_bound
  refine ⟨2 * C + Real.log 4, by positivity, ?_⟩
  filter_upwards [hint, Real.tendsto_log_atTop.eventually_ge_atTop 1] with T h hT
  let d := 1 / Real.log T
  have hd : 0 < d := by unfold d; positivity
  have hd' : d ≤ 1 := one_div_le_one_div_of_le zero_lt_one hT |>.trans_eq (one_div_one)
  have h₀ := abs_le.mp (h T (by linarith))
  have h₁ := abs_le.mp (h (T + d) (by linarith))
  have h₂ := abs_le.mp (h (T - d) (by linarith))
  have hu := (mean_bounds T (T + d) (by linarith)).1
  have hl := (mean_bounds (T - d) T (by linarith)).2
  rw [add_sub_cancel_left] at hu
  rw [sub_sub_cancel] at hl
  have he : C / Real.log T ^ 2 = C * d ^ 2 := by unfold d; ring
  rw [← mul_one_div, ← mul_le_mul_iff_right₀ hd, ← abs_of_pos hd, ← abs_mul,
    abs_of_pos hd, abs_le]
  change -(d * ((2 * C + Real.log 4) * d)) ≤ _ ∧ _ ≤ d * ((2 * C + Real.log 4) * d)
  constructor <;> linarith

end ThetaEstimate

/-- As `x` tends to infinity, Chebyshev's function `θ(x) = ∑_{p ≤ x} log p` differs from `x`
by `O(x / log log x)`. -/
public theorem theta_sub_isBigO_div_log_log :
    (fun x : ℝ => theta x - x) =O[atTop] fun x => x / Real.log (Real.log x) := by
  obtain ⟨C, hC, h⟩ := ThetaEstimate.point_bound
  apply IsBigO.of_bound C
  filter_upwards [Real.tendsto_log_atTop.eventually h, eventually_gt_atTop 0,
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_gt_atTop 0] with x hx hx' hp
  change 0 < Real.log (Real.log x) at hp
  rw [normalizedThetaError, Real.exp_neg, Real.exp_log hx', ← div_eq_mul_inv,
    div_sub_one hx'.ne', abs_div, abs_of_pos hx', div_le_iff₀ hx'] at hx
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : 0 ≤ x / Real.log (Real.log x))]
  exact hx.trans_eq (by ring)

end MetaMathlibExt
