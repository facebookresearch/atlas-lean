/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.AlmostPrime
public import Mathlib.Data.Nat.Nth
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.PrimeCounting
public import MathlibExt.NumberTheory.AlmostPrimeIndex
public import MathlibExt.NumberTheory.PrimeCounting.LandauAlmostPrimeAsymptotic
public import MathlibExt.NumberTheory.PrimeCounting.AlmostPrimeUniformUpperBound
public import MathlibExt.NumberTheory.PrimeCounting.DusartMertensReciprocalSumDefs

import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.AbelSummation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.Analysis.LaplaceTransform.NewmanTauberian
import MathlibExt.NumberTheory.LSeries.InvRiemannZetaGrowth
import MathlibExt.NumberTheory.PrimeCounting.MertensSecondTheorem
import MathlibExt.NumberTheory.PrimeCounting.NormalizedThetaError
import MathlibExt.NumberTheory.RobinKanekoLagariasExistsBoundMulProdSqLtExpEulerMascheroniMulLogLog

/-!
# The reciprocal logarithm of the semiprime count

`MetaMathlibExt.inv_log_semiprime_count_asymptotic` expands the reciprocal logarithm of the
semiprime count through the Meissel–Mertens correction. The error is of order
`1 / (log x ^ 2 * log (log x) ^ 2)`.

Paul Kinlaw, Megan Triplett, and William Tripp, *Almost Primes of Almost Prime Index*,
INTEGERS 24 (2024), Article A99, Lemma 6.
-/

open Filter Asymptotics Topology Real
open scoped BigOperators

namespace MetaMathlibExt

private noncomputable abbrev loglog (x : ℝ) := log (log x)

section Theta

open Chebyshev Nat.Primes MeasureTheory

private lemma zetaRegular_bounds :
    ∃ m : ℕ, ∀ᶠ R : ℝ in atTop, (∀ w : ℂ, w.re = 1 → |w.im| ≤ R →
      ‖(riemannZeta₁ w)⁻¹‖ ≤ R ^ m) ∧
      (∀ w : ℂ, 3 / 4 ≤ w.re → w.re ≤ 1 → |w.im| ≤ R →
        ‖deriv riemannZeta₁ w‖ ≤ R ^ m) ∧
      (∀ w : ℂ, 3 / 4 ≤ w.re → ‖logDirichletCorrection w‖ ≤ R ^ m) := by
  obtain ⟨C, a, hC, ha, hz⟩ := exists_norm_inv_riemannZeta_le_rpow 1
  obtain ⟨D, hD⟩ := logDirichletCorrection_bounded (σ := 3 / 4) (by norm_num)
  have hcompact : IsCompact (Set.Icc (1 : ℝ) 1 ×ℂ Set.Icc (-2 : ℝ) 2) :=
    isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨K, hK⟩ := hcompact.exists_bound_of_continuousOn
    (differentiable_riemannZeta₁.continuous.continuousOn.inv₀ fun w hw =>
      riemannZeta₁_ne_zero_of_one_le_re hw.1.1)
  let m := ⌈a⌉₊ + 4
  refine ⟨m, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ), eventually_ge_atTop C,
    eventually_ge_atTop D, eventually_ge_atTop K, eventually_ge_atTop (1000 : ℝ)]
    with R hR hCR hDR hKR hbig
  have hR₁ : 1 ≤ R := by linarith
  have hRm : R ≤ R ^ m := by
    conv_lhs => rw [← pow_one R]
    exact pow_le_pow_right₀ hR₁ (by dsimp [m]; omega)
  refine ⟨?_, ?_, fun w hw => (hD w hw).trans (hDR.trans hRm)⟩
  · intro w hw hi
    by_cases hsmall : |w.im| ≤ 2
    · exact (hK w ⟨⟨hw.ge, hw.le⟩, abs_le.mp hsmall⟩).trans (hKR.trans hRm)
    · have hw₀ : w ≠ 1 := by intro e; simp [e] at hsmall
      have hw₁ : 1 ≤ ‖w - 1‖ := by
        have := Complex.abs_im_le_norm (w - 1)
        simp only [Complex.sub_im, Complex.one_im, sub_zero] at this
        linarith
      have h := hz w hw.ge hw.le (le_of_not_ge hsmall)
      rw [riemannZeta_eq_inv_sub_mul hw₀, mul_inv_rev, inv_inv, norm_mul] at h
      calc
        ‖(riemannZeta₁ w)⁻¹‖ ≤ C * |w.im| ^ a :=
          (le_mul_of_one_le_right (norm_nonneg _) hw₁).trans h
        _ ≤ R * R ^ (⌈a⌉₊ : ℝ) := by
          gcongr
          exact (rpow_le_rpow (abs_nonneg _) hi ha).trans
            (rpow_le_rpow_of_exponent_le hR₁ (Nat.le_ceil a))
        _ ≤ R ^ m := by
          rw [rpow_natCast, ← pow_succ']
          exact pow_le_pow_right₀ hR₁ (by dsimp [m]; omega)
  · intro w hlo hhi him
    have hd : DiffContOnCl ℂ riemannZeta₁ (Metric.ball w (1 / 4)) :=
      differentiable_riemannZeta₁.differentiableOn.diffContOnCl
    have hb := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      (C := 100 * R ^ 2) (R := 1 / 4) (by norm_num) hd
    have hb' : ‖deriv riemannZeta₁ w‖ ≤ 100 * R ^ 2 / (1 / 4) := by
      apply hb
      intro z hz'
      rw [Metric.mem_sphere, dist_eq_norm] at hz'
      have hrez := Complex.abs_re_le_norm (z - w)
      have hnorm := Complex.norm_le_abs_re_add_abs_im w
      rw [Complex.sub_re, hz'] at hrez
      have hzRe : 1 / 2 ≤ z.re := by linarith [(abs_le.mp hrez).1]
      have hwNorm : ‖w‖ ≤ 1 + R := by
        rw [abs_of_nonneg (by linarith : 0 ≤ w.re)] at hnorm
        linarith
      have hzNorm : ‖z‖ ≤ R + 2 := by
        have hh := norm_sub_le_norm_sub_add_norm_sub z w 0
        simp only [sub_zero, hz'] at hh
        linarith
      by_cases hzone : z = 1
      · rw [hzone, riemannZeta₁_one, norm_one]
        nlinarith
      · have he : riemannZeta₁ z = (z - 1) * riemannZeta z := by
          rw [riemannZeta_eq_inv_sub_mul hzone, ← mul_assoc,
            mul_inv_cancel₀ (sub_ne_zero.mpr hzone), one_mul]
        have ht : ‖z - 1‖ ≤ R + 3 := by linarith [norm_sub_le z (1 : ℂ), norm_one (α := ℂ)]
        have hv : ‖z‖ / z.re ≤ 2 * (R + 2) := by
          rw [div_le_iff₀ (by linarith : 0 < z.re)]
          nlinarith
        rw [he, norm_mul]
        calc
          _ ≤ ‖z - 1‖ * (1 / ‖z - 1‖ + 1 + ‖z‖ / z.re) :=
            mul_le_mul_of_nonneg_left (norm_riemannZeta_le_of_re_pos (by linarith) hzone)
              (norm_nonneg _)
          _ = 1 + ‖z - 1‖ * (1 + ‖z‖ / z.re) := by
            have := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hzone)
            field_simp
            ring
          _ ≤ 1 + (R + 3) * (1 + 2 * (R + 2)) := by gcongr
          _ ≤ _ := by nlinarith
    refine hb'.trans ?_
    calc
      _ ≤ R ^ 4 := by nlinarith [mul_nonneg (sq_nonneg R) (show 0 ≤ R ^ 2 - 400 by nlinarith)]
      _ ≤ _ := pow_le_pow_right₀ hR₁ (by dsimp [m]; omega)

private lemma thetaContinuation_strip {R P : ℝ} (hP : 1 ≤ P)
    (hInv : ∀ w : ℂ, w.re = 1 → |w.im| ≤ R → ‖(riemannZeta₁ w)⁻¹‖ ≤ P)
    (hDeriv : ∀ w : ℂ, 3 / 4 ≤ w.re → w.re ≤ 1 → |w.im| ≤ R →
      ‖deriv riemannZeta₁ w‖ ≤ P)
    (hCorrection : ∀ w : ℂ, 3 / 4 ≤ w.re → ‖logDirichletCorrection w‖ ≤ P)
    (z : ℂ) (hl : -(4 * P ^ 2)⁻¹ ≤ z.re) (hr : z.re ≤ 0) (hi : |z.im| ≤ R) :
    AnalyticAt ℂ normalizedThetaErrorContinuation z ∧
      ‖normalizedThetaErrorContinuation z‖ ≤ 8 * P ^ 2 := by
  let s := z + 1
  let w := 1 + z.im * Complex.I
  have hδ : (4 * P ^ 2)⁻¹ ≤ 1 / 4 := by
    rw [← one_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hs : 3 / 4 ≤ s.re := by
    change 3 / 4 ≤ (z + 1).re
    rw [Complex.add_re, Complex.one_re]
    linarith
  have hs' : s.re ≤ 1 := by simp [s, hr]
  have hre : w.re = 1 := by simp [w, Complex.mul_re]
  have him : w.im = z.im := by simp [w, Complex.mul_im]
  have hsim : s.im = z.im := by simp [s]
  have hd : w - s = ((-z.re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [w, s, Complex.mul_re, Complex.mul_im]
  have hdiff : ‖riemannZeta₁ w - riemannZeta₁ s‖ ≤ P * ‖w - s‖ := by
    refine Convex.norm_image_sub_le_of_norm_deriv_le
      (fun u _ => differentiable_riemannZeta₁ u) (fun u hu => ?_)
      (convex_segment s w) (left_mem_segment ℝ s w) (right_mem_segment ℝ s w)
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hu
    apply hDeriv <;> simp only [Complex.add_re, Complex.add_im, Complex.real_smul,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      add_zero, hre, hsim, him]
    · nlinarith [mul_nonneg ha (sub_nonneg.mpr hs)]
    · nlinarith [mul_nonneg ha (sub_nonneg.mpr hs')]
    · rwa [← add_mul, hab, one_mul]
  have hInvw := hInv w hre (him ▸ hi)
  have hzw : 0 < ‖riemannZeta₁ w‖ :=
    norm_pos_iff.mpr (riemannZeta₁_ne_zero_of_one_le_re hre.ge)
  have hzw' : 1 / P ≤ ‖riemannZeta₁ w‖ := by
    rw [norm_inv, ← one_div, div_le_iff₀ hzw, mul_comm] at hInvw
    exact (div_le_iff₀ (by positivity)).mpr hInvw
  have hdist : ‖w - s‖ ≤ (4 * P ^ 2)⁻¹ := by
    rw [hd, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith
  have hzs : 1 / (2 * P) ≤ ‖riemannZeta₁ s‖ := by
    have he : P * (4 * P ^ 2)⁻¹ = 1 / (4 * P) := by field_simp
    have h := hdiff.trans (mul_le_mul_of_nonneg_left hdist (by positivity : 0 ≤ P))
    rw [he] at h
    linarith [norm_sub_norm_le (riemannZeta₁ w) (riemannZeta₁ s),
      show 1 / P = 4 * (1 / (4 * P)) by ring,
      show 1 / (2 * P) = 2 * (1 / (4 * P)) by ring,
      show 0 ≤ 1 / (4 * P) by positivity]
  have hsn : 3 / 4 ≤ ‖s‖ := hs.trans (Complex.re_le_norm _)
  have hsz : riemannZeta₁ s ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hzs)
  have hs0 : s ≠ 0 := norm_pos_iff.mp (by linarith)
  constructor
  · have hzeta : AnalyticAt ℂ riemannZeta₁ s :=
      differentiable_riemannZeta₁.differentiableOn.analyticOnNhd isOpen_univ _ (Set.mem_univ _)
    have hc := logDirichletCorrection_analyticOn s (by linarith : 1 / 2 < s.re)
    have ht : AnalyticAt ℂ (fun u : ℂ => u + 1) z := analyticAt_id.add analyticAt_const
    have ha := ((hzeta.deriv.div hzeta hsz).neg.sub hc).comp
      (f := fun u : ℂ => u + 1) ht
    exact (ha.sub analyticAt_const).div ht hs0
  · have hquot : ‖deriv riemannZeta₁ s / riemannZeta₁ s‖ ≤ 2 * P ^ 2 := by
      rw [norm_div]
      calc
        _ ≤ P / (1 / (2 * P)) := div_le_div₀ (by positivity)
          (hDeriv s hs hs' (hsim ▸ hi)) (by positivity) hzs
        _ = _ := by rw [div_div_eq_mul_div, div_one]; ring
    change ‖(- (deriv riemannZeta₁ s / riemannZeta₁ s) - logDirichletCorrection s - 1) / s‖ ≤ _
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hs0)]
    have hb := (norm_sub_le
      (- (deriv riemannZeta₁ s / riemannZeta₁ s) - logDirichletCorrection s) (1 : ℂ)).trans
        (add_le_add_left (norm_sub_le _ _) _)
    rw [norm_neg, norm_one] at hb
    nlinarith [hCorrection s hs, mul_nonneg (sq_nonneg P) (sub_nonneg.mpr hsn)]

private noncomputable abbrev thetaPrimitive (t : ℝ) :=
  ∫ u in (0 : ℝ)..t, normalizedThetaError u

private lemma thetaPrimitive_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ u : ℝ, T / 2 ≤ u →
      |thetaPrimitive u - (normalizedThetaErrorContinuation 0).re| ≤ C / log T ^ 4 := by
  obtain ⟨m, hm⟩ := zetaRegular_bounds
  let B := log 4 + 1
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨20 * B + 1600, by positivity, ?_⟩
  let R (T : ℝ) := log T ^ 4
  have hRlim : Tendsto R atTop atTop :=
    (tendsto_pow_atTop (by decide : 4 ≠ 0)).comp tendsto_log_atTop
  have hpow : (fun T : ℝ => log T ^ (4 * (8 * (m + 1)))) =o[atTop] fun T => T := by
    simpa only [rpow_natCast, rpow_one] using
      (isLittleO_log_rpow_rpow_atTop ((4 * (8 * (m + 1)) : ℕ) : ℝ) (by norm_num : 0 < (1 : ℝ)))
  filter_upwards [hRlim.eventually hm, hRlim.eventually_ge_atTop 2,
    eventually_gt_atTop (1 : ℝ), hpow.bound (by norm_num : 0 < (1 / 2 : ℝ))]
    with T ⟨hInv, hDeriv, hCorrection⟩ hR hT hpT u hu
  let P := R T ^ (m + 1)
  let δ := (4 * P ^ 2)⁻¹
  let M := 160 * P ^ 4
  have hrp : R T ≤ P := by
    dsimp only [P]
    conv_lhs => rw [← pow_one (R T)]
    exact pow_le_pow_right₀ (by linarith) (by omega)
  have hp : 1 ≤ P := by linarith
  have hmp : R T ^ m ≤ P := pow_le_pow_right₀ (by linarith) (by omega)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ' : δ ≤ 1 := by
    dsimp [δ]
    rw [← one_div, div_le_one₀ (by positivity)]
    nlinarith
  have hstrip := thetaContinuation_strip hp
    (fun w hw hi => (hInv w hw hi).trans hmp)
    (fun w hw hw' hi => (hDeriv w hw hw' hi).trans hmp)
    (fun w hw => (hCorrection w hw).trans hmp)
  have hkernel (z : ℂ) (hl : -δ ≤ z.re) (hr : z.re ≤ 0) (hi : |z.im| ≤ R T)
      (hz : z.re = -δ ∨ |z.im| = R T) :
      ‖normalizedThetaErrorContinuation z * ((1 + z ^ 2 / (R T : ℂ) ^ 2) / z)‖ ≤ M := by
    have hzlo : δ ≤ ‖z‖ := hz.elim
      (fun he => by simpa [he, abs_of_pos hδ] using Complex.abs_re_le_norm z)
      (fun he => (by linarith : δ ≤ R T).trans (he ▸ Complex.abs_im_le_norm z))
    have hzhi : ‖z‖ ≤ 2 * R T := by
      have h := Complex.norm_le_abs_re_add_abs_im z
      rw [abs_of_nonpos hr] at h
      linarith
    have hratio : ‖z ^ 2 / (R T : ℂ) ^ 2‖ ≤ 4 := by
      rw [norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        div_le_iff₀ (by positivity : 0 < R T ^ 2)]
      nlinarith [pow_le_pow_left₀ (norm_nonneg z) hzhi 2]
    rw [norm_mul, norm_div]
    calc
      _ ≤ (8 * P ^ 2) * (5 / δ) := mul_le_mul
        (hstrip z hl hr hi).2 (div_le_div₀ (by norm_num)
          ((norm_add_le _ _).trans (by rw [norm_one]; linarith)) hδ hzlo)
        (by positivity) (by positivity)
      _ = M := by dsimp [δ, M]; rw [div_inv_eq_mul]; ring
  have hU : P ^ 8 ≤ u := by
    rw [Real.norm_of_nonneg (pow_nonneg (log_nonneg hT.le) _),
      Real.norm_of_nonneg (zero_lt_one.trans hT).le] at hpT
    have hPT : P ^ 8 ≤ T / 2 := by
      have he : P ^ 8 = log T ^ (4 * (8 * (m + 1))) := by
        dsimp only [P, R]
        rw [← pow_mul, ← pow_mul]
        congr 1
        ac_rfl
      rw [he]
      simpa only [one_div_mul_eq_div] using hpT
    exact hPT.trans hu
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hU
  have hexp : exp (-δ * u) ≤ 4 * P ^ 2 / u := by
    have h := add_one_le_exp (δ * u)
    rw [neg_mul, exp_neg, ← one_div, div_le_div_iff₀ (exp_pos _) hu0, one_mul]
    calc
      u = (4 * P ^ 2) * (δ * u) := by dsimp [δ]; field_simp
      _ ≤ 4 * P ^ 2 * exp (δ * u) := by gcongr; linarith
  have htail : 2 * M / u + 2 * R T * M * exp (-δ * u) ≤ 1600 / R T := by
    calc
      _ ≤ 2 * M / u + 2 * R T * M * (4 * P ^ 2 / u) := by gcongr
      _ = (320 * P ^ 4 + 1280 * R T * P ^ 6) / u := by dsimp [M]; ring
      _ ≤ _ := by
        rw [div_le_div_iff₀ hu0 (by linarith : 0 < R T)]
        calc
          _ ≤ (320 * P ^ 4 + 1280 * P * P ^ 6) * P := by gcongr
          _ ≤ 1600 * P ^ 8 := by
            nlinarith [pow_le_pow_right₀ hp (by decide : 5 ≤ (8 : ℕ))]
          _ ≤ 1600 * u := by gcongr
  have h := newman_tauberian_bound (fun t => (normalizedThetaError t : ℂ)) B
    (Complex.measurable_ofReal.comp measurable_normalizedThetaError).aestronglyMeasurable hB.le
    (fun t _ => by simpa [B] using abs_normalizedThetaError_le t)
    normalizedThetaErrorContinuation hasLaplace_normalizedThetaError (R T) δ M u
    hδ (by linarith) (by dsimp [M]; positivity) hu0
    (fun z hl _ hi => if hr : 0 ≤ z.re then normalizedThetaErrorContinuation_analyticOn z hr
      else (hstrip z hl (le_of_not_ge hr) hi).1) hkernel
  rw [intervalIntegral.integral_ofReal, add_assoc] at h
  have hre := Complex.abs_re_le_norm
    (normalizedThetaErrorContinuation 0 - (thetaPrimitive u : ℂ))
  simp only [Complex.sub_re, Complex.ofReal_re] at hre
  rw [abs_sub_comm] at hre
  exact hre.trans ((le_mul_of_one_le_left (norm_nonneg _)
    (by linarith [Real.two_le_pi] : 1 ≤ 2 * π)).trans
      (h.trans ((add_le_add_right htail (20 * B / R T)).trans_eq
        (add_div (20 * B) 1600 (R T)).symm)))

private lemma normalizedThetaError_shift {s t : ℝ} (hst : s ≤ t) :
    normalizedThetaError s - normalizedThetaError t ≤ log 4 * (t - s) := by
  have hθ := theta_mono (exp_le_exp.mpr hst)
  have hnon := theta_nonneg (exp s)
  have hupper := theta_le_log4_mul_x (exp_pos s).le
  have hkey : theta (exp s) * exp (-s) ≤ log 4 := by
    rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos s)]
    exact hupper
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (s - t))
    (mul_nonneg hnon (exp_pos (-s)).le)
  rw [mul_assoc (theta (exp s)) (exp (-s)) (exp (s - t)), ← exp_add,
    (by ring : -s + (s - t) = -t)] at h
  have h' := mul_le_mul_of_nonneg_right hθ (exp_pos (-t)).le
  unfold normalizedThetaError
  nlinarith [mul_le_mul_of_nonneg_right hkey (sub_nonneg.mpr hst)]

private lemma thetaError_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, |theta x - x| ≤ C * x / loglog x ^ 2 := by
  obtain ⟨C, hC, hF⟩ := thetaPrimitive_bound
  refine ⟨2 * C + log 4, by positivity, ?_⟩
  filter_upwards [tendsto_log_atTop.eventually hF, tendsto_log_atTop.eventually_ge_atTop 2,
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop 1,
    eventually_gt_atTop (1 : ℝ)] with x hx hT hL hx₁
  let T := log x
  let d := (log T ^ 2)⁻¹
  have hL' : 1 ≤ log T := hL
  have hd : 0 < d := by dsimp [d]; positivity
  have hd₁ : d ≤ 1 := by dsimp [d]; rw [← one_div, div_le_one₀ (by positivity)]; nlinarith
  have hint (a b : ℝ) : IntervalIntegrable normalizedThetaError volume a b := by
    rw [intervalIntegrable_iff]
    exact (integrableOn_const (C := log 4 + 1) measure_Ioc_lt_top.ne).mono'
      measurable_normalizedThetaError.aestronglyMeasurable
      (ae_of_all _ fun t => by simpa using abs_normalizedThetaError_le t)
  have hdiff (a b : ℝ) (ha : T / 2 ≤ a) (hb : T / 2 ≤ b) :
      |∫ t in a..b, normalizedThetaError t| ≤ 2 * C / log T ^ 4 := by
    rw [← intervalIntegral.integral_interval_sub_left (hint 0 b) (hint 0 a)]
    change |thetaPrimitive b - thetaPrimitive a| ≤ _
    have hb' := hx b hb
    have ha' := hx a ha
    change |thetaPrimitive b - _| ≤ C / log T ^ 4 at hb'
    change |thetaPrimitive a - _| ≤ C / log T ^ 4 at ha'
    have h := abs_sub_le (thetaPrimitive b) (normalizedThetaErrorContinuation 0).re
      (thetaPrimitive a)
    rw [abs_sub_comm (normalizedThetaErrorContinuation 0).re] at h
    exact (h.trans (add_le_add hb' ha')).trans_eq (by ring)
  have hfg := fun a b (hab : a ≤ b) (e : ℝ) =>
    intervalIntegral.integral_mono_on hab (intervalIntegrable_const (c := e)) (hint a b)
  have hhi := hfg T (T + d) (by linarith) (normalizedThetaError T - log 4 * d)
    (fun t ht => by
      linarith [normalizedThetaError_shift ht.1,
        mul_le_mul_of_nonneg_left ht.2 (log_nonneg (by norm_num : (1 : ℝ) ≤ 4))])
  have hlo := intervalIntegral.integral_mono_on (by linarith : T - d ≤ T)
    (hint (T - d) T) (intervalIntegrable_const (c := normalizedThetaError T + log 4 * d))
    (fun t ht => by
      linarith [normalizedThetaError_shift ht.2,
        mul_le_mul_of_nonneg_left ht.1 (log_nonneg (by norm_num : (1 : ℝ) ≤ 4))])
  simp only [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left,
    sub_sub_cancel] at hhi hlo
  have he : 2 * C / log T ^ 4 = d * (2 * C * d) := by dsimp [d]; ring
  have hup := hhi.trans ((le_abs_self _).trans (hdiff T (T + d) (by linarith) (by linarith)))
  have hlow := (neg_le_of_abs_le (hdiff (T - d) T (by linarith) (by linarith))).trans hlo
  rw [he, ← neg_mul, mul_comm (-d)] at hlow
  have hnorm : |normalizedThetaError T| ≤ (2 * C + log 4) * d := by
    rw [abs_le]
    rw [he] at hup
    have h₁ := (mul_le_mul_iff_right₀ hd).mp hup
    have h₂ : -(2 * C * d) ≤ normalizedThetaError T + log 4 * d := by
      apply (mul_le_mul_iff_right₀ hd).mp
      simpa only [mul_comm d, neg_mul, mul_neg] using hlow
    constructor <;> linarith
  have hx₀ := zero_lt_one.trans hx₁
  dsimp only [T] at hnorm
  rw [normalizedThetaError, exp_neg, exp_log hx₀, ← div_eq_mul_inv,
    div_sub_one hx₀.ne', abs_div, abs_of_pos hx₀, div_le_iff₀ hx₀] at hnorm
  exact hnorm.trans_eq (by dsimp [d, T, loglog]; ring)

end Theta

section PrimeReciprocals

open Finset MeasureTheory

private noncomputable abbrev primeMass (x : ℝ) :=
  ∑ p ∈ (⌊x⌋₊ : ℕ).primesLE, 1 / (p : ℝ)

private noncomputable abbrev primeCount (x : ℝ) : ℝ := Nat.primeCounting ⌊x⌋₊

private lemma loglog_atTop : Tendsto loglog atTop atTop := tendsto_log_atTop.comp tendsto_log_atTop

private lemma eventually_loglog_pow_le_log (k : ℕ) :
    ∀ᶠ x : ℝ in atTop, loglog x ^ k ≤ log x := by
  have h : (fun t : ℝ => log t ^ k) =o[atTop] fun t => t := by
    simpa only [rpow_natCast, rpow_one] using
      (isLittleO_log_rpow_rpow_atTop (k : ℝ) (by norm_num : 0 < (1 : ℝ)))
  filter_upwards [tendsto_log_atTop.eventually (h.bound one_pos),
    loglog_atTop.eventually_ge_atTop 0, tendsto_log_atTop.eventually_ge_atTop 0] with x h₁ h₂ h₃
  simpa [Real.norm_of_nonneg h₃, Real.norm_of_nonneg (pow_nonneg h₂ k), loglog] using h₁

private lemma primeCount_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      |primeCount x - x / log x| ≤ C * (x / (log x * loglog x ^ 2)) := by
  obtain ⟨A, hA, hpi⟩ := Chebyshev.primeCounting_sub_theta_div_log_isBigO.exists_pos
  obtain ⟨B, hB, hθ⟩ := thetaError_bound
  refine ⟨A + B, by positivity, ?_⟩
  filter_upwards [hpi.bound, hθ, eventually_gt_atTop (1 : ℝ), loglog_atTop.eventually_ge_atTop 1,
    eventually_loglog_pow_le_log 2] with x hp ht hx hl hsmall
  have hlog := log_pos hx
  have hL : 0 < loglog x := by linarith
  have hx0 := zero_lt_one.trans hx
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hp
  refine (abs_sub_le _ (Chebyshev.theta x / log x) _).trans ?_
  rw [← sub_div, abs_div, abs_of_pos hlog, add_mul]
  refine add_le_add (hp.trans ?_) ((div_le_div_of_nonneg_right ht hlog.le).trans_eq (by ring))
  gcongr
  simpa only [pow_two] using mul_le_mul_of_nonneg_left hsmall hlog.le

private lemma primeMass_eq_integral {x : ℝ} (hx : 1 ≤ x) :
    primeMass x = primeCount x / x + ∫ t in (1 : ℝ)..x, primeCount t / t ^ 2 := by
  let a : ℕ → ℝ := fun n => if n.Prime then 1 else 0
  have hcount (y : ℝ) :
      (∑ n ∈ Icc 0 ⌊y⌋₊, a n) = primeCount y := by
    change _ = (Nat.primeCounting ⌊y⌋₊ : ℝ)
    have hs : (Icc 0 ⌊y⌋₊).filter Nat.Prime = (range (⌊y⌋₊ + 1)).filter Nat.Prime := by
      ext n
      simp
    calc
      _ = ∑ n ∈ (Icc 0 ⌊y⌋₊).filter Nat.Prime, (1 : ℝ) := by
        rw [sum_filter]
      _ = ((⌊y⌋₊ + 1).primeCounting' : ℝ) := by
        rw [hs, Nat.primeCounting', Nat.count_eq_card_filter_range]
        simp
      _ = _ := rfl
  have hderiv (t : ℝ) (ht : t ∈ Set.Icc (1 : ℝ) x) :
      HasDerivAt (fun u : ℝ => u⁻¹) (-(t ^ 2)⁻¹) t :=
    hasDerivAt_inv (zero_lt_one.trans_le ht.1).ne'
  have hint : IntegrableOn (deriv (fun u : ℝ => u⁻¹)) (Set.Icc (1 : ℝ) x) := by
    rw [deriv_inv']
    apply ContinuousOn.integrableOn_Icc
    exact ((continuousOn_id.pow 2).inv₀
      (fun t (ht : t ∈ Set.Icc (1 : ℝ) x) => pow_ne_zero _ (zero_lt_one.trans_le ht.1).ne')).neg
  have ha : a 0 = 0 := ite_eq_right Nat.not_prime_zero
  have h := sum_mul_eq_sub_integral_mul₀ (f := fun t : ℝ => t⁻¹) a ha x
    (fun t ht => (hderiv t ht).differentiableAt) hint
  have hsum : (∑ n ∈ Icc 0 ⌊x⌋₊, (n : ℝ)⁻¹ * a n) = primeMass x := by
    change _ = ∑ n ∈ Nat.primesLE ⌊x⌋₊, 1 / (n : ℝ)
    rw [Nat.primesLE_eq_filter_Icc_zero, sum_filter]
    simp [a, mul_ite, one_div]
  rw [hsum, hcount] at h
  simpa only [hcount, deriv_inv', neg_mul, ← div_eq_inv_mul, integral_neg, sub_neg_eq_add,
    intervalIntegral.integral_of_le hx] using h

private lemma intervalIntegrable_primeCount_div (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    IntervalIntegrable (fun t => primeCount t / t ^ 2) volume u v := by
  have hmono : Monotone primeCount :=
    fun x y h => Nat.cast_le.mpr (Nat.monotone_primeCounting (Nat.floor_mono h))
  simp only [div_eq_mul_inv]
  apply hmono.intervalIntegrable.mul_continuousOn
  exact (continuousOn_id.pow 2).inv₀ (fun t ht =>
    pow_ne_zero 2 ((lt_min hu hv).trans_le ht.1).ne')

private lemma primeMass_error :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      |primeMass x - loglog x - meisselMertensConstant| ≤ C / loglog x := by
  obtain ⟨C, hC, hπ⟩ := primeCount_bound
  obtain ⟨a, ha⟩ := eventually_atTop.mp (hπ.and
    (tendsto_log_atTop.eventually_ge_atTop 1))
  refine ⟨2 * (1 + C) + C, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop a, eventually_gt_atTop (1 : ℝ),
    loglog_atTop.eventually_ge_atTop 1] with x hx hx₁ hLx
  have htail (y : ℝ) (hxy : x ≤ y) :
      |(primeMass x - loglog x) - (primeMass y - loglog y)| ≤
        (2 * (1 + C) + C) / loglog x := by
    have hx₀ := zero_lt_one.trans hx₁
    have hy₁ := hx₁.trans_le hxy
    have hy₀ := zero_lt_one.trans hy₁
    have hL (t : ℝ) (ht : x ≤ t) : loglog x ≤ loglog t :=
      log_le_log (log_pos hx₁) (log_le_log hx₀ ht)
    have hpt (t : ℝ) (ht : x ≤ t) : |primeCount t / t| ≤ (1 + C) / loglog x := by
      have ht₀ := hx₀.trans_le ht
      have ht₁ := hx₁.trans_le ht
      have hl := log_pos ht₁
      have hlt := hL t ht
      have hlog : loglog t ≤ log t := log_le_self hl.le
      have hLb : 1 ≤ loglog t := hLx.trans hlt
      have hden : loglog x ≤ log t * loglog t ^ 2 :=
        (hlt.trans hlog).trans (le_mul_of_one_le_right hl.le (one_le_pow₀ hLb))
      rw [abs_div, abs_of_pos ht₀, div_le_iff₀ ht₀]
      have hh := abs_sub_le (primeCount t) (t / log t) 0
      simp only [sub_zero, abs_of_pos (show 0 < t / log t by positivity)] at hh
      calc
        _ ≤ C * (t / (log t * loglog t ^ 2)) + t / log t :=
          hh.trans (add_le_add_left (ha t (hx.trans ht)).1 _)
        _ ≤ C * (t / loglog x) + t / loglog x :=
          add_le_add (mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left ht₀.le (by linarith) hden) hC.le)
            (div_le_div_of_nonneg_left ht₀.le (by linarith) (hlt.trans hlog))
        _ = _ := by ring
    have hderivL (t : ℝ) (ht : t ∈ Set.uIcc x y) :
        HasDerivAt loglog (1 / (t * log t)) t := by
      rw [Set.uIcc_of_le hxy] at ht
      have ht₁ := hx₁.trans_le ht.1
      change HasDerivAt (log ∘ log) _ t
      simpa [one_div, mul_inv, mul_comm] using
        (hasDerivAt_log (log_pos ht₁).ne').comp t (hasDerivAt_log
          (zero_lt_one.trans ht₁).ne')
    have hintL : IntervalIntegrable (fun t => 1 / (t * log t)) volume x y := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hxy]
      exact continuousOn_const.div (continuousOn_id.mul (continuousOn_id.log
        (fun t ht => (hx₀.trans_le ht.1).ne'))) (fun t ht =>
          mul_ne_zero (hx₀.trans_le ht.1).ne' (log_pos (hx₁.trans_le ht.1)).ne')
    have hderivInv (t : ℝ) (ht : t ∈ Set.uIcc x y) :
        HasDerivAt (fun t => -(C / loglog t)) (C / (t * log t * loglog t ^ 2)) t := by
      have hL' : 0 < loglog t := by
        rw [Set.uIcc_of_le hxy] at ht
        linarith [hL t ht.1]
      convert ((hasDerivAt_const t C).div (hderivL t ht) hL'.ne').neg using 1
      ring
    have hintInv : IntervalIntegrable (fun t => C / (t * log t * loglog t ^ 2)) volume x y := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hxy]
      have hlog : ContinuousOn log (Set.Icc x y) :=
        continuousOn_id.log fun t ht => (hx₀.trans_le ht.1).ne'
      exact continuousOn_const.div ((continuousOn_id.mul hlog).mul
        ((hlog.log fun t ht => (log_pos (hx₁.trans_le ht.1)).ne').pow _))
        (fun t ht => by
          have hLt : 0 < loglog t := by linarith [hL t ht.1]
          exact mul_ne_zero (mul_ne_zero (hx₀.trans_le ht.1).ne'
            (log_pos (hx₁.trans_le ht.1)).ne') (pow_ne_zero 2 hLt.ne'))
    have hdiff := (intervalIntegrable_primeCount_div x y hx₀ hy₀).sub hintL
    have hintabs : |∫ t in x..y, primeCount t / t ^ 2 - 1 / (t * log t)| ≤ C / loglog x := by
      calc
        _ ≤ ∫ t in x..y, C / (t * log t * loglog t ^ 2) := by
          refine (intervalIntegral.abs_integral_le_integral_abs hxy).trans
            (intervalIntegral.integral_mono_on hxy hdiff.abs hintInv ?_)
          intro t ht
          have ht₀ := hx₀.trans_le ht.1
          have hh := (ha t (hx.trans ht.1)).1
          calc
            _ = |primeCount t - t / log t| / t ^ 2 := by
              have hl := log_pos (hx₁.trans_le ht.1)
              have he : primeCount t / t ^ 2 - 1 / (t * log t) =
                  (primeCount t - t / log t) / t ^ 2 := by field_simp
              rw [he, abs_div, abs_of_pos (sq_pos_of_pos ht₀)]
            _ ≤ _ := (div_le_div_of_nonneg_right hh (sq_nonneg _)).trans_eq (by field_simp)
        _ = -(C / loglog y) - -(C / loglog x) :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt hderivInv hintInv
        _ ≤ _ := by
          have hyL : 0 < loglog y := by linarith [hL y hxy]
          linarith only [div_nonneg hC.le hyL.le]
    have hLdiff := intervalIntegral.integral_eq_sub_of_hasDerivAt hderivL hintL
    have hcap := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_primeCount_div 1 x one_pos hx₀)
      (intervalIntegrable_primeCount_div x y hx₀ hy₀)
    have hab : (primeMass y - loglog y) - (primeMass x - loglog x) =
        (primeCount y / y - primeCount x / x) +
          ∫ t in x..y, primeCount t / t ^ 2 - 1 / (t * log t) := by
      rw [primeMass_eq_integral hx₁.le, primeMass_eq_integral hy₁.le, ← hcap,
        intervalIntegral.integral_sub (intervalIntegrable_primeCount_div x y hx₀ hy₀) hintL, hLdiff]
      ring
    rw [abs_sub_comm, hab]
    refine (abs_add_le _ _).trans ?_
    have hd := abs_sub_le (primeCount y / y) 0 (primeCount x / x)
    simp only [sub_zero, zero_sub, abs_neg] at hd
    linarith only [hd, hpt x le_rfl, hpt y hxy, hintabs,
      add_div (2 * (1 + C)) C (loglog x), mul_div_assoc 2 (1 + C) (loglog x)]
  have hlim := ((tendsto_const_nhds (x := primeMass x - loglog x)).sub
    tendsto_sum_primesLE_one_div_sub_log_log).abs
  apply le_of_tendsto hlim
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop x] with n hn
  simpa [primeMass, loglog] using htail (n : ℝ) hn

end PrimeReciprocals

section WeightedSemiprimes

open Finset Chebyshev

open Classical in
private noncomputable abbrev semiprimes (x : ℝ) :=
  (Ioc 0 ⌊x⌋₊).filter (Nat.IsAlmostPrime 2)

private noncomputable abbrev semiprimeCount (x : ℝ) : ℝ := almostPrimeCounting 2 ⌊x⌋₊

private noncomputable abbrev weightedCount (x : ℝ) :=
  ∑ n ∈ semiprimes x, log (n : ℝ)

private noncomputable abbrev distinctWeight (x : ℝ) :=
  ∑ n ∈ semiprimes x, ∑ p ∈ n.primeFactors, log (p : ℝ)

private lemma semiprime_factors {n : ℕ} (hn : Nat.IsAlmostPrime 2 n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p * q := by
  have hl : n.primeFactorsList.length = 2 := hn.2
  obtain ⟨p, q, hlist⟩ : ∃ p q, n.primeFactorsList = [p, q] := by
    generalize n.primeFactorsList = l at hl ⊢
    rcases l with _ | ⟨p, _ | ⟨q, l⟩⟩
    · simp at hl
    · simp at hl
    · have hzero : l.length = 0 := by simp only [List.length_cons] at hl; omega
      have he := List.length_eq_zero_iff.mp hzero
      subst l
      exact ⟨p, q, rfl⟩
  refine ⟨p, q, Nat.prime_of_mem_primeFactorsList (n := n) (by simp [hlist]),
    Nat.prime_of_mem_primeFactorsList (n := n) (by simp [hlist]), ?_⟩
  simpa [hlist] using (Nat.prod_primeFactorsList hn.1).symm

private lemma quotient_prime_of_mem {n p : ℕ} (hn : Nat.IsAlmostPrime 2 n)
    (hp : p ∈ n.primeFactors) : (n / p).Prime := by
  obtain ⟨r, s, hr, hs, rfl⟩ := semiprime_factors hn
  rw [Nat.primeFactors_mul hr.ne_zero hs.ne_zero, hr.primeFactors, hs.primeFactors] at hp
  simp only [union_singleton, mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl
  · rwa [Nat.mul_div_cancel _ hs.pos]
  · rwa [Nat.mul_div_cancel_left _ hr.pos]

private lemma distinctWeight_eq (x : ℝ) :
    distinctWeight x = ∑ p ∈ (⌊x⌋₊ : ℕ).primesLE, theta (x / p) := by
  classical
  have hθ (p : ℕ) : theta (x / p) =
      ∑ q ∈ (⌊x⌋₊ / p).primesLE, log (q : ℝ) := by
    rw [theta_eq_theta_coe_floor, Nat.floor_div_natCast, theta_eq_sum_primesLE_log]
  simp_rw [hθ]
  unfold distinctWeight
  rw [sum_sigma' (semiprimes x) Nat.primeFactors (fun _ q => log (q : ℝ)),
    sum_sigma' (⌊x⌋₊ : ℕ).primesLE (fun p => (⌊x⌋₊ / p).primesLE)
      (fun _ q => log (q : ℝ))]
  symm
  refine sum_bij (fun a _ => ⟨a.1 * a.2, a.2⟩) ?_ ?_ ?_ (by simp)
  · rintro ⟨p, q⟩ h
    obtain ⟨hp, hq⟩ := mem_sigma.mp h
    obtain ⟨_, hp⟩ := Nat.mem_primesLE.mp hp
    obtain ⟨hq', hq⟩ := Nat.mem_primesLE.mp hq
    have hprod : p * q ≤ ⌊x⌋₊ := by
      simpa [mul_comm] using (Nat.le_div_iff_mul_le hp.pos).mp hq'
    refine mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hp.pos hq.pos,
      hprod⟩, hp.isAlmostPrime_one.mul hq.isAlmostPrime_one⟩, ?_⟩
    exact Nat.mem_primeFactors.mpr ⟨hq, dvd_mul_left q p, (Nat.mul_pos hp.pos hq.pos).ne'⟩
  · rintro ⟨p, q⟩ h₁ ⟨r, s⟩ h₂ he
    have hqs : q = s := congrArg (fun a : (_ : ℕ) × ℕ => a.2) he
    subst s
    have he' : p * q = r * q := congrArg Sigma.fst he
    have hq := Nat.prime_of_mem_primesLE (mem_sigma.mp h₁).2
    congr 1
    exact Nat.mul_right_cancel hq.pos he'
  · rintro ⟨n, q⟩ hn
    obtain ⟨hn, hq⟩ := mem_sigma.mp hn
    obtain ⟨hn, hap⟩ := mem_filter.mp hn
    obtain ⟨_, hnle⟩ := mem_Ioc.mp hn
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqdiv := Nat.dvd_of_mem_primeFactors hq
    have hp := quotient_prime_of_mem hap hq
    refine ⟨⟨n / q, q⟩, mem_sigma.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Nat.mem_primesLE.mpr ⟨(Nat.div_le_self _ _).trans hnle, hp⟩
    · apply Nat.mem_primesLE.mpr
      exact ⟨(Nat.le_div_iff_mul_le hp.pos).mpr (by rwa [Nat.mul_div_cancel' hqdiv]), hqp⟩
    · rw [Nat.div_mul_cancel hqdiv]

private lemma weightedCount_sub_distinctWeight {x : ℝ} (hx : 0 ≤ x) :
    |weightedCount x - distinctWeight x| ≤ log 4 * sqrt x := by
  classical
  let squares := (⌊sqrt x⌋₊ : ℕ).primesLE
  have hterm (n : ℕ) (hn : n ∈ semiprimes x) :
      log (n : ℝ) - (∑ p ∈ n.primeFactors, log (p : ℝ)) =
        ∑ p ∈ squares, if p * p = n then log (p : ℝ) else 0 := by
    obtain ⟨p, q, hp, hq, rfl⟩ := semiprime_factors (mem_filter.mp hn).2
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne_zero
    rw [Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors,
      Nat.cast_mul, log_mul hp0 hq0]
    by_cases he : p = q
    · subst q
      have hp' : p ∈ squares := by
        apply Nat.mem_primesLE.mpr
        refine ⟨(Nat.le_floor_iff (sqrt_nonneg _)).mpr ?_, hp⟩
        apply (le_sqrt (Nat.cast_nonneg p) hx).mpr
        simpa only [pow_two, ← Nat.cast_mul] using
          (Nat.cast_le.mpr (mem_Ioc.mp (mem_filter.mp hn).1).2).trans
            (Nat.floor_le hx)
      have hiff (r : ℕ) : r * r = p * p ↔ r = p := by
        constructor
        · intro h
          have a := Nat.le_sqrt (m := r) (n := p * p)
          have b := Nat.le_sqrt (m := p) (n := r * r)
          exact le_antisymm (by simpa using a.mpr h.le) (by simpa using b.mpr h.ge)
        · rintro rfl
          rfl
      simp [hiff, hp']
    · have hnot (r : ℕ) (hr : r ∈ squares) : ¬ r * r = p * q := by
        intro h
        have hrp := Nat.prime_of_mem_primesLE hr
        have hd : r ∣ p ∨ r ∣ q := hrp.dvd_mul.mp (h ▸ dvd_mul_left r r)
        rcases hd with hd | hd
        · have hEq := (Nat.prime_dvd_prime_iff_eq hrp hp).mp hd
          subst r
          exact he (Nat.mul_left_cancel hp.pos h)
        · have hEq := (Nat.prime_dvd_prime_iff_eq hrp hq).mp hd
          subst r
          exact he (Nat.mul_right_cancel hq.pos h).symm
      rw [sum_eq_zero (fun r hr => ite_eq_right (hnot r hr))]
      simp [he]
  have heq : weightedCount x - distinctWeight x =
      ∑ p ∈ squares, ∑ n ∈ semiprimes x, if p * p = n then log (p : ℝ) else 0 := by
    rw [weightedCount, distinctWeight, ← sum_sub_distrib, sum_comm]
    exact sum_congr rfl hterm
  have hdiag (p : ℕ) (hp : p ∈ squares) :
      (∑ n ∈ semiprimes x, if p * p = n then log (p : ℝ) else 0) =
        log (p : ℝ) := by
    obtain ⟨hp', hp⟩ := Nat.mem_primesLE.mp hp
    have hp' : (p : ℝ) ≤ sqrt x :=
      (Nat.cast_le.mpr hp').trans (Nat.floor_le (sqrt_nonneg _))
    have hprod : p * p ≤ ⌊x⌋₊ := by
      apply (Nat.le_floor_iff hx).mpr
      simpa [Nat.cast_mul, pow_two] using (le_sqrt (Nat.cast_nonneg p) hx).mp hp'
    have hmem : p * p ∈ semiprimes x := mem_filter.mpr
      ⟨mem_Ioc.mpr ⟨Nat.mul_pos hp.pos hp.pos, hprod⟩,
        hp.isAlmostPrime_one.mul hp.isAlmostPrime_one⟩
    rw [sum_eq_single_of_mem (p * p) hmem (fun _ _ hn => ite_eq_right (Ne.symm hn)),
      ite_eq_left rfl]
  rw [heq, sum_congr rfl hdiag]
  have hθ : (∑ p ∈ squares, log (p : ℝ)) = theta (sqrt x) := by
    rw [theta_eq_theta_coe_floor, theta_eq_sum_primesLE_log]
  rw [hθ, abs_of_nonneg (theta_nonneg _)]
  exact theta_le_log4_mul_x (sqrt_nonneg _)

end WeightedSemiprimes

section CountEstimate

open Finset Chebyshev

private noncomputable abbrev primeCutoff (x : ℝ) := exp (log x - sqrt (log x))

private lemma primeCutoff_tendsto : Tendsto primeCutoff atTop atTop := by
  apply tendsto_exp_atTop.comp
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [tendsto_log_atTop.eventually_ge_atTop (max 4 (2 * b))] with x hx
  have h₄ := (le_max_left _ _).trans hx
  have hb := (le_max_right _ _).trans hx
  have hsq := sq_sqrt (show 0 ≤ log x by linarith)
  have hroot : sqrt (log x) ≤ log x / 2 :=
    sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  change b ≤ log x - sqrt (log x)
  linarith

private lemma primeCutoff_bounds :
    ∀ᶠ x : ℝ in atTop, 1 < primeCutoff x ∧ primeCutoff x ≤ x ∧
      loglog x / 2 ≤ loglog (primeCutoff x) ∧
      loglog x - loglog (primeCutoff x) ≤ 2 / loglog x := by
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    tendsto_log_atTop.eventually_ge_atTop 4, loglog_atTop.eventually_ge_atTop 2,
    eventually_loglog_pow_le_log 2] with x hx hlog hL hsmall
  have hx₀ := zero_lt_one.trans hx
  have hlog₀ : 0 < log x := by linarith
  have hL₀ : 0 < loglog x := by linarith
  have hs₀ := sqrt_pos.2 hlog₀
  have hs : sqrt (log x) ≤ log x / 2 :=
    sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have hylog : log x / 2 ≤ log (primeCutoff x) := by rw [log_exp]; linarith
  have hylog₀ : 0 < log (primeCutoff x) := by linarith
  have hy₀ : 0 < primeCutoff x := exp_pos _
  have hy₁ : 1 < primeCutoff x := (log_pos_iff hy₀.le).mp hylog₀
  have hyx : primeCutoff x ≤ x := by
    conv_rhs => rw [← exp_log hx₀]
    apply exp_le_exp.mpr
    linarith
  have hg : loglog x - loglog (primeCutoff x) ≤ 2 / loglog x := by
    calc
      _ = log (log x / log (primeCutoff x)) := (log_div hlog₀.ne' hylog₀.ne').symm
      _ ≤ log x / log (primeCutoff x) - 1 :=
        log_le_sub_one_of_pos (by positivity)
      _ = sqrt (log x) / log (primeCutoff x) := by
        rw [div_sub_one hylog₀.ne', log_exp]
        ring_nf
      _ ≤ sqrt (log x) / (log x / 2) := by gcongr
      _ = 2 / sqrt (log x) := by
        have hh := sq_sqrt hlog₀.le
        field_simp
        nlinarith
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) hL₀
        ((le_sqrt hL₀.le hlog₀.le).mpr hsmall)
  refine ⟨hy₁, hyx, ?_, hg⟩
  have : 2 / loglog x ≤ 1 := (div_le_one₀ hL₀).mpr hL
  linarith

private lemma distinctWeight_error :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      |distinctWeight x - x * (loglog x + meisselMertensConstant)| ≤ C * (x / loglog x) := by
  obtain ⟨A, hA, hθ⟩ := thetaError_bound
  obtain ⟨z, hz⟩ := eventually_atTop.mp hθ
  obtain ⟨B, hB, hmass⟩ := primeMass_error
  let D := 1 + |meisselMertensConstant| + B
  refine ⟨4 * A * D + (log 4 + 1) * (2 + 3 * B) + B, by
    dsimp [D]; positivity, ?_⟩
  have hrootlim : Tendsto (fun x : ℝ => exp (sqrt (log x))) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_sqrt_atTop.comp tendsto_log_atTop)
  filter_upwards [primeCutoff_bounds, hrootlim.eventually_ge_atTop z, hmass,
    primeCutoff_tendsto.eventually hmass, loglog_atTop.eventually_ge_atTop 2,
    tendsto_log_atTop.eventually_gt_atTop 0, eventually_gt_atTop (1 : ℝ)]
    with x ⟨hy₁, hyx, hyL, hgap⟩ hz' hxmass hymass hL hl hx₁
  let y := primeCutoff x
  let P := (⌊x⌋₊ : ℕ).primesLE
  let Q := (⌊y⌋₊ : ℕ).primesLE
  have hL₀ : 0 < loglog x := by linarith
  have hyL₀ : 0 < loglog y := by linarith
  have hx₀ := zero_lt_one.trans hx₁
  have hQ : Q ⊆ P := Nat.primesLE_mono (Nat.floor_mono hyx)
  have hmass₁ : primeMass x ≤ D * loglog x := by
    have hβ := le_abs_self meisselMertensConstant
    have hB' : B / loglog x ≤ B := (div_le_self hB.le (by linarith))
    have hD : 0 ≤ |meisselMertensConstant| + B := by positivity
    dsimp [D]
    nlinarith [(abs_le.mp hxmass).2, mul_le_mul_of_nonneg_left (by linarith : 1 ≤ loglog x) hD]
  have hmass₂ : primeMass x - primeMass y ≤ (2 + 3 * B) / loglog x := by
    have he : B / loglog y ≤ 2 * B / loglog x := by
      rw [div_le_div_iff₀ hyL₀ hL₀]
      nlinarith [mul_le_mul_of_nonneg_left hyL hB.le]
    linarith only [(abs_le.mp hxmass).2, (abs_le.mp hymass).1, hgap, he,
      show (2 + 3 * B) / loglog x = 2 / loglog x + B / loglog x + 2 * B / loglog x by ring]
  let E (p : ℕ) := theta (x / p) - x / p
  have hsmall (p : ℕ) (hp : p ∈ Q) :
      |E p| ≤ (4 * A * x / loglog x ^ 2) * (1 / (p : ℝ)) := by
    have hp₀ : 0 < (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).pos
    have hp' : (p : ℝ) ≤ y :=
      (Nat.cast_le.mpr (Nat.mem_primesLE.mp hp).1).trans (Nat.floor_le (by positivity))
    have hs : exp (sqrt (log x)) ≤ x / (p : ℝ) := by
      calc
        _ = x / y := by
          dsimp [y, primeCutoff]
          rw [exp_sub, exp_log hx₀, div_div_eq_mul_div, mul_comm]
          exact (mul_div_cancel_right₀ _ hx₀.ne').symm
        _ ≤ _ := div_le_div_of_nonneg_left hx₀.le hp₀ hp'
    have hroot : 0 < sqrt (log x) := sqrt_pos.2 hl
    have hlog : sqrt (log x) ≤ log (x / (p : ℝ)) := by
      simpa only [log_exp] using log_le_log (exp_pos _) hs
    have hhalf : loglog x / 2 ≤ loglog (x / (p : ℝ)) := by
      simpa only [log_sqrt hl.le, loglog] using log_le_log hroot hlog
    refine (hz _ (hz'.trans hs)).trans ?_
    calc
      _ ≤ A * (x / (p : ℝ)) / (loglog x / 2) ^ 2 := by gcongr
      _ = _ := by ring
  have hlarge (p : ℕ) (hp : p ∈ P \ Q) : |E p| ≤ (log 4 + 1) * x * (1 / (p : ℝ)) := by
    have hp₀ : 0 < (p : ℝ) := by
      exact_mod_cast (Nat.prime_of_mem_primesLE (mem_sdiff.mp hp).1).pos
    have hpos : 0 ≤ x / (p : ℝ) := by positivity
    dsimp [E]
    have h := abs_sub_le (theta (x / p)) 0 (x / (p : ℝ))
    simp only [sub_zero, zero_sub, abs_neg, abs_of_nonneg (theta_nonneg _),
      abs_of_nonneg hpos] at h
    exact h.trans ((add_le_add_left (theta_le_log4_mul_x hpos) _).trans_eq (by ring))
  have hsmallSum : (∑ p ∈ Q, |E p|) ≤ (4 * A * D) * (x / loglog x) := by
    calc
      _ ≤ ∑ p ∈ Q, (4 * A * x / loglog x ^ 2) * (1 / (p : ℝ)) := sum_le_sum hsmall
      _ = (4 * A * x / loglog x ^ 2) * primeMass y := by rw [mul_sum]
      _ ≤ (4 * A * x / loglog x ^ 2) * (D * loglog x) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (sum_le_sum_of_subset_of_nonneg hQ (fun _ _ _ => by positivity)).trans hmass₁
      _ = _ := by field_simp
  have hlargeSum : (∑ p ∈ P \ Q, |E p|) ≤ (log 4 + 1) * (2 + 3 * B) * (x / loglog x) := by
    calc
      _ ≤ ∑ p ∈ P \ Q, (log 4 + 1) * x * (1 / (p : ℝ)) := sum_le_sum hlarge
      _ = (log 4 + 1) * x * (primeMass x - primeMass y) := by
        rw [← mul_sum]
        congr 1
        exact eq_sub_of_add_eq (sum_sdiff hQ)
      _ ≤ (log 4 + 1) * x * ((2 + 3 * B) / loglog x) := by gcongr
      _ = _ := by ring
  have hrewrite : distinctWeight x - x * primeMass x = ∑ p ∈ P, E p := by
    rw [distinctWeight_eq x, primeMass, mul_sum, ← sum_sub_distrib]
    simp [P, E, div_eq_mul_inv]
  refine (abs_sub_le _ (x * primeMass x) _).trans ?_
  rw [hrewrite, ← mul_sub, abs_mul, abs_of_pos hx₀]
  have h := (abs_sum_le_sum_abs E P).trans
    ((sum_sdiff hQ (f := fun p => |E p|)) ▸ add_le_add hlargeSum hsmallSum)
  have h' := mul_le_mul_of_nonneg_left hxmass hx₀.le
  have hE : primeMass x - (loglog x + meisselMertensConstant) =
      primeMass x - loglog x - meisselMertensConstant := by ring
  rw [hE]
  linarith only [h, h', show x * (B / loglog x) = B * (x / loglog x) by ring,
    show (4 * A * D + (log 4 + 1) * (2 + 3 * B) + B) * (x / loglog x) =
      (4 * A * D) * (x / loglog x) + (log 4 + 1) * (2 + 3 * B) * (x / loglog x) +
        B * (x / loglog x) by ring]

private lemma semiprimeCount_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, semiprimeCount x ≤ C * (x * loglog x / log x) := by
  obtain ⟨C, hC, h⟩ := (landau_almostPrimeCounting_isEquivalent 2 (by decide)).isBigO.exists_pos
  refine ⟨2 * C, by positivity, ?_⟩
  filter_upwards [tendsto_nat_floor_atTop.eventually h.bound, eventually_ge_atTop (2 : ℝ),
    tendsto_log_atTop.eventually_ge_atTop (max 2 (2 * log 2)),
    loglog_atTop.eventually_ge_atTop 1] with x hn hx hl hL
  have hx0 : 0 ≤ x := by linarith
  have hf := Nat.floor_le hx0
  have hlow : x / 2 ≤ (⌊x⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one x]
  have hlog : log x / 2 ≤ log (⌊x⌋₊ : ℝ) := by
    have hh := log_le_log (by positivity : 0 < x / 2) hlow
    rw [log_div (by positivity : x ≠ 0) (by norm_num)] at hh
    linarith [le_max_right (2 : ℝ) (2 * log 2) |>.trans hl]
  have hl' : 0 < log (⌊x⌋₊ : ℝ) := by linarith [le_max_left (2 : ℝ) (2 * log 2) |>.trans hl]
  have hLn : loglog (⌊x⌋₊ : ℝ) ≤ loglog x :=
    log_le_log hl' (log_le_log (by linarith : 0 < (⌊x⌋₊ : ℝ)) hf)
  have hLn₀ : 0 ≤ loglog (⌊x⌋₊ : ℝ) := log_nonneg (by
    linarith [le_max_left (2 : ℝ) (2 * log 2) |>.trans hl])
  have hnat : semiprimeCount x ≤ C * ((⌊x⌋₊ : ℝ) * loglog (⌊x⌋₊ : ℝ) / log (⌊x⌋₊ : ℝ)) := by
    have hpos : 0 ≤ (⌊x⌋₊ : ℝ) * loglog (⌊x⌋₊ : ℝ) / log (⌊x⌋₊ : ℝ) := by positivity
    norm_num only [Nat.reduceSub, Nat.factorial_one, Nat.cast_one, one_mul, pow_one] at hn
    rwa [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hpos] at hn
  calc
    _ ≤ _ := hnat
    _ ≤ C * (x * loglog x / (log x / 2)) := by
      have hx' := log_pos (show 1 < x by linarith)
      gcongr
    _ = _ := by ring

private lemma weightedCount_error :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      |semiprimeCount x * log x - weightedCount x| ≤ C * (x / loglog x) := by
  obtain ⟨C, hC, hcnt⟩ := semiprimeCount_upper
  refine ⟨1 + 2 * C, by positivity, ?_⟩
  filter_upwards [hcnt, eventually_gt_atTop (1 : ℝ), loglog_atTop.eventually_ge_atTop 1,
    eventually_loglog_pow_le_log 3, tendsto_log_atTop.eventually_ge_atTop 2]
    with x hcntx hx hL hsmall hl
  classical
  have hx₀ := zero_lt_one.trans hx
  have hl₀ := log_pos hx
  have hL₀ : 0 < loglog x := by linarith
  let S := semiprimes x
  let y := x / log x ^ 2
  have hy₀ : 0 < y := by dsimp [y]; positivity
  have hlogy : log y = log x - 2 * loglog x := by
    rw [log_div hx₀.ne' (by positivity), log_pow, Nat.cast_ofNat]
  have hcard : (S.card : ℝ) = semiprimeCount x := by
    rw [semiprimeCount, almostPrimeCounting_eq_card_filter]
  have hn (n : ℕ) (hn : n ∈ S) : 0 ≤ log (n : ℝ) ∧ log (n : ℝ) ≤ log x := by
    have h := mem_Ioc.mp (mem_filter.mp hn).1
    exact ⟨log_natCast_nonneg n, log_le_log (by exact_mod_cast h.1)
      ((Nat.cast_le.mpr h.2).trans (Nat.floor_le hx₀.le))⟩
  have hsplit (n : ℕ) (h : n ∈ S) : log x - log (n : ℝ) ≤
      (if (n : ℝ) ≤ y then log x else 0) + 2 * loglog x := by
    split_ifs with hh
    · linarith [(hn n h).1]
    · linarith [log_le_log hy₀ (le_of_not_ge hh)]
  have hlowCount : ((S.filter (fun n : ℕ => (n : ℝ) ≤ y)).card : ℝ) ≤ y := by
    have hsub : S.filter (fun n : ℕ => (n : ℝ) ≤ y) ⊆ Ioc 0 ⌊y⌋₊ := by
      intro n hn'
      obtain ⟨hn₁, hn₂⟩ := mem_filter.mp hn'
      exact mem_Ioc.mpr ⟨(mem_Ioc.mp (mem_filter.mp hn₁).1).1, Nat.le_floor hn₂⟩
    have hcard := card_le_card hsub
    rw [Nat.card_Ioc, Nat.sub_zero] at hcard
    exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le hy₀.le)
  have he : semiprimeCount x * log x - weightedCount x =
      ∑ n ∈ S, (log x - log (n : ℝ)) := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hcard]
  rw [he, abs_of_nonneg (sum_nonneg (fun n hn' => sub_nonneg.mpr (hn n hn').2))]
  calc
    _ ≤ ∑ n ∈ S, ((if (n : ℝ) ≤ y then log x else 0) + 2 * loglog x) :=
      sum_le_sum hsplit
    _ = ((S.filter (fun n : ℕ => (n : ℝ) ≤ y)).card : ℝ) * log x +
        semiprimeCount x * (2 * loglog x) := by
      rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, hcard]
    _ ≤ y * log x + C * (x * loglog x / log x) * (2 * loglog x) := by gcongr
    _ ≤ (1 + 2 * C) * (x / loglog x) := by
      have hpow : loglog x ≤ log x := log_le_self hl₀.le
      have h₁ : x / log x ≤ x / loglog x := by gcongr
      have h₂ : loglog x ^ 2 / log x ≤ 1 / loglog x := by
        rw [div_le_div_iff₀ hl₀ hL₀, one_mul]
        nlinarith
      have h₃ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 2 * C * x by positivity)
      calc
        _ = x / log x + 2 * C * x * (loglog x ^ 2 / log x) := by
          dsimp [y]; field_simp
        _ ≤ x / loglog x + 2 * C * x * (1 / loglog x) := add_le_add h₁ h₃
        _ = _ := by ring

private lemma semiprime_normalized_error :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      |semiprimeCount x * log x / x - loglog x - meisselMertensConstant| ≤ C / loglog x := by
  obtain ⟨A, hA, hweighted⟩ := weightedCount_error
  obtain ⟨B, hB, hdistinct⟩ := distinctWeight_error
  refine ⟨A + log 4 + B, by positivity, ?_⟩
  have hroot : (fun x : ℝ => log (log x)) =o[atTop] sqrt := by
    have h : (fun x : ℝ => log x) =o[atTop] sqrt := by
      have hs : sqrt = fun x : ℝ => x ^ (1 / 2 : ℝ) := funext sqrt_eq_rpow
      rw [hs]
      simpa only [rpow_one] using
        (isLittleO_log_rpow_rpow_atTop 1 (by norm_num : 0 < (1 / 2 : ℝ)))
    refine (IsBigO.of_bound 1 ?_).trans_isLittleO h
    filter_upwards [loglog_atTop.eventually_ge_atTop 0, tendsto_log_atTop.eventually_ge_atTop 0]
      with x hx hl
    simpa [Real.norm_of_nonneg hx, Real.norm_of_nonneg hl, loglog] using log_le_self hl
  filter_upwards [hweighted, hdistinct, hroot.bound one_pos, eventually_gt_atTop (1 : ℝ),
    loglog_atTop.eventually_ge_atTop 1] with x hw hd hr hx hL
  have hx₀ := zero_lt_one.trans hx
  have hL₀ : 0 < loglog x := by linarith
  rw [Real.norm_of_nonneg (show 0 ≤ loglog x by linarith),
    Real.norm_of_nonneg (sqrt_nonneg x), one_mul] at hr
  have hsq : sqrt x ≤ x / loglog x := by
    rw [le_div_iff₀ hL₀]
    exact (mul_le_mul_of_nonneg_left hr (sqrt_nonneg x)).trans_eq
      ((sq (sqrt x)).symm.trans (sq_sqrt hx₀.le))
  have he :
      semiprimeCount x * log x / x - loglog x - meisselMertensConstant =
      (semiprimeCount x * log x - x * (loglog x + meisselMertensConstant)) / x := by
    field_simp
    ring
  rw [he, abs_div, abs_of_pos hx₀, div_le_iff₀ hx₀]
  have hh := ((abs_sub_le _ (weightedCount x) _).trans
    (add_le_add hw ((abs_sub_le _ (distinctWeight x) _).trans
      (add_le_add ((weightedCount_sub_distinctWeight hx₀.le).trans
        (mul_le_mul_of_nonneg_left hsq (log_nonneg (by norm_num)))) hd))))
  exact hh.trans_eq (by ring)

end CountEstimate

private lemma abs_log_one_add_sub_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |log (1 + u) - u| ≤ 2 * u ^ 2 := by
  have hpos : 0 < 1 + u := by linarith [(abs_le.mp hu).1]
  have hup : log (1 + u) ≤ u := by linarith [log_le_sub_one_of_pos hpos]
  have hlo : u / (1 + u) ≤ log (1 + u) := by
    have ht := log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [log_inv] at ht
    have he : (1 + u)⁻¹ - 1 = -(u / (1 + u)) := by field_simp; ring
    linarith only [he, ht]
  rw [abs_of_nonpos (sub_nonpos.mpr hup)]
  calc
    _ ≤ u - u / (1 + u) := by linarith
    _ = u ^ 2 / (1 + u) := by field_simp; ring
    _ ≤ 2 * u ^ 2 := by
      rw [div_le_iff₀ hpos]
      nlinarith [mul_nonneg (sq_nonneg u) (show 0 ≤ 1 + 2 * u by linarith [(abs_le.mp hu).1])]

@[expose] public section

/-- **Expansion of the reciprocal logarithm of the semiprime count.** Let $\pi_2(x)$ be the
number of integers $n$ with $1 \le n \le x$ that have exactly two prime factors counted with
multiplicity, and let $\beta$ be the Meissel–Mertens constant. Then, as $x \to \infty$,

$$
\frac{1}{\log \pi_2(x)} - \frac{1}{\log x}\left(1 + \frac{\log \log x}{\log x} -
\frac{\log \log \log x}{\log x} - \frac{\beta}{\log x \, \log \log x}\right) =
O\left(\frac{1}{(\log x)^2 (\log \log x)^2}\right).
$$

This is the paper's expansion, whose error term $O(1/(\log x \, (\log \log x)^2))$ sits inside
the parentheses, multiplied out by the factor $1/\log x$.

Source: Paul Kinlaw, Megan Triplett, and William Tripp, *Almost Primes of Almost Prime Index*,
INTEGERS 24 (2024), Article A99, Lemma 6 (`integers-2024-A99-lem-6`). -/
public theorem inv_log_semiprime_count_asymptotic :
    (fun x : ℝ => 1 / Real.log (almostPrimeCounting 2 ⌊x⌋₊) -
        1 / Real.log x * (1 + Real.log (Real.log x) / Real.log x -
          Real.log (Real.log (Real.log x)) / Real.log x -
          meisselMertensConstant / (Real.log x * Real.log (Real.log x))))
      =O[atTop] fun x => 1 / (Real.log x ^ 2 * Real.log (Real.log x) ^ 2)
    := by
  obtain ⟨C, hC, h⟩ := semiprime_normalized_error
  let K := |meisselMertensConstant| + C
  have hK : 0 < K := by dsimp [K]; positivity
  apply IsBigO.of_bound (18 + 2 * K ^ 2 + C)
  filter_upwards [h, eventually_gt_atTop (1 : ℝ), eventually_loglog_pow_le_log 4,
    loglog_atTop.eventually_ge_atTop (max 2 (2 * K))] with x hx h1 hpow hL
  let L := loglog x
  let l := log x
  let N := semiprimeCount x
  let f := N * l / x - L
  let u := f / L
  have hx0 := zero_lt_one.trans h1
  have hl : 0 < l := log_pos h1
  have hL₂ : 2 ≤ L := (le_max_left _ _).trans hL
  have hL₀ : 0 < L := by linarith
  have hLK : 2 * K ≤ L := (le_max_right _ _).trans hL
  have hf : |f - meisselMertensConstant| ≤ C / L := hx
  have hfK : |f| ≤ K := by
    have hb := abs_sub_le f meisselMertensConstant 0
    rw [sub_zero, sub_zero] at hb
    exact hb.trans (by dsimp [K]; linarith [div_le_self hC.le (by linarith : 1 ≤ L)])
  have hu : |u| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hL₀, div_le_iff₀ hL₀]
    linarith
  have huv : 0 < 1 + u := by linarith [(abs_le.mp hu).1]
  have hlogu := abs_log_one_add_sub_le hu
  have hlogu₁ : |log (1 + u)| ≤ 1 := by
    have ha := abs_sub_le (log (1 + u)) u 0
    rw [sub_zero, sub_zero] at ha
    have hu2 := (sq_abs u).symm ▸
      (pow_le_pow_left₀ (abs_nonneg u) hu 2)
    nlinarith only [ha, hlogu, hu, hu2]
  have hNe : N = x / l * L * (1 + u) := by
    dsimp [u, f]
    field_simp
    ring
  have hNlog : log N = l - L + log L + log (1 + u) := by
    rw [hNe, log_mul (by positivity) huv.ne', log_mul (by positivity) hL₀.ne',
      log_div hx0.ne' hl.ne']
  let d := -L + log L + log (1 + u)
  let e := log (1 + u) - meisselMertensConstant / L
  have hd : log N = l + d := by rw [hNlog]; dsimp [d]; ring
  have he : d = -L + log L + meisselMertensConstant / L + e := by dsimp [d, e]; ring
  have hebound : |e| ≤ (2 * K ^ 2 + C) / L ^ 2 := by
    have h' : |u - meisselMertensConstant / L| ≤ C / L ^ 2 := by
      dsimp only [u]
      rw [← sub_div, abs_div, abs_of_pos hL₀]
      exact (div_le_div_of_nonneg_right hf hL₀.le).trans_eq (by ring)
    have h'' : 2 * u ^ 2 ≤ 2 * K ^ 2 / L ^ 2 := by
      dsimp only [u]
      rw [div_pow, ← mul_div_assoc]
      have hf₂ : f ^ 2 ≤ K ^ 2 := by
        rw [← sq_abs f]
        exact pow_le_pow_left₀ (abs_nonneg _) hfK 2
      gcongr
    exact (abs_sub_le _ u _).trans ((add_le_add (hlogu.trans h'') h').trans_eq
      (add_div _ _ _).symm)
  have hlogL : |log L| ≤ L := by
    rw [abs_of_nonneg (log_nonneg (by linarith))]
    exact log_le_self hL₀.le
  have hdAbs : |d| ≤ 3 * L := by
    dsimp [d]
    have ha := abs_add_le (-L + log L) (log (1 + u))
    have hb := abs_add_le (-L) (log L)
    rw [abs_neg, abs_of_pos hL₀] at hb
    linarith only [ha, hb, hlogL, hlogu₁, hL₂]
  have hl6 : 6 * L ≤ l := by
    have hh : 6 * L ≤ L ^ 4 := by
      have h8 : 8 ≤ L ^ 3 := by
        exact (by norm_num : (8 : ℝ) = 2 ^ 3).le.trans
          (pow_le_pow_left₀ (by norm_num) hL₂ 3)
      nlinarith [mul_le_mul_of_nonneg_right h8 hL₀.le]
    exact hh.trans hpow
  have hld : l / 2 ≤ l + d := by linarith [(abs_le.mp hdAbs).1]
  have hld₀ : 0 < l + d := by linarith
  have hrem : d ^ 2 / (l + d) ≤ 18 / L ^ 2 := by
    have hs := pow_le_pow_left₀ (abs_nonneg _) hdAbs 2
    rw [sq_abs] at hs
    calc
      _ ≤ (3 * L) ^ 2 / (l / 2) := div_le_div₀ (sq_nonneg _) hs (by positivity) hld
      _ = 18 * L ^ 2 / l := by ring
      _ ≤ _ := by
        rw [div_le_div_iff₀ hl (sq_pos_of_pos hL₀)]
        nlinarith only [hpow]
  have hident :
      1 / log N - 1 / l * (1 + L / l - log L / l - meisselMertensConstant / (l * L)) =
        (d ^ 2 / (l + d) - e) / l ^ 2 := by
    rw [hd]
    have hs : 1 / (l + d) = 1 / l - d / l ^ 2 + (d ^ 2 / (l + d)) / l ^ 2 := by
      field_simp
      ring
    rw [hs]
    have hcoeff : -d = L - log L - meisselMertensConstant / L - e := by linarith only [he]
    calc
      _ = ((-d) - (L - log L - meisselMertensConstant / L) + d ^ 2 / (l + d)) / l ^ 2 := by
        field_simp
        ring
      _ = _ := by rw [hcoeff]; ring
  change ‖1 / log N - 1 / l * (1 + L / l - log L / l -
    meisselMertensConstant / (l * L))‖ ≤ (18 + 2 * K ^ 2 + C) * ‖1 / (l ^ 2 * L ^ 2)‖
  rw [hident, Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos hl),
    Real.norm_of_nonneg (by positivity : 0 ≤ 1 / (l ^ 2 * L ^ 2))]
  have hb := abs_sub_le (d ^ 2 / (l + d)) 0 e
  simp only [sub_zero, zero_sub, abs_neg, abs_of_nonneg (by positivity : 0 ≤ d ^ 2 / (l + d))]
    at hb
  calc
    _ ≤ (18 / L ^ 2 + (2 * K ^ 2 + C) / L ^ 2) / l ^ 2 :=
      div_le_div_of_nonneg_right (hb.trans (add_le_add hrem hebound)) (sq_nonneg _)
    _ = _ := by ring

end

end MetaMathlibExt
