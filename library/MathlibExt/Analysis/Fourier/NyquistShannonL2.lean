/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import MathlibExt.Analysis.Fourier.NyquistShannon
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Samples of square-integrable band-limited signals

A spectrum on a finite band defines a continuous inverse Fourier integral. Zero extension to a
centered interval of length `T⁻¹` identifies the samples at spacing `T` with Fourier coefficients.
The band may fill that interval (the critical sampling rate).
-/

@[expose] public section

open MeasureTheory Set
open scoped ComplexConjugate Real

namespace MathlibExt.Analysis.Fourier.NyquistShannonL2

/-- The inverse Fourier integral of the restriction of `g` to the band `[-B, B]`, with the
positive exponential convention. Values at the endpoints do not affect the integral. -/
noncomputable def bandLimitedSignal (B : ℝ) (g : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ ξ in -B..B, g ξ * Complex.exp (((2 * Real.pi * ξ * t : ℝ) : ℂ) * Complex.I)

/-- The spectrum extended by zero outside the band. The interval is half-open to agree with
Mathlib's interval integrals; adding its left endpoint does not change it almost everywhere. -/
noncomputable def extendSpectrum (B : ℝ) (g : ℝ → ℂ) : ℝ → ℂ :=
  (Ioc (-B) B).indicator g

/-- Zero extension of a square-integrable spectrum on the band is square-integrable. -/
lemma memLp_extendSpectrum {B : ℝ} {g : ℝ → ℂ}
    (hg : MemLp g 2 (volume.restrict (Ioc (-B) B))) : MemLp (extendSpectrum B g) 2 volume :=
  (memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet).2 hg

private lemma norm_positivePhase (ξ t : ℝ) :
    ‖Complex.exp (((2 * Real.pi * ξ * t : ℝ) : ℂ) * Complex.I)‖ = 1 := by
  simp [Complex.norm_exp, Complex.mul_re]

/-- The inverse Fourier integral over the band is continuous, for every spectrum `g` and every `B`.
If `g` is not interval integrable on the band, neither is any `g ξ e^{2πiξt}`, and the integral is
identically zero; square-integrable spectra on a band with `0 ≤ B` are a special case. -/
lemma continuous_bandLimitedSignal {B : ℝ} {g : ℝ → ℂ} : Continuous (bandLimitedSignal B g) := by
  by_cases hI : IntervalIntegrable g volume (-B) B
  · unfold bandLimitedSignal
    refine intervalIntegral.continuous_of_dominated_interval (bound := fun x => ‖g x‖) ?_ ?_ ?_ ?_
    · intro t
      exact hI.def'.aestronglyMeasurable.mul (by fun_prop)
    · intro t
      exact Filter.Eventually.of_forall fun ξ _ => by rw [norm_mul, norm_positivePhase, mul_one]
    · exact hI.norm
    · exact Filter.Eventually.of_forall fun ξ _ => by fun_prop
  · have h0 : bandLimitedSignal B g = fun _ => 0 := by
      funext t
      apply intervalIntegral.integral_undef
      intro h
      apply hI
      have h2 : IntervalIntegrable (fun ξ => (g ξ *
          Complex.exp (((2 * Real.pi * ξ * t : ℝ) : ℂ) * Complex.I)) *
          Complex.exp (((2 * Real.pi * ξ * (-t) : ℝ) : ℂ) * Complex.I)) volume (-B) B :=
        h.mul_continuousOn (by fun_prop)
      have he : (fun ξ => (g ξ *
          Complex.exp (((2 * Real.pi * ξ * t : ℝ) : ℂ) * Complex.I)) *
          Complex.exp (((2 * Real.pi * ξ * (-t) : ℝ) : ℂ) * Complex.I)) = g := by
        funext ξ
        rw [mul_assoc, ← Complex.exp_add]
        have : (((2 * Real.pi * ξ * t : ℝ) : ℂ) * Complex.I) +
            (((2 * Real.pi * ξ * (-t) : ℝ) : ℂ) * Complex.I) = 0 := by push_cast; ring
        rw [this, Complex.exp_zero, mul_one]
      rwa [he] at h2
    rw [h0]; exact continuous_const

private lemma integral_extend {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B a b : ℝ} (hB : 0 ≤ B)
    (hsub : Ioc (-B) B ⊆ Ioc a b) (f : ℝ → E) :
    (∫ ξ in a..b, (Ioc (-B) B).indicator f ξ) = ∫ ξ in -B..B, f ξ := by
  rcases le_or_gt a b with hab | hab
  · rw [intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_of_le (by linarith : -B ≤ B),
      integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr hsub]
  · have hB0 : B = 0 := by
      by_contra hne
      have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hne)
      have hm := hsub (show B ∈ Ioc (-B) B from ⟨by linarith, le_rfl⟩)
      linarith [hm.1, hm.2]
    subst hB0
    simp

/-- If `0 < T` and `2 * B * T ≤ 1`, the band `Ioc (-B) B` lies in `Ioc (-(T⁻¹ / 2)) (T⁻¹ / 2)`. -/
private lemma Ioc_subset_centered {B T : ℝ} (hT : 0 < T) (hBT : 2 * B * T ≤ 1) :
    Ioc (-B) B ⊆ Ioc (-(T⁻¹ / 2)) (T⁻¹ / 2) := by
  have hw : 2 * B ≤ T⁻¹ := by simpa only [one_div] using (le_div_iff₀ hT).2 hBT
  exact fun ξ hξ => ⟨by linarith [hξ.1], by linarith [hξ.2]⟩

/-- In the Fourier expansion of the zero-extended spectrum on an interval of length `T⁻¹`,
coefficient `-n` is `T` times the time sample at `nT`. The condition `2BT ≤ 1` ensures the band
lies in the centered interval; equality is allowed. -/
lemma fourierCoeffOn_extendSpectrum {B T : ℝ} {g : ℝ → ℂ} (hB : 0 ≤ B)
    (hT : 0 < T) (hBT : 2 * B * T ≤ 1) (n : ℤ) :
    fourierCoeffOn (neg_lt_self (half_pos (inv_pos.mpr hT))) (extendSpectrum B g) (-n) =
      (T : ℂ) * bandLimitedSignal B g ((n : ℝ) * T) := by
  have hP : -(T⁻¹ / 2) ≤ T⁻¹ / 2 := (neg_lt_self (half_pos (inv_pos.mpr hT))).le
  have hsub := Ioc_subset_centered hT hBT
  have hd : T⁻¹ / 2 - -(T⁻¹ / 2) = T⁻¹ := by ring
  rw [fourierCoeffOn_eq_integral]
  simp only [hd, one_div, inv_inv, smul_eq_mul, neg_neg]
  congr 1
  rw [bandLimitedSignal, ← integral_extend hB hsub]
  apply intervalIntegral.integral_congr
  intro ξ _
  simp only [extendSpectrum, indicator_mul_left, fourier_coe_apply]
  rw [mul_comm ((Ioc (-B) B).indicator g ξ)]
  congr 2
  simp only [hd, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_intCast,
    Complex.ofReal_inv, div_inv_eq_mul]
  ring

/-- Parseval at spacing `T` for the square-integrable spectrum on `[-B,B]`. The finite sums of
squared samples, weighted by `T`, converge to the integral of the squared norm of the spectrum.
The bound `2 * B * T ≤ 1` includes the critical sampling rate. -/
lemma hasSum_sq_samples {B T : ℝ} {g : ℝ → ℂ} (hB : 0 ≤ B) (hT : 0 < T)
    (hBT : 2 * B * T ≤ 1) (hg : MemLp g 2 (volume.restrict (Ioc (-B) B))) :
    HasSum (fun n : ℤ => T * ‖bandLimitedSignal B g ((n : ℝ) * T)‖ ^ 2)
      (∫ ξ in -B..B, ‖g ξ‖ ^ 2) := by
  have hP : -(T⁻¹ / 2) < T⁻¹ / 2 := neg_lt_self (half_pos (inv_pos.mpr hT))
  have hsub := Ioc_subset_centered hT hBT
  have hd : T⁻¹ / 2 - -(T⁻¹ / 2) = T⁻¹ := by ring
  have hext := (memLp_extendSpectrum hg).mono_measure
    (Measure.restrict_le_self (s := Ioc (-(T⁻¹ / 2)) (T⁻¹ / 2)))
  have hs := hasSum_sq_fourierCoeffOn hP hext
  have hco := (Equiv.neg ℤ).hasSum_iff.mpr hs
  change HasSum (fun n : ℤ => ‖fourierCoeffOn hP (extendSpectrum B g) (-n)‖ ^ 2) _ at hco
  have hI : (∫ ξ in -(T⁻¹ / 2)..T⁻¹ / 2, ‖extendSpectrum B g ξ‖ ^ 2) =
      ∫ ξ in -B..B, ‖g ξ‖ ^ 2 := by
    rw [← integral_extend hB hsub]
    apply intervalIntegral.integral_congr
    intro ξ _
    by_cases hξ : ξ ∈ Ioc (-B) B <;> simp [extendSpectrum, hξ]
  simp only [fourierCoeffOn_extendSpectrum hB hT hBT, hd, inv_inv, hI, smul_eq_mul,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg hT.le, mul_pow] at hco
  apply (hasSum_mul_left_iff hT.ne').1
  simpa only [← mul_assoc, pow_two] using hco

/-- The unweighted samples are square summable and their sum, multiplied by the spacing, equals
spectral energy. -/
lemma sample_norm_eq {B T : ℝ} {g : ℝ → ℂ} (hB : 0 ≤ B) (hT : 0 < T)
    (hBT : 2 * B * T ≤ 1) (hg : MemLp g 2 (volume.restrict (Ioc (-B) B))) :
    Summable (fun n : ℤ => ‖bandLimitedSignal B g ((n : ℝ) * T)‖ ^ 2) ∧
      (∫ ξ in -B..B, ‖g ξ‖ ^ 2) = T * ∑' n : ℤ, ‖bandLimitedSignal B g ((n : ℝ) * T)‖ ^ 2 := by
  have h := hasSum_sq_samples hB hT hBT hg
  have hs := (summable_mul_left_iff hT.ne').1 h.summable
  exact ⟨hs, h.tsum_eq.symm.trans (hs.tsum_mul_left T)⟩

private lemma bandLimitedSignal_sub {B : ℝ} {g₁ g₂ : ℝ → ℂ} (hB : 0 ≤ B)
    (h₁ : MemLp g₁ 2 (volume.restrict (Ioc (-B) B)))
    (h₂ : MemLp g₂ 2 (volume.restrict (Ioc (-B) B))) (t : ℝ) :
    bandLimitedSignal B (g₁ - g₂) t = bandLimitedSignal B g₁ t - bandLimitedSignal B g₂ t := by
  have hb : -B ≤ B := by linarith
  let k : ℝ → ℂ := fun ξ => Complex.exp (((2 * Real.pi * ξ * t : ℝ) : ℂ) * Complex.I)
  have hx : AEStronglyMeasurable k (volume.restrict (Ioc (-B) B)) := by
    exact (by fun_prop : Continuous k).aestronglyMeasurable
  have hk : ∀ᵐ ξ ∂(volume.restrict (Ioc (-B) B)), ‖k ξ‖ ≤ 1 :=
    Filter.Eventually.of_forall fun ξ => (norm_positivePhase ξ t).le
  have h₁' : IntervalIntegrable (fun ξ => g₁ ξ * k ξ) volume (-B) B :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).2
      ((h₁.integrable (by norm_num)).mul_bdd hx hk)
  have h₂' : IntervalIntegrable (fun ξ => g₂ ξ * k ξ) volume (-B) B :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).2
      ((h₂.integrable (by norm_num)).mul_bdd hx hk)
  simpa only [bandLimitedSignal, Pi.sub_apply, sub_mul, k] using
    (intervalIntegral.integral_sub h₁' h₂')

/-- For `0 ≤ B`, `bandLimitedSignal B g` depends only on `g` almost everywhere on `Ioc (-B) B`. -/
private lemma bandLimitedSignal_congr_ae {B : ℝ} (hB : 0 ≤ B) {g₁ g₂ : ℝ → ℂ}
    (h : g₁ =ᵐ[volume.restrict (Ioc (-B) B)] g₂) :
    bandLimitedSignal B g₁ = bandLimitedSignal B g₂ := by
  funext t
  simp only [bandLimitedSignal, intervalIntegral.integral_of_le (by linarith : -B ≤ B)]
  exact integral_congr_ae (h.mono fun ξ hξ => by simp only [hξ])

/-- At or above the critical rate, equal samples determine the spectrum almost everywhere on
the band and determine the continuous signal everywhere. -/
lemma bandLimitedSignal_eq_of_samples {B T : ℝ} {g₁ g₂ : ℝ → ℂ} (hB : 0 ≤ B)
    (hT : 0 < T) (hBT : 2 * B * T ≤ 1)
    (h₁ : MemLp g₁ 2 (volume.restrict (Ioc (-B) B)))
    (h₂ : MemLp g₂ 2 (volume.restrict (Ioc (-B) B)))
    (hs : ∀ n : ℤ, bandLimitedSignal B g₁ ((n : ℝ) * T) =
      bandLimitedSignal B g₂ ((n : ℝ) * T)) :
    (g₁ =ᵐ[volume.restrict (Ioc (-B) B)] g₂) ∧
      bandLimitedSignal B g₁ = bandLimitedSignal B g₂ := by
  have hg := h₁.sub h₂
  have hz : (∫ ξ in -B..B, ‖(g₁ - g₂) ξ‖ ^ 2) = 0 := by
    have he := (sample_norm_eq hB hT hBT hg).2
    simpa [bandLimitedSignal_sub hB h₁ h₂, hs] using he
  have hb : -B ≤ B := by linarith
  rw [intervalIntegral.integral_of_le hb] at hz
  have hzero := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg ‖(g₁ - g₂) x‖)
    (hg.integrable_norm_pow (p := 2) (by norm_num))).1 hz
  have hae : g₁ =ᵐ[volume.restrict (Ioc (-B) B)] g₂ := by
    filter_upwards [hzero] with ξ hξ
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    have hx : ‖g₁ ξ - g₂ ξ‖ ^ 2 = 0 := hξ
    nlinarith
  exact ⟨hae, bandLimitedSignal_congr_ae hB hae⟩

private lemma centeredIntegral_sinc (P t : ℝ) :
    (∫ ξ in -(P / 2)..P / 2, Complex.exp (((2 * Real.pi * ξ * t : ℝ) : ℂ) * Complex.I)) =
      P • (Real.sinc (Real.pi * (t * P)) : ℂ) := by
  calc
    _ = P • ∫ x in (-(1 / 2 : ℝ))..(1 / 2),
        Complex.exp (((2 * Real.pi * (x * P) * t : ℝ) : ℂ) * Complex.I) := by
      have hc := intervalIntegral.smul_integral_comp_mul_right
        (a := -(1 / 2 : ℝ)) (b := 1 / 2)
        (fun ξ : ℝ => Complex.exp (((2 * Real.pi * ξ * t : ℝ) : ℂ) * Complex.I)) P
      rw [show -(1 / 2 : ℝ) * P = -(P / 2) by ring, show (1 / 2 : ℝ) * P = P / 2 by ring] at hc
      exact hc.symm
    _ = P • (Real.sinc (Real.pi * (t * P)) : ℂ) := by
      have he (x : ℝ) :
          Complex.exp (((2 * Real.pi * (x * P) * t : ℝ) : ℂ) * Complex.I) =
            Complex.exp (2 * Real.pi * (t * P : ℝ) * x * Complex.I) := by
        congr 1
        push_cast
        ring
      simp_rw [he]
      rw [NyquistShannon.integral_exp_two_pi_mul_I]
      have hs := NyquistShannon.ofReal_sinc_pi_mul_sub 0 (t * P)
      simp only [zero_sub, sub_zero, mul_neg, Real.sinc_neg] at hs
      rw [hs]

section Reconstruction

variable {P : ℝ} [hP : Fact (0 < P)]

private noncomputable abbrev CenteredL2 (P : ℝ) [Fact (0 < P)] :=
  Lp ℂ 2 (AddCircle.haarAddCircle (T := P))

private noncomputable def centeredLp (f : ℝ → ℂ)
    (hf : MemLp f 2 (volume.restrict (Ioc (-(P / 2)) (-(P / 2) + P)))) : CenteredL2 P :=
  hf.memLp_liftIoc.haarAddCircle.toLp (AddCircle.liftIoc P (-(P / 2)) f)

private lemma centeredLp_coe (f : ℝ → ℂ)
    (hf : MemLp f 2 (volume.restrict (Ioc (-(P / 2)) (-(P / 2) + P)))) :
    (centeredLp f hf : AddCircle P → ℂ) =ᵐ[AddCircle.haarAddCircle]
      AddCircle.liftIoc P (-(P / 2)) f :=
  hf.memLp_liftIoc.haarAddCircle.coeFn_toLp

private lemma inner_centeredLp (f g : ℝ → ℂ)
    (hf : MemLp f 2 (volume.restrict (Ioc (-(P / 2)) (-(P / 2) + P))))
    (hg : MemLp g 2 (volume.restrict (Ioc (-(P / 2)) (-(P / 2) + P)))) :
    inner ℂ (centeredLp f hf) (centeredLp g hg) =
      P⁻¹ • ∫ ξ in -(P / 2)..P / 2, conj (f ξ) * g ξ := by
  rw [MeasureTheory.L2.inner_def]
  calc
    _ = ∫ u : AddCircle P, AddCircle.liftIoc P (-(P / 2)) (fun ξ => conj (f ξ) * g ξ) u
        ∂AddCircle.haarAddCircle := by
      apply integral_congr_ae
      filter_upwards [centeredLp_coe f hf, centeredLp_coe g hg] with u hfu hgu
      rw [RCLike.inner_apply', hfu, hgu]
      rfl
    _ = _ := by
      rw [AddCircle.integral_haarAddCircle, AddCircle.integral_liftIoc_eq_intervalIntegral]
      rw [show -(P / 2) + P = P / 2 by ring]

private lemma fourierCoeff_centeredLp (f : ℝ → ℂ)
    (hf : MemLp f 2 (volume.restrict (Ioc (-(P / 2)) (-(P / 2) + P)))) (n : ℤ) :
    fourierCoeff (centeredLp f hf : AddCircle P → ℂ) n =
      fourierCoeffOn (lt_add_of_pos_right (-(P / 2)) hP.out) f n := by
  rw [fourierCoeff_congr_ae (centeredLp_coe f hf), fourierCoeff_liftIoc_eq]

private noncomputable def pointPhase (t ξ : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * ξ * (-t) : ℝ) : ℂ) * Complex.I)

private lemma conj_pointPhase (t ξ : ℝ) :
    conj (pointPhase t ξ) = Complex.exp (((2 * Real.pi * ξ * t : ℝ) : ℂ) * Complex.I) := by
  rw [pointPhase, ← Complex.exp_conj]
  congr 1
  rw [mul_neg, Complex.ofReal_neg, neg_mul, map_neg, map_mul,
    Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_neg]

omit hP in
private lemma memLp_pointPhase (t : ℝ) :
    MemLp (pointPhase t) 2 (volume.restrict (Ioc (-(P / 2)) (-(P / 2) + P))) := by
  apply MemLp.of_bound (C := 1)
  · apply Continuous.aestronglyMeasurable
    unfold pointPhase
    fun_prop
  · exact Filter.Eventually.of_forall fun ξ => (norm_positivePhase ξ (-t)).le

private noncomputable def phaseLp (t : ℝ) : CenteredL2 P :=
  centeredLp (pointPhase t) (memLp_pointPhase t)

private lemma norm_phaseLp (t : ℝ) : ‖phaseLp (P := P) t‖ = 1 := by
  let x : CenteredL2 P := phaseLp t
  change ‖x‖ = 1
  have hxx : inner ℂ x x = 1 := by
    change inner ℂ (centeredLp (pointPhase t) (memLp_pointPhase t))
      (centeredLp (pointPhase t) (memLp_pointPhase t)) = 1
    rw [inner_centeredLp]
    have h ξ : conj (pointPhase t ξ) * pointPhase t ξ = 1 := by
      rw [RCLike.conj_mul, show ‖pointPhase t ξ‖ = 1 from norm_positivePhase ξ (-t)]
      simp
    simp_rw [h, intervalIntegral.integral_const]
    rw [← smul_assoc, smul_eq_mul, show P / 2 - -(P / 2) = P by ring,
      inv_mul_cancel₀ hP.out.ne', one_smul]
  have hh := norm_sq_eq_re_inner (𝕜 := ℂ) x
  rw [hxx] at hh
  have hx : ‖x‖ ^ 2 = 1 := by simpa only [RCLike.one_re] using hh
  nlinarith [norm_nonneg x]

private lemma inner_phase_fourierLp (t : ℝ) (n : ℤ) :
    inner ℂ (phaseLp (P := P) t) (fourierLp 2 n) =
      (Real.sinc (Real.pi * (t * P + (n : ℝ))) : ℂ) := by
  rw [MeasureTheory.L2.inner_def]
  let w (ξ : ℝ) : ℂ :=
    Complex.exp (((2 * Real.pi * ξ * (t + (n : ℝ) / P) : ℝ) : ℂ) * Complex.I)
  have hw : (∫ u : AddCircle P, inner ℂ (phaseLp t u) (fourierLp 2 n u)
      ∂AddCircle.haarAddCircle) =
      ∫ u : AddCircle P, AddCircle.liftIoc P (-(P / 2)) w u ∂AddCircle.haarAddCircle := by
    apply integral_congr_ae
    filter_upwards [centeredLp_coe (pointPhase t) (memLp_pointPhase t), coeFn_fourierLp 2 n]
      with u hp hu
    rw [RCLike.inner_apply', show phaseLp t u = _ from hp, hu]
    let v : ℝ := AddCircle.equivIoc P (-(P / 2)) u
    have hv : (v : AddCircle P) = u := AddCircle.coe_equivIoc
    change conj (pointPhase t v) * fourier n u = w v
    rw [← hv, conj_pointPhase, fourier_coe_apply, ← Complex.exp_add]
    unfold w
    congr 1
    push_cast
    ring
  rw [hw, AddCircle.integral_haarAddCircle, AddCircle.integral_liftIoc_eq_intervalIntegral,
    show -(P / 2) + P = P / 2 by ring]
  unfold w
  rw [centeredIntegral_sinc, ← smul_assoc, smul_eq_mul, inv_mul_cancel₀ hP.out.ne', one_smul]
  have he : (t + (n : ℝ) / P) * P = t * P + (n : ℝ) := by
    rw [add_mul, div_mul_cancel₀ _ hP.out.ne']
  rw [he]

private lemma eval_centeredSpectrum {B : ℝ} {g : ℝ → ℂ} (hB : 0 ≤ B) (hg :
    MemLp (extendSpectrum B g) 2 (volume.restrict (Ioc (-(P / 2)) (-(P / 2) + P))))
    (hsub : Ioc (-B) B ⊆ Ioc (-(P / 2)) (P / 2)) (t : ℝ) :
    P • inner ℂ (phaseLp t) (centeredLp (extendSpectrum B g) hg) = bandLimitedSignal B g t := by
  change P • inner ℂ (centeredLp (pointPhase t) (memLp_pointPhase t))
    (centeredLp (extendSpectrum B g) hg) = _
  rw [inner_centeredLp, ← smul_assoc, smul_eq_mul, mul_inv_cancel₀ hP.out.ne', one_smul]
  rw [bandLimitedSignal, ← integral_extend hB hsub]
  apply intervalIntegral.integral_congr
  intro ξ _
  simp only [extendSpectrum, indicator_mul_left, conj_pointPhase]
  exact mul_comm _ _

end Reconstruction

/-- The sinc term contributed by the sample at time `nT`, using `Real.sinc 0 = 1`. -/
noncomputable def sincSampleTerm (B T : ℝ) (g : ℝ → ℂ) (n : ℤ) (t : ℝ) : ℂ :=
  bandLimitedSignal B g ((n : ℝ) * T) *
    (Real.sinc (Real.pi * ((t - (n : ℝ) * T) / T)) : ℂ)

private lemma tendsto_symmetricIntervals :
    Filter.Tendsto (fun N : ℕ => Finset.Icc (-(N : ℤ)) (N : ℤ)) Filter.atTop Filter.atTop := by
  apply Filter.tendsto_atTop_finset_of_monotone
  · intro a b hab z hz
    rw [Finset.mem_Icc] at hz ⊢
    have h : (a : ℤ) ≤ (b : ℤ) := by exact_mod_cast hab
    exact ⟨(neg_le_neg h).trans hz.1, hz.2.trans h⟩
  · intro z
    refine ⟨(|z| : ℤ).toNat, ?_⟩
    rw [Finset.mem_Icc, Int.toNat_of_nonneg (abs_nonneg z)]
    exact ⟨neg_abs_le z, le_abs_self z⟩

private lemma fourierCoeffOn_right_congr {a b c : ℝ} (hab : a < b) (hac : a < c)
    (h : b = c) (f : ℝ → ℂ) (n : ℤ) : fourierCoeffOn hab f n = fourierCoeffOn hac f n := by
  subst c
  rfl

/-- The cardinal series converges absolutely to the band-limited signal at each time. Its symmetric
partial sums, with all indices `-N` through `N`, converge uniformly on the whole real line.
The spectrum is square-integrable on the band and the spacing satisfies `2 * B * T ≤ 1`. -/
lemma sinc_reconstruction {B T : ℝ} {g : ℝ → ℂ} (hB : 0 ≤ B) (hT : 0 < T)
    (hBT : 2 * B * T ≤ 1) (hg : MemLp g 2 (volume.restrict (Ioc (-B) B))) :
    (∀ t, Summable (fun n : ℤ => ‖sincSampleTerm B T g n t‖) ∧
      HasSum (fun n : ℤ => sincSampleTerm B T g n t) (bandLimitedSignal B g t)) ∧
    TendstoUniformly
      (fun N : ℕ => fun t : ℝ => ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), sincSampleTerm B T g n t)
      (bandLimitedSignal B g) Filter.atTop := by
  let P : ℝ := T⁻¹
  have hp : 0 < P := inv_pos.mpr hT
  let factP : Fact (0 < P) := ⟨hp⟩
  have hend : -(P / 2) + P = P / 2 := by ring
  have hsub : Ioc (-B) B ⊆ Ioc (-(P / 2)) (P / 2) := Ioc_subset_centered hT hBT
  have hext := (memLp_extendSpectrum hg).mono_measure
    (Measure.restrict_le_self (s := Ioc (-(P / 2)) (-(P / 2) + P)))
  let G : CenteredL2 P := centeredLp (extendSpectrum B g) hext
  let term (n : ℤ) : CenteredL2 P := fourierCoeff G (-n) • fourierLp 2 (-n)
  have hs : HasSum term G := (Equiv.neg ℤ).hasSum_iff.mpr (hasSum_fourier_series_L2 G)
  let E (t : ℝ) : CenteredL2 P →L[ℂ] ℂ := (P : ℂ) • innerSL ℂ (phaseLp t)
  have hE (t : ℝ) : E t G = bandLimitedSignal B g t := by
    simpa only [E, G, smul_apply, innerSL_apply_apply, Complex.real_smul, smul_eq_mul] using
      (eval_centeredSpectrum hB hext hsub t)
  have hterm (t : ℝ) (n : ℤ) : E t (term n) = sincSampleTerm B T g n t := by
    have hc : fourierCoeff G (-n) = (T : ℂ) * bandLimitedSignal B g ((n : ℝ) * T) := by
      rw [show G = centeredLp (extendSpectrum B g) hext by rfl, fourierCoeff_centeredLp,
        fourierCoeffOn_right_congr _ (neg_lt_self (half_pos hp)) hend]
      exact fourierCoeffOn_extendSpectrum hB hT hBT n
    simp only [E, term, smul_apply, map_smul, innerSL_apply_apply, smul_eq_mul, hc,
      inner_phase_fourierLp, Int.cast_neg, sincSampleTerm]
    have ht : t * P + -(n : ℝ) = (t - (n : ℝ) * T) / T := by
      change t * T⁻¹ + -(n : ℝ) = (t - (n : ℝ) * T) / T
      rw [sub_div, mul_div_cancel_right₀ _ hT.ne', div_eq_mul_inv, sub_eq_add_neg]
    rw [ht]
    have hTP : (T : ℂ) * (P : ℂ) = 1 := by
      simp only [P, Complex.ofReal_inv, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hT.ne')]
    rw [mul_mul_mul_comm, hTP, one_mul]
  constructor
  · intro t
    have h := (E t).hasSum hs
    have ht : HasSum (fun n : ℤ => sincSampleTerm B T g n t) (bandLimitedSignal B g t) := by
      simpa only [Function.comp_apply, hterm t, hE t] using h
    exact ⟨ht.summable.norm, ht⟩
  · let K (N : ℕ) := ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), term n
    have hk : Filter.Tendsto K Filter.atTop (nhds G) := hs.comp tendsto_symmetricIntervals
    apply Metric.tendstoUniformly_iff.2
    intro ε hε
    have hev := (Metric.tendsto_nhds.1 hk) (ε / P) (div_pos hε hp)
    filter_upwards [hev] with N hN
    intro t
    have hsum : E t (K N) = ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), sincSampleTerm B T g n t := by
      simp only [K, map_sum, hterm t]
    rw [← hE t, ← hsum, dist_eq_norm, ← map_sub]
    calc
      ‖E t (G - K N)‖ = P * ‖inner ℂ (phaseLp t) (G - K N)‖ := by
        simp only [E, smul_apply, innerSL_apply_apply, norm_smul,
          Complex.norm_real, Real.norm_of_nonneg hp.le]
      _ ≤ P * ‖G - K N‖ := by
        have h := norm_inner_le_norm (𝕜 := ℂ) (phaseLp (P := P) t) (G - K N)
        simpa only [norm_phaseLp, one_mul] using mul_le_mul_of_nonneg_left h hp.le
      _ < ε := by
        rw [dist_comm, dist_eq_norm] at hN
        exact (mul_comm P _).trans_lt ((lt_div_iff₀ hp).1 hN)

section Representative

open FourierTransform
open scoped FourierTransform InnerProductSpace

private lemma inverseFourier_eq_bandLimitedSignal {B : ℝ} (hB : 0 ≤ B) (g : ℝ → ℂ) (t : ℝ) :
    𝓕⁻ (extendSpectrum B g) t = bandLimitedSignal B g t := by
  have hb : -B ≤ B := by linarith
  rw [Real.fourierInv_eq', bandLimitedSignal, intervalIntegral.integral_of_le hb,
    ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun ξ => ?_
  have hin : inner ℝ ξ t = ξ * t := by
    rw [real_inner_comm t ξ]
    rfl
  change Complex.exp (↑(2 * π * inner ℝ ξ t) * Complex.I) • extendSpectrum B g ξ = _
  rw [hin, ← mul_assoc, smul_eq_mul, extendSpectrum, indicator_mul_left]
  exact mul_comm _ _

private lemma integral_mul_fourierInv_swap {f g : ℝ → ℂ} (hf : Integrable f)
    (hg : Integrable g) : (∫ t, g t * 𝓕⁻ f t) = ∫ ξ, 𝓕⁻ g ξ * f ξ := by
  have hflip : (-(innerₗ ℝ)).flip = -(innerₗ ℝ) := by
    apply LinearMap.ext
    intro t
    apply LinearMap.ext
    intro ξ
    change -(inner ℝ ξ t) = -(inner ℝ t ξ)
    rw [real_inner_comm]
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := -(innerₗ ℝ))
    Real.continuous_fourierChar (continuous_neg.comp continuous_inner) hf hg
  rw [hflip] at h
  change (∫ t, 𝓕⁻ f t • g t) = ∫ ξ, f ξ • 𝓕⁻ g ξ at h
  simpa only [smul_eq_mul, mul_comm] using h

/-- A square-integrable function whose `L²` Fourier transform vanishes almost everywhere off
`[-B, B]` agrees almost everywhere with the continuous inverse integral of its spectrum. -/
lemma ae_eq_bandLimitedSignal {B : ℝ} (x : Lp ℂ 2 (volume : Measure ℝ))
    (hx : ∀ᵐ ξ ∂(volume : Measure ℝ), ξ ∉ Icc (-B) B → (𝓕 x) ξ = 0) :
    (x : ℝ → ℂ) =ᵐ[volume] bandLimitedSignal B (𝓕 x : Lp ℂ 2 volume) := by
  rcases lt_or_ge B 0 with hB | hB
  · have hz : ((𝓕 x : Lp ℂ 2 volume) : ℝ → ℂ) =ᵐ[volume] 0 := by
      filter_upwards [hx] with ξ hξ
      exact hξ fun h => by linarith [h.1, h.2]
    have hF : (𝓕 x : Lp ℂ 2 volume) = 0 := (Lp.eq_zero_iff_ae_eq_zero).2 hz
    have hx0 : x = 0 := by
      have h : (𝓕⁻ (𝓕 x : Lp ℂ 2 volume) : Lp ℂ 2 volume) = x := fourierInv_fourier_eq x
      rw [← h, hF]
      exact map_zero _
    have hb : bandLimitedSignal B (𝓕 x : Lp ℂ 2 volume) = fun _ => 0 := by
      funext t
      rw [bandLimitedSignal, intervalIntegral.integral_of_ge (by linarith), neg_eq_zero]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_restrict_of_ae hz] with ξ hξ
      simp [hξ]
    rw [hb, hx0]
    exact Lp.coeFn_zero _ _ _
  let G : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 x
  have hg := (Lp.memLp G).mono_measure (Measure.restrict_le_self (s := Ioc (-B) B))
  have hband : extendSpectrum B (G : ℝ → ℂ) =ᵐ[volume] (G : ℝ → ℂ) := by
    have hleft : ∀ᵐ ξ ∂(volume : Measure ℝ), ξ ≠ -B := by
      simp [ae_iff]
    filter_upwards [hleft, hx] with ξ hne hxξ
    by_cases hin : ξ ∈ Ioc (-B) B
    · exact indicator_of_mem hin _
    · rw [extendSpectrum, indicator_of_notMem hin]
      exact (hxξ fun hmem => hin ⟨lt_of_le_of_ne hmem.1 (Ne.symm hne), hmem.2⟩).symm
  have hi : Integrable (G : ℝ → ℂ) := by
    refine Integrable.congr ?_ hband
    exact (integrable_indicator_iff measurableSet_Ioc).2 (hg.integrable (by norm_num))
  have hpoint (t : ℝ) : 𝓕⁻ (G : ℝ → ℂ) t = bandLimitedSignal B G t :=
    (Real.fourierInv_congr_ae hband t).symm.trans (inverseFourier_eq_bandLimitedSignal hB G t)
  apply ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp x).locallyIntegrable (by norm_num))
    (continuous_bandLimitedSignal.locallyIntegrable)
  intro u hdiff hcompact
  have hcomp : HasCompactSupport (Complex.ofRealCLM ∘ u) := hcompact.comp_left rfl
  have hd := Complex.ofRealCLM.contDiff.comp hdiff
  let φ : SchwartzMap ℝ ℂ := hcomp.toSchwartzMap hd
  have hφ (t : ℝ) : φ t = (u t : ℂ) := rfl
  have htest := congrArg (fun d : TemperedDistribution ℝ ℂ => d φ)
    (Lp.fourierInv_toTemperedDistribution_eq G)
  change (𝓕⁻ (G : TemperedDistribution ℝ ℂ)) φ = ((𝓕⁻ G : Lp ℂ 2 volume) :
    TemperedDistribution ℝ ℂ) φ at htest
  rw [show 𝓕⁻ G = x from fourierInv_fourier_eq x] at htest
  simp only [TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply,
    smul_eq_mul, SchwartzMap.fourierInv_coe] at htest
  calc
    (∫ t, u t • x t) = ∫ t, φ t * x t := by simp only [hφ, Complex.real_smul]
    _ = ∫ ξ, 𝓕⁻ (φ : ℝ → ℂ) ξ * G ξ := htest.symm
    _ = ∫ t, φ t * 𝓕⁻ (G : ℝ → ℂ) t := (integral_mul_fourierInv_swap hi φ.integrable).symm
    _ = ∫ t, u t • bandLimitedSignal B G t := by simp only [hφ, hpoint, Complex.real_smul]


/-- The continuous band integral represents the inverse `L²` transform of the zero-extended
spectrum. In particular, its `L²` Fourier transform is the given spectrum with that extension. -/
lemma inverseFourier_extendSpectrum_ae_eq {B : ℝ} {g : ℝ → ℂ} (hB : 0 ≤ B)
    (hg : MemLp g 2 (volume.restrict (Ioc (-B) B))) :
    (𝓕⁻ ((memLp_extendSpectrum hg).toLp (extendSpectrum B g)) : Lp ℂ 2 volume) =ᵐ[volume]
      bandLimitedSignal B g := by
  let G := (memLp_extendSpectrum hg).toLp (extendSpectrum B g)
  let x : Lp ℂ 2 (volume : Measure ℝ) := 𝓕⁻ G
  have hG : 𝓕 x = G := fourier_fourierInv_eq G
  have hcoe := (memLp_extendSpectrum hg).coeFn_toLp
  have hsupport : ∀ᵐ ξ ∂(volume : Measure ℝ), ξ ∉ Icc (-B) B → (𝓕 x) ξ = 0 := by
    rw [hG]
    filter_upwards [hcoe] with ξ hξ hmem
    rw [show G ξ = extendSpectrum B g ξ from hξ, extendSpectrum, indicator_of_notMem]
    exact fun hm => hmem ⟨hm.1.le, hm.2⟩
  have hrep := ae_eq_bandLimitedSignal x hsupport
  rw [hG] at hrep
  have hband : bandLimitedSignal B (G : ℝ → ℂ) = bandLimitedSignal B g := by
    apply bandLimitedSignal_congr_ae hB
    filter_upwards [ae_restrict_of_ae hcoe, ae_restrict_mem measurableSet_Ioc] with ξ hξ hm
    rw [show G ξ = extendSpectrum B g ξ from hξ, extendSpectrum, indicator_of_mem hm]
  rwa [hband] at hrep

end Representative

open scoped FourierTransform

/-- The Nyquist–Shannon theorem for a square-integrable spectrum on `[-B, B]`: for `0 ≤ B` and
positive `T` with `2 * B * T ≤ 1`, the continuous inverse integral has square-summable samples
with the exact weighted energy identity, equal samples determine the spectrum almost everywhere
and the signal everywhere, and the cardinal sinc series is absolutely convergent pointwise and
uniformly convergent along symmetric partial sums. The last two clauses identify the continuous
representative for the spectrum and for any ordinary `L²` signal supported in frequency on the band.
The cited theorems, stated for a positive band, are the special case `0 < B`; at `B = 0` every
signal is zero and each clause holds trivially.

See Vetterli–Kovačević–Goyal, *Foundations of Signal Processing* (2014, v1.1), §5.4.2,
Definitions 5.12–5.13 and Theorems 5.14–5.15, and §4.5.2, Theorems 4.14–4.15. -/
theorem nyquistShannon_sampling_l2 {B T : ℝ} {g : ℝ → ℂ} (hB : 0 ≤ B) (hT : 0 < T)
    (hBT : 2 * B * T ≤ 1) (hg : MemLp g 2 (volume.restrict (Ioc (-B) B))) :
    Continuous (bandLimitedSignal B g) ∧
    (Summable (fun n : ℤ => ‖bandLimitedSignal B g ((n : ℝ) * T)‖ ^ 2) ∧
      (∫ ξ in -B..B, ‖g ξ‖ ^ 2) = T * ∑' n : ℤ, ‖bandLimitedSignal B g ((n : ℝ) * T)‖ ^ 2) ∧
    (∀ g' : ℝ → ℂ, MemLp g' 2 (volume.restrict (Ioc (-B) B)) →
      (∀ n : ℤ, bandLimitedSignal B g ((n : ℝ) * T) = bandLimitedSignal B g' ((n : ℝ) * T)) →
      (g =ᵐ[volume.restrict (Ioc (-B) B)] g') ∧ bandLimitedSignal B g = bandLimitedSignal B g') ∧
    (∀ t, Summable (fun n : ℤ => ‖sincSampleTerm B T g n t‖) ∧
      bandLimitedSignal B g t = ∑' n : ℤ, sincSampleTerm B T g n t) ∧
    TendstoUniformly
      (fun N : ℕ => fun t : ℝ => ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), sincSampleTerm B T g n t)
      (bandLimitedSignal B g) Filter.atTop ∧
    ((𝓕⁻ ((memLp_extendSpectrum hg).toLp (extendSpectrum B g)) : Lp ℂ 2 volume) =ᵐ[volume]
      bandLimitedSignal B g) ∧
    (∀ x : Lp ℂ 2 (volume : Measure ℝ),
      (∀ᵐ ξ ∂(volume : Measure ℝ), ξ ∉ Icc (-B) B → (𝓕 x) ξ = 0) →
      (x : ℝ → ℂ) =ᵐ[volume] bandLimitedSignal B (𝓕 x : Lp ℂ 2 volume)) := by
  obtain ⟨hs, hu⟩ := sinc_reconstruction hB hT hBT hg
  refine ⟨continuous_bandLimitedSignal, sample_norm_eq hB hT hBT hg,
    fun _ hg' h => bandLimitedSignal_eq_of_samples hB hT hBT hg hg' h,
    fun t => ⟨(hs t).1, (hs t).2.tsum_eq.symm⟩, hu,
    inverseFourier_extendSpectrum_ae_eq hB hg, ae_eq_bandLimitedSignal⟩

end MathlibExt.Analysis.Fourier.NyquistShannonL2
