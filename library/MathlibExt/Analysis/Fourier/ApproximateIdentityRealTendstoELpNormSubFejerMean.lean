/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.Analysis.Fourier.ApproximateIdentityReal


/-!
# Fejér means of the Fourier integral in `L¹(ℝ)`

A normalized sinc-squared kernel identifies the Fejér means with a rescaled convolution.
Fourier inversion gives its mass, and the approximate-identity theorem gives convergence
for every integrable complex-valued function.

## Main results

* `MathlibExt.Analysis.Fourier.ApproximateIdentityRealWanted.tendsto_eLpNorm_sub_fejerMean`:
  Fejér means converge in `L¹(ℝ)` as the real parameter tends to infinity.

Source: D. Jerison, MIT 18.103 (Fall 2013), Fourier Integrals on $L^2(\mathbb{R})$ and
$L^1(\mathbb{R})$, §1, equation (1) and Theorem 3,
<https://math.mit.edu/~jerison/103/handouts/fourierint1.13.pdf>.
-/

@[expose] public section

namespace MathlibExt.Analysis.Fourier.ApproximateIdentityRealWanted

open MeasureTheory Real

private lemma integrable_sinc_sq : Integrable (fun x : ℝ => sinc x ^ 2) := by
  refine (integrable_inv_one_add_sq.const_mul 2).mono' (by fun_prop) ?_
  apply Filter.Eventually.of_forall
  intro x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have h₁ : sinc x ^ 2 ≤ 1 := by nlinarith [abs_le.mp (abs_sinc_le_one x)]
  have h₂ : sinc x ^ 2 * x ^ 2 ≤ 1 := by
    by_cases hx : x = 0
    · simp [hx]
    rw [sinc_of_ne_zero hx]
    have hs : sin x ^ 2 ≤ 1 := by nlinarith [sin_le_one x, neg_one_le_sin x]
    convert hs using 1; field_simp
  have hp : 0 < 1 + x ^ 2 := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hp]
  nlinarith

private lemma weighted_exp (c : ℂ) (hc : c ≠ 0) :
    (∫ t in (0 : ℝ)..1, (1 - (t : ℂ)) * Complex.exp (c * t)) =
      (Complex.exp c - 1 - c) / c ^ 2 := by
  have hd (t : ℝ) : HasDerivAt
      (fun t : ℝ => (1 - (t : ℂ)) * Complex.exp (c * t) / c +
        Complex.exp (c * t) / c ^ 2)
      ((1 - (t : ℂ)) * Complex.exp (c * t)) t := by
    have he : HasDerivAt (fun t : ℝ => Complex.exp (c * t))
        (c * Complex.exp (c * t)) t := by
      simpa only [mul_one, mul_comm] using! ((Complex.hasDerivAt_exp (c * t)).comp (t : ℂ)
        ((hasDerivAt_id (t : ℂ)).const_mul c)).comp_ofReal
    have ha : HasDerivAt (fun s : ℝ => 1 - (s : ℂ)) (-1) t := by
      simpa only [id_eq, neg_mul, mul_one] using
        ((hasDerivAt_id (t : ℂ)).comp_ofReal).const_sub 1
    convert ((ha.mul he).div_const c).add (he.div_const (c ^ 2)) using 1
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [Complex.ofReal_zero, Complex.ofReal_one, mul_zero, Complex.exp_zero, sub_zero,
    mul_one, sub_self, zero_mul, zero_div]
  field_simp
  ring

private lemma triangle_exp (c : ℂ) (hc : c ≠ 0) :
    (∫ t in (-1 : ℝ)..1, ((max (1 - |t|) 0 : ℝ) : ℂ) * Complex.exp (c * t)) =
      (Complex.exp c + Complex.exp (-c) - 2) / c ^ 2 := by
  have hp (d : ℂ) :
      (∫ t in (0 : ℝ)..1, ((max (1 - |t|) 0 : ℝ) : ℂ) * Complex.exp (d * t)) =
        ∫ t in (0 : ℝ)..1, (1 - (t : ℂ)) * Complex.exp (d * t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    dsimp only
    have ht' : 0 ≤ t ∧ t ≤ 1 := by simpa using ht
    rw [abs_of_nonneg ht'.1, max_eq_left (sub_nonneg.mpr ht'.2), Complex.ofReal_sub,
      Complex.ofReal_one]
  have hn :
      (∫ t in (-1 : ℝ)..0, ((max (1 - |t|) 0 : ℝ) : ℂ) * Complex.exp (c * t)) =
        ∫ t in (0 : ℝ)..1, ((max (1 - |t|) 0 : ℝ) : ℂ) * Complex.exp (-c * t) := by
    simpa only [neg_neg, neg_zero, abs_neg, Complex.ofReal_neg, mul_neg, neg_mul] using
      (intervalIntegral.integral_comp_neg
        (fun t => ((max (1 - |t|) 0 : ℝ) : ℂ) * Complex.exp (c * t))
        (a := (0 : ℝ)) (b := 1)).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (b := (0 : ℝ)) (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), hn, hp, hp,
    weighted_exp c hc, weighted_exp (-c) (neg_ne_zero.mpr hc)]
  field_simp
  ring

private lemma triangle_kernel (x : ℝ) :
    (∫ t in (-1 : ℝ)..1, ((max (1 - |t|) 0 : ℝ) : ℂ) *
      Complex.exp ((x : ℂ) * t * Complex.I)) = (sinc (x / 2) ^ 2 : ℝ) := by
  by_cases hx : x = 0
  · subst x
    have hp :
        (∫ t in (0 : ℝ)..1, ((max (1 - |t|) 0 : ℝ) : ℂ)) = (1 / 2 : ℂ) := by
      calc
        _ = ∫ t in (0 : ℝ)..1, 1 - (t : ℂ) := by
          apply intervalIntegral.integral_congr
          intro t ht
          dsimp only
          have ht' : 0 ≤ t ∧ t ≤ 1 := by simpa using ht
          rw [abs_of_nonneg ht'.1, max_eq_left (sub_nonneg.mpr ht'.2)]
          norm_cast
        _ = _ := by
          rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
            (Continuous.intervalIntegrable (by fun_prop) _ _)]
          rw [intervalIntegral.integral_ofReal]
          norm_num
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, zero_div, sinc_zero,
      one_pow, Complex.ofReal_one]
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := (0 : ℝ))
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have hn := intervalIntegral.integral_comp_neg
      (fun t : ℝ => ((max (1 - |t|) 0 : ℝ) : ℂ)) (a := (0 : ℝ)) (b := 1)
    simp only [abs_neg, neg_zero] at hn
    rw [← hn, hp]
    norm_num
  have hc : (x : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hx) Complex.I_ne_zero
  have he := triangle_exp ((x : ℂ) * Complex.I) hc
  have hcos : cos x = 1 - 2 * sin (x / 2) ^ 2 := by
    have h := cos_two_mul (x / 2)
    rw [show 2 * (x / 2) = x by ring] at h
    nlinarith [sin_sq_add_cos_sq (x / 2)]
  calc
    _ = (Complex.exp ((x : ℂ) * Complex.I) +
        Complex.exp (-((x : ℂ) * Complex.I)) - 2) / ((x : ℂ) * Complex.I) ^ 2 := by
      simpa only [mul_assoc, mul_comm _ Complex.I] using he
    _ = _ := by
      rw [show -((x : ℂ) * Complex.I) = (-x : ℝ) * Complex.I by simp,
        Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, cos_neg, sin_neg,
        sinc_of_ne_zero (div_ne_zero hx (by norm_num)), hcos]
      push_cast
      field_simp
      simp only [Complex.I_sq]
      ring

open scoped FourierTransform

private noncomputable def triangle (x : ℝ) : ℂ := (max (1 - |x|) 0 : ℝ)

private lemma triangle_zero (x : ℝ) (hx : x ∉ Set.Ioo (-1 : ℝ) 1) : triangle x = 0 := by
  have h : 1 ≤ |x| := by
    by_contra hn
    have ha := abs_lt.mp (lt_of_not_ge hn)
    exact hx ⟨ha.1, ha.2⟩
  simp only [triangle, max_eq_right (sub_nonpos.mpr h), Complex.ofReal_zero]

private lemma triangle_integrable : Integrable triangle := by
  apply Continuous.integrable_of_hasCompactSupport (by unfold triangle; fun_prop)
  apply HasCompactSupport.intro (isCompact_Icc : IsCompact (Set.Icc (-1 : ℝ) 1))
  intro x hx
  apply triangle_zero x
  intro h
  exact hx ⟨h.1.le, h.2.le⟩

private lemma triangle_fourier (w : ℝ) :
    𝓕 triangle w = (sinc (π * w) ^ 2 : ℝ) := by
  rw [Real.fourier_eq]
  simp only [RCLike.inner_apply, conj_trivial, Circle.smul_def, Real.fourierChar_apply,
    smul_eq_mul]
  have h : (fun t : ℝ => Complex.exp ((2 * π * -(w * t) : ℝ) * Complex.I) * triangle t) =
      (Set.Ioc (-1 : ℝ) 1).indicator
        (fun t : ℝ => Complex.exp ((2 * π * -(w * t) : ℝ) * Complex.I) * triangle t) := by
    funext t
    by_cases ht : t ∈ Set.Ioc (-1 : ℝ) 1
    · simp only [Set.indicator_of_mem ht]
    · simp only [Set.indicator_of_notMem ht, triangle_zero t (fun h => ht ⟨h.1, h.2.le⟩),
        mul_zero]
  rw [h, integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have he := triangle_kernel (-2 * π * w)
  rw [show (-2 * π * w) / 2 = -(π * w) by ring, sinc_neg] at he
  convert he using 1
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only [triangle]
  rw [mul_comm _ (Complex.exp _)]
  congr 2
  push_cast
  ring

private noncomputable def fejerKernel (x : ℝ) : ℝ := (1 / (2 * π)) * sinc (x / 2) ^ 2

private lemma fejerKernel_mass : (∫ x, fejerKernel x) = 1 := by
  have hF : Integrable (𝓕 triangle) := by
    rw [show 𝓕 triangle = fun w : ℝ => ((sinc (π * w) ^ 2 : ℝ) : ℂ) by
      funext w; exact triangle_fourier w]
    exact (integrable_sinc_sq.comp_mul_left' pi_ne_zero).ofReal (𝕜 := ℂ)
  have h := triangle_integrable.fourierInv_fourier_eq hF
    (show ContinuousAt triangle 0 by unfold triangle; fun_prop)
  simp only [fourierInv_eq, RCLike.inner_apply, conj_trivial, zero_mul,
    AddChar.map_zero_eq_one, one_smul, triangle, abs_zero, sub_zero, zero_le_one,
    sup_of_le_left, Complex.ofReal_one] at h
  simp_rw [triangle_fourier] at h
  rw [integral_complex_ofReal] at h
  have hm : (∫ x : ℝ, sinc (π * x) ^ 2) = 1 := by exact_mod_cast h
  rw [Measure.integral_comp_mul_left (fun x : ℝ => sinc x ^ 2) π,
    abs_of_pos (inv_pos.mpr pi_pos), smul_eq_mul] at hm
  unfold fejerKernel
  rw [integral_const_mul]
  have hi := Measure.integral_comp_mul_left (fun x : ℝ => sinc x ^ 2) (1 / 2 : ℝ)
  simp only [one_div, inv_inv, abs_of_pos (by norm_num : (0 : ℝ) < 2), smul_eq_mul] at hi
  have he : (∫ x : ℝ, sinc (x / 2) ^ 2) = 2 * ∫ x : ℝ, sinc x ^ 2 := by
    simpa only [div_eq_mul_inv, one_mul, mul_comm (2⁻¹ : ℝ)] using! hi
  rw [he]
  field_simp at hm ⊢
  linarith

private lemma fejerKernel_frequency {N : ℝ} (x : ℝ) :
    (1 / (2 * π) : ℂ) *
      (∫ ξ in -N..N, ((max (1 - |ξ / N|) 0 : ℝ) : ℂ) *
        Complex.exp ((x : ℂ) * ξ * Complex.I)) = (N * fejerKernel (N * x) : ℝ) := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  have hi := intervalIntegral.smul_integral_comp_mul_left
    (fun ξ : ℝ => ((max (1 - |ξ / N|) 0 : ℝ) : ℂ) *
      Complex.exp ((x : ℂ) * ξ * Complex.I)) N (a := (-1 : ℝ)) (b := 1)
  simp only [mul_neg_one, mul_one] at hi
  have he : (∫ t in (-1 : ℝ)..1, ((max (1 - |N * t / N|) 0 : ℝ) : ℂ) *
      Complex.exp ((x : ℂ) * ((N * t : ℝ) : ℂ) * Complex.I)) = (sinc (N * x / 2) ^ 2 : ℝ) := by
    convert triangle_kernel (N * x) using 1
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [mul_div_cancel_left₀ t hN]
    congr 2
    push_cast
    ring
  rw [← hi, he]
  simp only [fejerKernel, Complex.real_smul]
  push_cast
  ring

open scoped Convolution

private lemma fejerMean_convolution {f : ℝ → ℂ} (hf : Integrable f) {N : ℝ} (x : ℝ) :
    (1 / (2 * π) : ℂ) *
      (∫ ξ in -N..N, ((max (1 - |ξ / N|) 0 : ℝ) : ℂ) *
        (∫ y : ℝ, Complex.exp (-(y * ξ * Complex.I)) * f y) *
          Complex.exp (x * ξ * Complex.I)) =
      ((fun y => N * fejerKernel (N * y)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x := by
  -- Negative `N` reduces to `-N` by evenness of the kernel; `N = 0` makes both sides vanish.
  wlog hN : 0 < N generalizing N with H
  · rcases (not_lt.mp hN).lt_or_eq with hN | rfl
    · have h := H (N := -N) (neg_pos.mpr hN)
      have hk (y : ℝ) : -N * fejerKernel (-N * y) = -(N * fejerKernel (N * y)) := by
        simp only [fejerKernel, neg_mul, neg_div, sinc_neg]
      simp only [neg_neg, div_neg, abs_neg, hk, convolution_lsmul, neg_smul, integral_neg] at h
      rw [intervalIntegral.integral_symm, convolution_lsmul, mul_neg, h, neg_neg]
    · simp [convolution]
  let μ : Measure ℝ := volume.restrict (Set.Ioc (-N) N)
  let g : ℝ × ℝ → ℂ := fun p => ((max (1 - |p.1 / N|) 0 : ℝ) : ℂ) *
    Complex.exp (-(p.2 * p.1 * Complex.I)) * f p.2 * Complex.exp (x * p.1 * Complex.I)
  have hweight : Integrable (fun ξ : ℝ => ((max (1 - |ξ / N|) 0 : ℝ) : ℂ)) μ := by
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : -N ≤ N)).mp
      (Continuous.intervalIntegrable (by fun_prop) _ _)
  have hm : AEStronglyMeasurable g (μ.prod volume) := by
    have h : AEStronglyMeasurable (fun p : ℝ × ℝ =>
        (((max (1 - |p.1 / N|) 0 : ℝ) : ℂ) *
          Complex.exp (-(p.2 * p.1 * Complex.I)) * Complex.exp (x * p.1 * Complex.I)) *
            f p.2) (μ.prod volume) :=
      (show Continuous (fun p : ℝ × ℝ => ((max (1 - |p.1 / N|) 0 : ℝ) : ℂ) *
      Complex.exp (-(p.2 * p.1 * Complex.I)) * Complex.exp (x * p.1 * Complex.I)) by
        fun_prop).aestronglyMeasurable.mul hf.aestronglyMeasurable.comp_snd
    convert h using 1
    funext p
    dsimp only [g, Pi.mul_apply]
    ring
  have hg : Integrable g (μ.prod volume) := by
    refine (hweight.mul_prod hf).mono hm (Filter.Eventually.of_forall fun p => ?_)
    dsimp only [g]
    simp only [norm_mul, Complex.norm_exp, Complex.neg_re, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
      sub_zero, sub_self, add_zero, neg_zero, Real.exp_zero, mul_one, le_refl]
  have he (y ξ : ℝ) : Complex.exp (-(y * ξ * Complex.I)) *
      Complex.exp (x * ξ * Complex.I) = Complex.exp ((x - y) * ξ * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  calc
    _ = (1 / (2 * π) : ℂ) * ∫ ξ, ∫ y, g (ξ, y) ∂volume ∂μ := by
      rw [intervalIntegral.integral_of_le (by linarith : -N ≤ N)]
      congr 1
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro ξ
      have hpoint (y : ℝ) : g (ξ, y) =
          ((max (1 - |ξ / N|) 0 : ℝ) : ℂ) *
            (Complex.exp (-(y * ξ * Complex.I)) * f y) *
              Complex.exp (x * ξ * Complex.I) := by
        dsimp only [g]
        ring
      simp_rw [hpoint, integral_mul_const, integral_const_mul]
    _ = (1 / (2 * π) : ℂ) * ∫ y, ∫ ξ, g (ξ, y) ∂μ := by
      rw [integral_integral_swap hg]
    _ = ∫ y, (N * fejerKernel (N * (x - y)) : ℝ) * f y := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro y
      have hpoint (ξ : ℝ) : g (ξ, y) =
          ((max (1 - |ξ / N|) 0 : ℝ) : ℂ) *
            Complex.exp ((x - y) * ξ * Complex.I) * f y := by
        rw [← he]
        dsimp only [g]
        ring
      simp_rw [hpoint]
      rw [integral_mul_const, ← intervalIntegral.integral_of_le (by linarith : -N ≤ N)]
      rw [← mul_assoc]
      exact congrArg (· * f y) (by
        simpa only [Complex.ofReal_sub] using fejerKernel_frequency (x - y))
    _ = _ := by
      rw [convolution_lsmul]
      simpa only [sub_sub_cancel, Complex.real_smul] using
        (integral_sub_left_eq_self
          (fun y : ℝ => (N * fejerKernel (N * y)) • f (x - y)) volume x)

open Filter Topology

/--
**Fejér means of the Fourier integral converge in $L^1(\mathbb{R})$.**
For complex-valued $f \in L^1(\mathbb{R})$ with Fourier transform
$\hat f(\xi) = \int f(y) e^{-iy\xi}\,dy$, the Fejér means
$\sigma_N(x) = \frac{1}{2\pi}\int_{-N}^{N} (1 - |\xi/N|)^+ \hat f(\xi) e^{ix\xi}\,d\xi$ converge to
$f$ in $L^1(\mathbb{R})$ as $N \to \infty$.

Source: D. Jerison, MIT 18.103 (Fall 2013), Fourier Integrals on $L^2(\mathbb{R})$ and
$L^1(\mathbb{R})$, §1, equation (1) and Theorem 3,
<https://math.mit.edu/~jerison/103/handouts/fourierint1.13.pdf>.
-/
public theorem tendsto_eLpNorm_sub_fejerMean {f : ℝ → ℂ} (hf : Integrable f) :
    Tendsto (fun N : ℝ => eLpNorm (fun x : ℝ => f x - (1 / (2 * π) : ℂ) *
        ∫ ξ in -N..N, ((max (1 - |ξ / N|) 0 : ℝ) : ℂ) *
          (∫ y : ℝ, Complex.exp (-(y * ξ * Complex.I)) * f y) * Complex.exp (x * ξ * Complex.I))
        1 volume) atTop (𝓝 0)
    := by
  have h := (tendsto_eLpNorm_convolution_rescale_sub fejerKernel_mass hf).comp
    (tendsto_inv_atTop_nhdsGT_zero : Tendsto (fun N : ℝ => N⁻¹) atTop (𝓝[>] 0))
  refine h.congr' ?_
  filter_upwards with N
  have hk : (fun y : ℝ => (N⁻¹)⁻¹ * fejerKernel (y / N⁻¹)) =
      (fun y : ℝ => N * fejerKernel (N * y)) := by
    funext y
    simp only [inv_inv, div_inv_eq_mul, mul_comm y N]
  change eLpNorm
    (fun x => ((fun y => (N⁻¹)⁻¹ * fejerKernel (y / N⁻¹)) ⋆[
      ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x - f x) 1 volume = _
  rw [hk]
  change eLpNorm (((fun y => N * fejerKernel (N * y)) ⋆[
    ContinuousLinearMap.lsmul ℝ ℝ, volume] f) - f) 1 volume = _
  rw [eLpNorm_sub_comm]
  apply eLpNorm_congr_ae
  apply Eventually.of_forall
  intro x
  dsimp only [Pi.sub_apply]
  rw [fejerMean_convolution hf x]

end MathlibExt.Analysis.Fourier.ApproximateIdentityRealWanted
