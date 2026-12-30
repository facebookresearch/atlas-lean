/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.SineIntegral
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.IntegralCharFun
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-!
# Characteristic-function inversion on half-lines and intervals

For a probability law `μ` on `ℝ` with finite mean and every `x`,
`½ + π⁻¹ ∫₀^T Im(e^{-i t x} φ_μ(t)) / t dt → ½ (μ(x, ∞) + μ[x, ∞))` as `T → ∞`
(`tendsto_gilPelaez`). At an atom the limit is the mid-p value, not `μ(x, ∞)`.

Helpers: `im_cexp_mul_charFun` (`Im(e^{-i t x} φ_μ(t)) = ∫ sin(t (y - x)) dμ(y)`) and
`integral_sign_sub` (`∫ sign(y - x) dμ(y) = μ(x, ∞) + μ[x, ∞) - 1`).

`MeasureTheory.charFun_interval_inversion` computes the symmetrically truncated inversion
integral for a bounded interval. It needs no moment assumption and gives half weight to each
endpoint atom.

## Source contract

J. Gil-Pelaez, *Note on the inversion theorem*, Biometrika 38 (1951), 481–482. The finite-mean
hypothesis is stronger than Gil-Pelaez's and is used only for Fubini on `[0, T] × ℝ`.

## Attribution

The Gil-Pelaez section was copied verbatim (statements and proofs unchanged) from
`Domains/Biology/StatisticalGenetics/RareVariantInference/BurdenSKATO.lean`
(T88, open PR #1621, commit 45948b862),
section `GilPelaez`, where it feeds Davies' p-value formula. Only the namespace changed; the
sine-integral lemmas it uses now live in `MathlibExt.Analysis.SineIntegral`. PR #1621 deleted
the BurdenSKATO copies and imports this module.

## API-00 receipt (base `origin/main` f8123a751)

Reuse search of `MathlibExt`, `WantedExt`, `CSLibExt` and the pinned Mathlib for Gil-Pelaez
or Imhof inversion found nothing. Reused: Mathlib's `charFun`, `charFun_apply_real`,
`integral_integral_swap`, `tendsto_integral_filter_of_dominated_convergence`.
-/

@[expose] public section

open MeasureTheory MathlibExt.Analysis.SineIntegral

namespace MathlibExt.Analysis.GilPelaez

open Real Set Filter Topology

open Complex in
/-- For a finite measure `μ` on `ℝ`, `Im(e^{-i t x} φ_μ(t)) = ∫ sin(t (y - x)) dμ(y)`.
The probability-measure case is a special case. -/
theorem im_cexp_mul_charFun (μ : Measure ℝ) [IsFiniteMeasure μ] (t x : ℝ) :
    (cexp (-(t * x) * I) * charFun μ t).im = ∫ y, Real.sin (t * (y - x)) ∂μ := by
  have h : ∀ y : ℝ, cexp (-(t * x) * I) * cexp (t * y * I) = cexp (↑(t * (y - x)) * I) := by
    intro y
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hint : Integrable (fun y : ℝ => cexp (↑(t * (y - x)) * I)) μ := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun y => ?_)
    rw [norm_exp_ofReal_mul_I]
  rw [charFun_apply_real, ← integral_const_mul]
  simp_rw [h]
  have := integral_im hint
  simp only [RCLike.im_to_complex] at this
  rw [← this]
  simp_rw [exp_ofReal_mul_I_im]

private theorem sin_div_eq_mul_sinc {t : ℝ} (ht : t ≠ 0) (s : ℝ) :
    Real.sin (t * s) / t = s * sinc (t * s) := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  · rw [sinc_of_ne_zero (mul_ne_zero ht hs)]
    field_simp

/-- `∫ sign(y - x) dμ(y) = P(Y > x) + P(Y ≥ x) - 1`. -/
theorem integral_sign_sub {μ : Measure ℝ} [IsProbabilityMeasure μ] (x : ℝ) :
    ∫ y, Real.sign (y - x) ∂μ = μ.real (Ioi x) + μ.real (Ici x) - 1 := by
  have h : (fun y => Real.sign (y - x)) =
      fun y => (Ioi x).indicator 1 y - (Iio x).indicator 1 y := by
    funext y
    rcases lt_trichotomy y x with h | rfl | h
    · simp [Real.sign_of_neg (sub_neg.2 h), h, not_lt.2 h.le]
    · simp
    · simp [Real.sign_of_pos (sub_pos.2 h), h, not_lt.2 h.le]
  have h1 : Integrable ((Ioi x).indicator (1 : ℝ → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Ioi
  have h2 : Integrable ((Iio x).indicator (1 : ℝ → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Iio
  rw [h, integral_sub h1 h2,
    integral_indicator_one measurableSet_Ioi, integral_indicator_one measurableSet_Iio,
    ← compl_Ici, measureReal_compl measurableSet_Ici, probReal_univ]
  ring

open Complex in
/-- **Gil-Pelaez inversion formula** (Gil-Pelaez 1951). For a probability law `μ` on `ℝ` with
finite mean and every `x`,
`½ + π⁻¹ ∫₀^T Im(e^{-i t x} φ_μ(t)) / t dt → ½ (μ(x, ∞) + μ[x, ∞))` as `T → ∞`.
The finite mean is used only for Fubini on `[0, T] × ℝ`. -/
theorem tendsto_gilPelaez {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : Integrable id μ)
    (x : ℝ) :
    Tendsto (fun T => 1 / 2 + π⁻¹ * ∫ t in (0 : ℝ)..T, (cexp (-(t * x) * I) * charFun μ t).im / t)
      atTop (𝓝 ((μ.real (Ioi x) + μ.real (Ici x)) / 2)) := by
  have hsub : Integrable (fun y => y - x) μ := hμ.sub (integrable_const x)
  -- the inner integral over `t`, after Fubini
  have key : ∀ T, 0 < T → ∫ t in (0 : ℝ)..T, (cexp (-(t * x) * I) * charFun μ t).im / t =
      ∫ y, sineIntegral ((y - x) * T) ∂μ := by
    intro T hT
    set F : ℝ → ℝ → ℝ := fun t y => (y - x) * sinc (t * (y - x))
    have hF : Continuous (Function.uncurry F) := by
      unfold F; exact (by fun_prop : Continuous fun p : ℝ × ℝ => (p.2 - x) * sinc (p.1 * (p.2 - x)))
    have hFle : ∀ t y, ‖F t y‖ ≤ |y - x| := by
      intro t y
      simp only [F, Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_sinc_le_one _)
    have hint : Integrable (Function.uncurry F) ((volume.restrict (Ioc 0 T)).prod μ) := by
      rw [integrable_prod_iff hF.aestronglyMeasurable]
      refine ⟨Filter.Eventually.of_forall fun t => ?_, ?_⟩
      · exact hsub.abs.mono' (hF.comp (Continuous.prodMk_right t)).aestronglyMeasurable
          (ae_of_all _ fun y => hFle t y)
      · refine Integrable.mono' (integrable_const (∫ y, |y - x| ∂μ))
          (hF.norm.aestronglyMeasurable.integral_prod_right') (ae_of_all _ fun t => ?_)
        simp only [Function.uncurry_apply_pair]
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
        exact integral_mono (hsub.abs.mono'
          (hF.comp (Continuous.prodMk_right t)).norm.aestronglyMeasurable
          (ae_of_all _ fun y => by simpa using hFle t y)) hsub.abs fun y => hFle t y
    calc ∫ t in (0 : ℝ)..T, (cexp (-(t * x) * I) * charFun μ t).im / t
        = ∫ t in Ioc 0 T, ∫ y, F t y ∂μ := by
          rw [intervalIntegral.integral_of_le hT.le]
          refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
          rw [im_cexp_mul_charFun, ← integral_div]
          exact integral_congr_ae (ae_of_all _ fun y => sin_div_eq_mul_sinc ht.1.ne' _)
      _ = ∫ y, (∫ t in Ioc 0 T, F t y) ∂μ := integral_integral_swap hint
      _ = ∫ y, sineIntegral ((y - x) * T) ∂μ := by
          refine integral_congr_ae (ae_of_all _ fun y => ?_)
          beta_reduce
          rw [← intervalIntegral.integral_of_le hT.le]
          exact integral_mul_sinc (y - x) T
  have hlim : Tendsto (fun T => ∫ y, sineIntegral ((y - x) * T) ∂μ) atTop
      (𝓝 (∫ y, π / 2 * Real.sign (y - x) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 4)
      (Filter.Eventually.of_forall fun T => ?_) (Filter.Eventually.of_forall fun T =>
        ae_of_all _ fun y => abs_sineIntegral_le _) (integrable_const _)
      (ae_of_all _ fun y => tendsto_sineIntegral_mul_atTop (y - x))
    exact (continuous_sineIntegral.comp
      (by fun_prop : Continuous fun y : ℝ => (y - x) * T)).aestronglyMeasurable
  rw [integral_const_mul, integral_sign_sub] at hlim
  have h2 := (hlim.const_mul π⁻¹).const_add (1 / 2)
  have hval : 1 / 2 + π⁻¹ * (π / 2 * (μ.real (Ioi x) + μ.real (Ici x) - 1)) =
      (μ.real (Ioi x) + μ.real (Ici x)) / 2 := by
    field_simp
    ring
  rw [hval] at h2
  refine h2.congr' ((eventually_gt_atTop 0).mono fun T hT => ?_)
  beta_reduce
  rw [key T hT]

end MathlibExt.Analysis.GilPelaez

namespace MeasureTheory

open Real Set Filter Topology

private noncomputable def wave (t x : ℝ) : ℂ := Complex.exp (↑(t * x) * Complex.I)

private lemma norm_wave (t x : ℝ) : ‖wave t x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

private noncomputable def window (a b t : ℝ) : ℂ := ∫ u in a..b, wave t (-u)

private lemma window_continuous (a b : ℝ) : Continuous (window a b) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (show Continuous (Function.uncurry fun t u ↦ wave t (-u)) by unfold wave; fun_prop) a b

private lemma window_bound {a b : ℝ} (hab : a ≤ b) (t : ℝ) : ‖window a b t‖ ≤ b - a := by
  simpa only [window, one_mul, abs_of_nonneg (sub_nonneg.mpr hab)] using
    (intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
      (fun u _ ↦ (norm_wave t (-u)).le))

open Complex in
private lemma window_eq (a b t : ℝ) : window a b t =
    if t = 0 then ↑(b - a) else
      (cexp (-(t * a) * I) - cexp (-(t * b) * I)) / (I * t) := by
  by_cases ht : t = 0
  · subst t; simp [window, wave, real_smul]
  rw [ite_eq_right ht]
  have h (u : ℝ) : wave t (-u) = cexp ((-(I * t)) * u) := by
    unfold wave; congr 1; push_cast; ring
  simp_rw [window, h]
  rw [integral_exp_mul_complex (neg_ne_zero.mpr (mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr ht)))]
  ring_nf

-- Write the window as an integral of phases before interchanging the two integrations.
-- Its bound is independent of the sample point, even for a law without a first moment.
private lemma phase_window (a b t x : ℝ) : window a b t * wave t x =
    ∫ u in a..b, wave t (x - u) := by
  rw [window, ← intervalIntegral.integral_mul_const]
  apply intervalIntegral.integral_congr
  intro u _
  dsimp only [wave]; rw [← Complex.exp_add]; congr 1; push_cast; ring

private lemma phase_integral (T z : ℝ) :
    (∫ t in -T..T, wave t z) = 2 * (T : ℂ) * ↑(sinc (T * z)) := by
  have pos : ∀ T : ℝ, 0 < T → (∫ t in -T..T, wave t z) = 2 * (T : ℂ) * ↑(sinc (T * z)) :=
    fun T hT ↦ by
      simpa [wave, charFun_dirac, real_inner_comm, RCLike.inner_apply, mul_comm] using
        (integral_charFun_Icc (μ := Measure.dirac z) hT)
  rcases lt_trichotomy T 0 with hT | rfl | hT
  · have h := pos (-T) (neg_pos.mpr hT)
    rw [neg_neg] at h
    rw [intervalIntegral.integral_symm, h, neg_mul, Real.sinc_neg]
    push_cast
    ring
  · simp
  · exact pos T hT

private lemma integrated_window {a b T : ℝ} (x : ℝ) :
    (∫ t in -T..T, window a b t * wave t x) =
      ↑(2 * (sineIntegral ((x - a) * T) - sineIntegral ((x - b) * T))) := by
  simp_rw [phase_window]
  have hi : IntegrableOn (Function.uncurry fun t u ↦ wave t (x - u))
      (uIoc (-T) T ×ˢ uIoc a b) := by
    have hc : Continuous (Function.uncurry fun t u ↦ wave t (x - u)) := by unfold wave; fun_prop
    exact (hc.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  rw [intervalIntegral_intervalIntegral_swap hi]
  simp_rw [phase_integral]
  have h (u : ℝ) : 2 * (T : ℂ) * ↑(sinc (T * (x - u))) = ↑(2 * (T * sinc ((x - u) * T))) := by
    rw [mul_comm T (x - u)]; push_cast; ring
  simp_rw [h]
  have hc : Continuous (fun z : ℝ ↦ T * sinc (z * T)) := by fun_prop
  rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left (fun z ↦ T * sinc (z * T)) x,
    ← intervalIntegral.integral_interval_sub_left (a := 0) (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _), integral_mul_sinc, integral_mul_sinc]
  rw [mul_comm T (x - a), mul_comm T (x - b)]

private lemma integral_window_eq {μ : Measure ℝ} [IsFiniteMeasure μ] {a b T : ℝ} :
    (∫ t in -T..T, window a b t * charFun μ t) =
      ↑(2 * ∫ x, sineIntegral ((x - a) * T) - sineIntegral ((x - b) * T) ∂μ) := by
  have hc : Continuous (Function.uncurry fun t x ↦ window a b t * wave t x) := by
    exact ((window_continuous a b).comp continuous_fst).mul (by unfold wave; fun_prop)
  have hint : Integrable (Function.uncurry fun t x ↦ window a b t * wave t x)
      ((volume.restrict (uIoc (-T) T)).prod μ) := by
    have : IsFiniteMeasure (volume.restrict (uIoc (-T) T)) := Real.isFiniteMeasure_restrict_Ioc _ _
    apply (integrable_const |b - a|).mono' hc.aestronglyMeasurable
    refine ae_of_all _ fun ⟨t, x⟩ ↦ ?_
    simp only [Function.uncurry_apply_pair, norm_mul, norm_wave, mul_one]
    simpa only [window, one_mul] using
      (intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
        (fun u _ ↦ (norm_wave t (-u)).le))
  have h (t : ℝ) : window a b t * charFun μ t = ∫ x, window a b t * wave t x ∂μ := by
    simp only [integral_const_mul, charFun_apply_real, wave, Complex.ofReal_mul]
  simp_rw [h]
  rw [intervalIntegral_integral_swap hint]
  simp_rw [integrated_window]
  rw [integral_complex_ofReal, integral_const_mul]

private lemma mass_of_sign_difference {μ : Measure ℝ} [IsFiniteMeasure μ] {a b : ℝ}
    (hab : a < b) : (∫ x, π / 2 * Real.sign (x - a) - π / 2 * Real.sign (x - b) ∂μ) =
      π * (μ.real (Ioo a b) + μ.real {a, b} / 2) := by
  have h (x : ℝ) : π / 2 * Real.sign (x - a) - π / 2 * Real.sign (x - b) =
      π * (Ioo a b).indicator (1 : ℝ → ℝ) x + (π / 2) * ({a, b} : Set ℝ).indicator 1 x := by
    rcases lt_trichotomy x a with hxa | rfl | hax
    · have hxb := hxa.trans hab
      simp [Real.sign_of_neg (sub_neg.2 hxa), Real.sign_of_neg (sub_neg.2 hxb),
        hxa.ne, hxb.ne, not_lt.mpr hxa.le]
    · simp [Real.sign_of_neg (sub_neg.2 hab)]
    · rcases lt_trichotomy x b with hxb | rfl | hbx
      · simp [Real.sign_of_pos (sub_pos.2 hax), Real.sign_of_neg (sub_neg.2 hxb),
          hax.ne', hxb.ne, hax, hxb]
      · simp [Real.sign_of_pos (sub_pos.2 hax)]
      · simp [Real.sign_of_pos (sub_pos.2 hax), Real.sign_of_pos (sub_pos.2 hbx),
          hax.ne', hbx.ne', not_lt.mpr hbx.le]
  have hm : MeasurableSet ({a, b} : Set ℝ) := by measurability
  simp_rw [h]
  rw [integral_add (((integrable_const _).indicator measurableSet_Ioo).const_mul _)
    (((integrable_const _).indicator hm).const_mul _), integral_const_mul, integral_const_mul,
    integral_indicator_one measurableSet_Ioo, integral_indicator_one hm]; ring

open Complex in
/-- **Interval inversion of a characteristic function.** For a real probability law $\mu$,
let $a<b$ and let $f(t)=(e^{-ita}-e^{-itb})\varphi_\mu(t)/(it)$ for $t\ne0$. With
$f(0)=b-a$, the integrand is continuous at zero and $|f(t)|\le b-a$ at every real $t$.
The symmetric integrals $(2\pi)^{-1}\int_{-T}^T f(t)\,dt$ tend to
$\mu((a,b))+\mu(\{a,b\})/2$ as $T\to\infty$.

Source: Durrett, *Probability: Theory and Examples*, 5th ed., §3.3, Theorem 3.3.11 and its
proof, [pp. 128–129](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=136). -/
theorem charFun_interval_inversion (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {a b : ℝ} (hab : a < b) :
    let f := fun t : ℝ ↦ if t = 0 then (↑(b - a) : ℂ) else
      (cexp (-(t * a) * I) - cexp (-(t * b) * I)) / (I * t) * charFun μ t
    ContinuousAt f 0 ∧ (∀ t, ‖f t‖ ≤ b - a) ∧
      Tendsto (fun T : ℝ ↦ (∫ t in -T..T, f t) / (2 * π)) atTop
        (𝓝 (↑(μ.real (Ioo a b) + μ.real {a, b} / 2) : ℂ)) := by
  intro f
  have hf : f = fun t ↦ window a b t * charFun μ t := by
    funext t; rw [window_eq]; by_cases ht : t = 0 <;> simp [f, ht]
  rw [hf]
  refine ⟨((window_continuous a b).mul continuous_charFun).continuousAt, fun t ↦ ?_, ?_⟩
  · rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (norm_charFun_le_one t)).trans
      (window_bound hab.le t)
  have hlim : Tendsto
      (fun T : ℝ ↦ ∫ x, sineIntegral ((x - a) * T) - sineIntegral ((x - b) * T) ∂μ) atTop
      (𝓝 (∫ x, π / 2 * Real.sign (x - a) - π / 2 * Real.sign (x - b) ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 8)
    · exact .of_forall fun T ↦ ((continuous_sineIntegral.comp (by fun_prop)).sub
        (continuous_sineIntegral.comp (by fun_prop))).aestronglyMeasurable
    · refine .of_forall fun T ↦ ae_of_all _ fun x ↦ (norm_sub_le ..).trans ?_
      have h₁ := abs_sineIntegral_le ((x - a) * T)
      have h₂ := abs_sineIntegral_le ((x - b) * T)
      simp only [Real.norm_eq_abs]; linarith
    · exact integrable_const _
    · exact ae_of_all _ fun x ↦ (tendsto_sineIntegral_mul_atTop (x - a)).sub
        (tendsto_sineIntegral_mul_atTop (x - b))
  rw [mass_of_sign_difference hab] at hlim
  have hh := ((continuous_ofReal.continuousAt.tendsto.comp hlim).const_mul (2 : ℂ)).div_const
    (2 * π)
  convert hh.congr' (f₂ := fun T : ℝ ↦ (∫ t in -T..T, window a b t * charFun μ t) / (2 * π))
    (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
        rw [integral_window_eq]; push_cast; rfl) using 1
  push_cast; field_simp

end MeasureTheory
