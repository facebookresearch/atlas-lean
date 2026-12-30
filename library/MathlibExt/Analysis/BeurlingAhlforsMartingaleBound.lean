/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.BeurlingAhlfors
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import MathlibExt.Probability.Martingale.BurkholderSharp

/-!
# Bañuelos–Wang martingale bound for the Beurling–Ahlfors transform

We establish the unconditional linear-in-`p*` upper bound `‖B‖_p ≤ 4 (p* - 1)` for the
Beurling–Ahlfors transform `B` on `ℂ` for every `1 < p < ∞`, by combining Burkholder's sharp
martingale transform inequality (`MathlibExt.Probability.Martingale.BurkholderSharp`) with a
discrete-time space-time martingale representation of `B` and Cotlar-type maximal truncation
bounds for almost everywhere convergence.

## Main results

* `isBound_four_mul_pstar_sub_one`: `IsBound p (4 * (pstar p - 1))` for all `p > 1`.
* `beurlingNorm_le_four_mul_pstar_sub_one`: `beurlingNorm p ≤ 4 * (pstar p - 1)` for all `p > 1`.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.BeurlingAhlforsMartingaleBound

open MeasureTheory Filter Topology Set
open scoped FourierTransform RealInnerProductSpace ComplexConjugate ENNReal

open MathlibExt.Analysis.BeurlingAhlfors

/-! ## Section 1: Fourier multiplier of the Beurling–Ahlfors transform -/

/- Multiplication by a unit complex number as a real linear isometry equivalence of `ℂ`. -/
private noncomputable def mulUnitEquiv (u : ℂ) (hu : ‖u‖ = 1) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun z := u * z
  map_add' := mul_add u
  map_smul' r z := by
    simp only [Complex.real_smul, RingHom.id_apply]
    ring
  invFun z := conj u * z
  left_inv z := by
    dsimp only
    rw [← mul_assoc]
    have hmul : conj u * u = 1 := by
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hu]
      simp
    rw [hmul, one_mul]
  right_inv z := by
    dsimp only
    rw [← mul_assoc]
    have hmul : u * conj u = 1 := by
      rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hu]
      simp
    rw [hmul, one_mul]
  norm_map' z := by
    change ‖u * z‖ = ‖z‖
    rw [norm_mul, hu, one_mul]

/- The Fourier multiplier `ξ ↦ conj ξ / ξ` of the Beurling–Ahlfors transform on `ℂ`. -/
private noncomputable def beurlingMult (ξ : ℂ) : ℂ :=
  conj ξ / ξ

private lemma norm_beurlingMult_le (ξ : ℂ) : ‖beurlingMult ξ‖ ≤ 1 := by
  by_cases h : ξ = 0
  · simp [beurlingMult, h]
  · simp [beurlingMult, div_self (norm_ne_zero_iff.mpr h)]

private lemma beurlingMult_ae_norm_eq_one : ∀ᵐ ξ : ℂ ∂volume, ‖beurlingMult ξ‖ = 1 := by
  have hzero : volume ({(0 : ℂ)} : Set ℂ) = 0 := measure_singleton 0
  filter_upwards [compl_mem_ae_iff.mpr hzero] with ξ hξ
  have hne : ξ ≠ 0 := hξ
  simp [beurlingMult, div_self (norm_ne_zero_iff.mpr hne)]

private lemma measurable_beurlingMult : Measurable beurlingMult := by
  unfold beurlingMult
  exact Complex.continuous_conj.measurable.div measurable_id

private lemma norm_cexp_I_mul_sub_one_le (x : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ)) - 1‖ ≤ |x| := by
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (t : ℂ)))
        (Complex.I * Complex.exp (Complex.I * (s : ℂ))) s := by
    intro s _
    have h1 : HasDerivAt (fun t : ℝ => Complex.I * (t : ℂ)) Complex.I s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul Complex.I
    simpa [mul_comm] using h1.cexp
  have hint : IntervalIntegrable
      (fun s : ℝ => Complex.I * Complex.exp (Complex.I * (s : ℂ))) volume 0 x :=
    (Continuous.intervalIntegrable (by fun_prop) 0 x)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at hftc
  rw [← hftc]
  calc
    ‖∫ s in (0 : ℝ)..x, Complex.I * Complex.exp (Complex.I * (s : ℂ))‖
        ≤ |∫ s in (0 : ℝ)..x, ‖Complex.I * Complex.exp (Complex.I * (s : ℂ))‖| :=
          intervalIntegral.norm_integral_le_abs_integral_norm
    _ = |∫ _ in (0 : ℝ)..x, (1 : ℝ)| := by
          congr 1
          refine intervalIntegral.integral_congr fun s _ => ?_
          rw [norm_mul, Complex.norm_I, one_mul, mul_comm, Complex.norm_exp_ofReal_mul_I]
    _ = |x| := by simp

/- Auxiliary oscillatory integral `H(t) = t⁻¹ ∫_{-π}^π (-i cos φ) e^{-i t cos φ} dφ`. -/
private noncomputable def auxG (t : ℝ) : ℂ :=
  ∫ φ in (-Real.pi)..Real.pi,
    (-Complex.I * (Real.cos φ : ℂ)) * Complex.exp (-Complex.I * (t : ℂ) * (Real.cos φ : ℂ))

private noncomputable def auxH (t : ℝ) : ℂ :=
  (1 / (t : ℂ)) * auxG t

private lemma integral_sin_two_mul_cexp_cos (t : ℝ) :
    ∫ φ in (-Real.pi)..Real.pi,
      (Real.sin (2 * φ) : ℂ) * Complex.exp (-Complex.I * (t : ℂ) * (Real.cos φ : ℂ)) = 0 := by
  have hneg := intervalIntegral.integral_comp_neg
    (fun φ : ℝ => (Real.sin (2 * φ) : ℂ) *
      Complex.exp (-Complex.I * (t : ℂ) * (Real.cos φ : ℂ))) (a := -Real.pi) (b := Real.pi)
  simp only [neg_neg] at hneg
  have hodd : (fun φ : ℝ => (Real.sin (2 * (-φ)) : ℂ) *
      Complex.exp (-Complex.I * (t : ℂ) * (Real.cos (-φ) : ℂ))) =
      fun φ : ℝ => -((Real.sin (2 * φ) : ℂ) *
        Complex.exp (-Complex.I * (t : ℂ) * (Real.cos φ : ℂ))) := by
    funext φ
    rw [mul_neg, Real.sin_neg, Real.cos_neg, Complex.ofReal_neg, neg_mul]
  rw [hodd, intervalIntegral.integral_neg] at hneg
  have h2 : (2 : ℂ) * (∫ φ in (-Real.pi)..Real.pi,
      (Real.sin (2 * φ) : ℂ) * Complex.exp (-Complex.I * (t : ℂ) * (Real.cos φ : ℂ))) = 0 := by
    linear_combination -hneg
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma auxG_eq_neg_mul_integral_sin_sq (t : ℝ) :
    auxG t = -(t : ℂ) * ∫ φ in (-Real.pi)..Real.pi,
      ((Real.sin φ : ℂ) ^ 2) * Complex.exp (-Complex.I * (t : ℂ) * (Real.cos φ : ℂ)) := by
  let u : ℝ → ℂ := fun φ => Complex.exp (-Complex.I * (t : ℂ) * (Real.cos φ : ℂ))
  let u' : ℝ → ℂ := fun φ => Complex.I * (t : ℂ) * (Real.sin φ : ℂ) * u φ
  let v : ℝ → ℂ := fun φ => -Complex.I * (Real.sin φ : ℂ)
  let v' : ℝ → ℂ := fun φ => -Complex.I * (Real.cos φ : ℂ)
  have hu : ∀ φ ∈ Set.uIcc (-Real.pi) Real.pi, HasDerivAt u (u' φ) φ := by
    intro φ _
    have hcos : HasDerivAt (fun x : ℝ => (Real.cos x : ℂ)) (-(Real.sin φ : ℂ)) φ := by
      simpa using (Real.hasDerivAt_cos φ).ofReal_comp
    have hlin : HasDerivAt (fun x : ℝ => -Complex.I * (t : ℂ) * (Real.cos x : ℂ))
        (-Complex.I * (t : ℂ) * -(Real.sin φ : ℂ)) φ := hcos.const_mul _
    convert hlin.cexp using 1
    simp only [u', u]
    ring
  have hv : ∀ φ ∈ Set.uIcc (-Real.pi) Real.pi, HasDerivAt v (v' φ) φ := by
    intro φ _
    have hsin : HasDerivAt (fun x : ℝ => (Real.sin x : ℂ)) (Real.cos φ : ℂ) φ := by
      simpa using (Real.hasDerivAt_sin φ).ofReal_comp
    simpa [v, v'] using hsin.const_mul (-Complex.I)
  have hu' : IntervalIntegrable u' volume (-Real.pi) Real.pi :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hv' : IntervalIntegrable v' volume (-Real.pi) Real.pi :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  have hvpi : v Real.pi = 0 := by simp [v]
  have hvnpi : v (-Real.pi) = 0 := by simp [v]
  rw [hvpi, hvnpi, mul_zero, mul_zero, sub_zero, zero_sub] at hibp
  calc
    auxG t = ∫ φ in (-Real.pi)..Real.pi, u φ * v' φ := by
      refine intervalIntegral.integral_congr fun φ _ => ?_
      simp [u, v']
      ring
    _ = -∫ φ in (-Real.pi)..Real.pi, u' φ * v φ := hibp
    _ = -(t : ℂ) * ∫ φ in (-Real.pi)..Real.pi,
          ((Real.sin φ : ℂ) ^ 2) * u φ := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun φ _ => ?_
      simp only [u', v]
      have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination ((t : ℂ) * (Real.sin φ : ℂ) ^ 2 * u φ) * hI

private lemma hasDerivAt_auxG (t : ℝ) :
    HasDerivAt auxG
      (-∫ φ in (-Real.pi)..Real.pi,
        ((Real.cos φ : ℂ) ^ 2) * Complex.exp (-Complex.I * (t : ℂ) * (Real.cos φ : ℂ))) t := by
  let F : ℝ → ℝ → ℂ := fun s φ =>
    (-Complex.I * (Real.cos φ : ℂ)) * Complex.exp (-Complex.I * (s : ℂ) * (Real.cos φ : ℂ))
  let F' : ℝ → ℝ → ℂ := fun s φ =>
    -((Real.cos φ : ℂ) ^ 2) * Complex.exp (-Complex.I * (s : ℂ) * (Real.cos φ : ℂ))
  have hmain := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Set.univ) (F := F) (F' := F') (x₀ := t) (a := -Real.pi) (b := Real.pi)
    (bound := fun _ => (1 : ℝ)) Filter.univ_mem
    (Filter.Eventually.of_forall fun s =>
      (Continuous.aestronglyMeasurable (by fun_prop)))
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.aestronglyMeasurable (by fun_prop))
    (Filter.Eventually.of_forall fun φ _ s _ => by
      simp only [F', norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      have hexp : ‖Complex.exp (-Complex.I * (s : ℂ) * (Real.cos φ : ℂ))‖ = 1 := by
        have : -Complex.I * (s : ℂ) * (Real.cos φ : ℂ) =
            ((-(s * Real.cos φ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      rw [hexp, mul_one]
      have hc : |Real.cos φ| ≤ 1 := Real.abs_cos_le_one φ
      nlinarith [abs_nonneg (Real.cos φ)])
    (intervalIntegrable_const (μ := volume))
    (Filter.Eventually.of_forall fun φ _ s _ => by
      have h1 : HasDerivAt (fun r : ℝ => -Complex.I * (r : ℂ) * (Real.cos φ : ℂ))
          (-Complex.I * (Real.cos φ : ℂ)) s := by
        have h := ((Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (-Complex.I)).mul_const
          (Real.cos φ : ℂ)
        simpa using h
      have h2 := h1.cexp.const_mul (-Complex.I * (Real.cos φ : ℂ))
      convert h2 using 1
      simp only [F']
      have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination
        -((Real.cos φ : ℂ) ^ 2 * Complex.exp (-Complex.I * (s : ℂ) * (Real.cos φ : ℂ))) * hI)
  have hd := hmain.2
  have heq : (fun x : ℝ => ∫ φ in (-Real.pi)..Real.pi, F x φ) = auxG := rfl
  rw [heq] at hd
  convert hd using 1
  rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun φ _ => ?_
  simp only [F']
  ring

private lemma hasDerivAt_auxH {t : ℝ} (ht : 0 < t) :
    HasDerivAt auxH
      (-(1 / (t : ℂ)) * ∫ φ in (-Real.pi)..Real.pi,
        Complex.exp (-2 * Complex.I * (φ : ℂ)) *
          Complex.exp (-Complex.I * (t : ℂ) * (Real.cos φ : ℂ))) t := by
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hinv : HasDerivAt (fun s : ℝ => (1 : ℂ) / (s : ℂ)) (-(1 : ℂ) / (t : ℂ) ^ 2) t := by
    have h0 : HasDerivAt (fun s : ℝ => (s : ℂ)⁻¹) (-(1 : ℂ) / (t : ℂ) ^ 2) t := by
      have h1 := ((hasDerivAt_inv ht.ne').ofReal_comp)
      simpa [div_eq_mul_inv] using h1
    simpa [one_div] using h0
  have hprod : HasDerivAt auxH
      ((-(1 : ℂ) / (t : ℂ) ^ 2) * auxG t +
        (1 / (t : ℂ)) * (-∫ φ in (-Real.pi)..Real.pi,
          ((Real.cos φ : ℂ) ^ 2) * Complex.exp (-Complex.I * (t : ℂ) * (Real.cos φ : ℂ)))) t :=
    hinv.mul (hasDerivAt_auxG t)
  convert hprod using 1
  rw [auxG_eq_neg_mul_integral_sin_sq]
  have hcomb :
      (-(1 : ℂ) / (t : ℂ) ^ 2) *
          (-(t : ℂ) * ∫ φ in (-Real.pi)..Real.pi,
            ((Real.sin φ : ℂ) ^ 2) * Complex.exp (-Complex.I * (t : ℂ) * (Real.cos φ : ℂ))) +
        (1 / (t : ℂ)) *
          (-∫ φ in (-Real.pi)..Real.pi,
            ((Real.cos φ : ℂ) ^ 2) * Complex.exp (-Complex.I * (t : ℂ) * (Real.cos φ : ℂ))) =
      -(1 / (t : ℂ)) * ∫ φ in (-Real.pi)..Real.pi,
        (Real.cos (2 * φ) : ℂ) * Complex.exp (-Complex.I * (t : ℂ) * (Real.cos φ : ℂ)) := by
    have h1 : (-(1 : ℂ) / (t : ℂ) ^ 2) * -(t : ℂ) = 1 / (t : ℂ) := by
      field_simp [ht_ne]
    rw [← mul_assoc, h1, mul_neg, ← sub_eq_add_neg, ← mul_sub]
    have hsub :
        (∫ φ in (-Real.pi)..Real.pi,
          ((Real.sin φ : ℂ) ^ 2) * Complex.exp (-Complex.I * (t : ℂ) * (Real.cos φ : ℂ))) -
        (∫ φ in (-Real.pi)..Real.pi,
          ((Real.cos φ : ℂ) ^ 2) * Complex.exp (-Complex.I * (t : ℂ) * (Real.cos φ : ℂ))) =
        -∫ φ in (-Real.pi)..Real.pi,
          (Real.cos (2 * φ) : ℂ) * Complex.exp (-Complex.I * (t : ℂ) * (Real.cos φ : ℂ)) := by
      rw [← intervalIntegral.integral_sub
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
        ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun φ _ => ?_
      have hcos2 : (Real.cos (2 * φ) : ℂ) = (Real.cos φ : ℂ) ^ 2 - (Real.sin φ : ℂ) ^ 2 := by
        exact_mod_cast Real.cos_two_mul' φ
      rw [hcos2]
      ring
    rw [hsub]
    ring
  rw [hcomb]
  congr 1
  have hsin := integral_sin_two_mul_cexp_cos t
  have heuler :
      ∫ φ in (-Real.pi)..Real.pi,
        Complex.exp (-2 * Complex.I * (φ : ℂ)) *
          Complex.exp (-Complex.I * (t : ℂ) * (Real.cos φ : ℂ)) =
      (∫ φ in (-Real.pi)..Real.pi,
        (Real.cos (2 * φ) : ℂ) * Complex.exp (-Complex.I * (t : ℂ) * (Real.cos φ : ℂ))) -
      Complex.I * (∫ φ in (-Real.pi)..Real.pi,
        (Real.sin (2 * φ) : ℂ) * Complex.exp (-Complex.I * (t : ℂ) * (Real.cos φ : ℂ))) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    refine intervalIntegral.integral_congr fun φ _ => ?_
    have he : Complex.exp (-2 * Complex.I * (φ : ℂ)) =
        (Real.cos (2 * φ) : ℂ) - Complex.I * (Real.sin (2 * φ) : ℂ) := by
      have : -2 * Complex.I * (φ : ℂ) = ((-(2 * φ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
      ring
    rw [he]
    ring
  rw [heuler, hsin, mul_zero, sub_zero]

private lemma auxH_eq_integral_div {t : ℝ} :
    auxH t = ∫ φ in (-Real.pi)..Real.pi,
      (-Complex.I * (Real.cos φ : ℂ)) *
        ((Complex.exp (-Complex.I * (t : ℂ) * (Real.cos φ : ℂ)) - 1) / (t : ℂ)) := by
  have hcos0 : ∫ φ in (-Real.pi)..Real.pi, (-Complex.I * (Real.cos φ : ℂ)) = 0 := by
    rw [intervalIntegral.integral_const_mul]
    have : ∫ φ in (-Real.pi)..Real.pi, (Real.cos φ : ℂ) = 0 := by
      have hr : ∫ φ in (-Real.pi)..Real.pi, Real.cos φ = 0 := by
        simp [integral_cos]
      rw [intervalIntegral.integral_ofReal, hr, Complex.ofReal_zero]
    rw [this, mul_zero]
  unfold auxH auxG
  rw [← intervalIntegral.integral_const_mul]
  have hsub :
      (∫ φ in (-Real.pi)..Real.pi,
        (1 / (t : ℂ)) * ((-Complex.I * (Real.cos φ : ℂ)) *
          Complex.exp (-Complex.I * (t : ℂ) * (Real.cos φ : ℂ)))) -
      (1 / (t : ℂ)) * (∫ φ in (-Real.pi)..Real.pi, (-Complex.I * (Real.cos φ : ℂ))) =
      ∫ φ in (-Real.pi)..Real.pi,
        (-Complex.I * (Real.cos φ : ℂ)) *
          ((Complex.exp (-Complex.I * (t : ℂ) * (Real.cos φ : ℂ)) - 1) / (t : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    refine intervalIntegral.integral_congr fun φ _ => ?_
    ring
  rw [hcos0, mul_zero, sub_zero] at hsub
  exact hsub

private lemma norm_auxH_le_div {t : ℝ} (ht : 0 < t) : ‖auxH t‖ ≤ 2 * Real.pi / t := by
  unfold auxH auxG
  rw [norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  have hbound : ‖∫ φ in (-Real.pi)..Real.pi,
      (-Complex.I * (Real.cos φ : ℂ)) *
        Complex.exp (-Complex.I * (t : ℂ) * (Real.cos φ : ℂ))‖ ≤ 2 * Real.pi := by
    have hle : (-Real.pi) ≤ Real.pi := by linarith [Real.pi_pos]
    calc
      ‖∫ φ in (-Real.pi)..Real.pi,
          (-Complex.I * (Real.cos φ : ℂ)) *
            Complex.exp (-Complex.I * (t : ℂ) * (Real.cos φ : ℂ))‖
          ≤ ∫ φ in (-Real.pi)..Real.pi, (1 : ℝ) := by
            refine intervalIntegral.norm_integral_le_of_norm_le hle
              (Filter.Eventually.of_forall fun φ _ => ?_) intervalIntegrable_const
            rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
              Complex.norm_real, Real.norm_eq_abs]
            have hexp : ‖Complex.exp (-Complex.I * (t : ℂ) * (Real.cos φ : ℂ))‖ = 1 := by
              have : -Complex.I * (t : ℂ) * (Real.cos φ : ℂ) =
                  ((-(t * Real.cos φ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
              rw [this, Complex.norm_exp_ofReal_mul_I]
            rw [hexp, mul_one]
            exact Real.abs_cos_le_one φ
      _ = 2 * Real.pi := by simp; ring
  calc
    (1 / t) * ‖∫ φ in (-Real.pi)..Real.pi,
        (-Complex.I * (Real.cos φ : ℂ)) *
          Complex.exp (-Complex.I * (t : ℂ) * (Real.cos φ : ℂ))‖
        ≤ (1 / t) * (2 * Real.pi) := by gcongr
    _ = 2 * Real.pi / t := by ring

private lemma norm_auxH_le {t : ℝ} (ht : 0 < t) : ‖auxH t‖ ≤ 2 * Real.pi := by
  by_cases h1 : 1 ≤ t
  · calc
      ‖auxH t‖ ≤ 2 * Real.pi / t := norm_auxH_le_div ht
      _ ≤ 2 * Real.pi / 1 := by gcongr
      _ = 2 * Real.pi := div_one _
  · rw [auxH_eq_integral_div]
    have hle : (-Real.pi) ≤ Real.pi := by linarith [Real.pi_pos]
    calc
      ‖∫ φ in (-Real.pi)..Real.pi,
          (-Complex.I * (Real.cos φ : ℂ)) *
            ((Complex.exp (-Complex.I * (t : ℂ) * (Real.cos φ : ℂ)) - 1) / (t : ℂ))‖
          ≤ ∫ φ in (-Real.pi)..Real.pi, (1 : ℝ) := by
            refine intervalIntegral.norm_integral_le_of_norm_le hle
              (Filter.Eventually.of_forall fun φ _ => ?_) intervalIntegrable_const
            rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, norm_div,
              Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos ht]
            have hnum : ‖Complex.exp (-Complex.I * (t : ℂ) * (Real.cos φ : ℂ)) - 1‖ ≤
                t * |Real.cos φ| := by
              have : -Complex.I * (t : ℂ) * (Real.cos φ : ℂ) =
                  Complex.I * ((-(t * Real.cos φ) : ℝ) : ℂ) := by push_cast; ring
              rw [this]
              calc
                ‖Complex.exp (Complex.I * ((-(t * Real.cos φ) : ℝ) : ℂ)) - 1‖
                    ≤ |-(t * Real.cos φ)| := norm_cexp_I_mul_sub_one_le _
                _ = t * |Real.cos φ| := by rw [abs_neg, abs_mul, abs_of_pos ht]
            have hc : |Real.cos φ| ≤ 1 := Real.abs_cos_le_one φ
            calc
              |Real.cos φ| *
                  (‖Complex.exp (-Complex.I * (t : ℂ) * (Real.cos φ : ℂ)) - 1‖ / t)
                  ≤ 1 * ((t * |Real.cos φ|) / t) := by gcongr
              _ = |Real.cos φ| := by field_simp [ht.ne']
              _ ≤ 1 := hc
      _ = 2 * Real.pi := by simp; ring

private lemma tendsto_auxH_atTop : Tendsto auxH atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_
    (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun t : ℝ => 2 * Real.pi / t) atTop (𝓝 0))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact norm_auxH_le_div ht

private lemma tendsto_auxH_zero : Tendsto auxH (𝓝[Set.Ioi 0] 0) (𝓝 (-(Real.pi : ℂ))) := by
  let F : ℝ → ℝ → ℂ := fun t φ =>
    (-Complex.I * (Real.cos φ : ℂ)) *
      ((Complex.exp (-Complex.I * (t : ℂ) * (Real.cos φ : ℂ)) - 1) / (t : ℂ))
  let f : ℝ → ℂ := fun φ => -((Real.cos φ : ℂ) ^ 2)
  have htarget : ∫ φ in (-Real.pi)..Real.pi, f φ = -(Real.pi : ℂ) := by
    have hr : ∫ φ in (-Real.pi)..Real.pi, (Real.cos φ) ^ 2 = Real.pi := by
      have hsq : ∀ φ : ℝ, (Real.cos φ) ^ 2 = (1 + Real.cos (2 * φ)) / 2 := fun φ => by
        linarith [Real.cos_two_mul φ]
      simp_rw [hsq, add_div]
      rw [intervalIntegral.integral_add intervalIntegrable_const
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      have h1 : ∫ _ in (-Real.pi)..Real.pi, (1 : ℝ) / 2 = Real.pi := by simp; ring
      have h2 : ∫ φ in (-Real.pi)..Real.pi, Real.cos (2 * φ) / 2 = 0 := by
        rw [intervalIntegral.integral_div]
        have h3 : ∫ φ in (-Real.pi)..Real.pi, Real.cos (2 * φ) = 0 := by
          rw [intervalIntegral.integral_comp_mul_left (f := Real.cos) (a := -Real.pi)
            (b := Real.pi) (c := 2) (by norm_num)]
          simp [integral_cos]
        rw [h3, zero_div]
      rw [h1, h2, add_zero]
    simp only [f, intervalIntegral.integral_neg]
    have hc : ∫ φ in (-Real.pi)..Real.pi, ((Real.cos φ : ℂ) ^ 2) = (Real.pi : ℂ) := by
      have hcast : (fun φ : ℝ => ((Real.cos φ : ℂ) ^ 2)) =
          fun φ : ℝ => (((Real.cos φ) ^ 2 : ℝ) : ℂ) := by
        funext φ; push_cast; rfl
      rw [hcast, intervalIntegral.integral_ofReal, hr]
    rw [hc]
  have hlim : Tendsto (fun t => ∫ φ in (-Real.pi)..Real.pi, F t φ)
      (𝓝[Set.Ioi 0] 0) (𝓝 (∫ φ in (-Real.pi)..Real.pi, f φ)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
      ?_ ?_ intervalIntegrable_const ?_
    · exact Filter.Eventually.of_forall fun t =>
        Continuous.aestronglyMeasurable (by fun_prop)
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      filter_upwards with φ _
      simp only [F, norm_mul, norm_neg, Complex.norm_I, one_mul, norm_div,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
      have hnum : ‖Complex.exp (-Complex.I * (t : ℂ) * (Real.cos φ : ℂ)) - 1‖ ≤
          t * |Real.cos φ| := by
        have : -Complex.I * (t : ℂ) * (Real.cos φ : ℂ) =
            Complex.I * ((-(t * Real.cos φ) : ℝ) : ℂ) := by push_cast; ring
        rw [this]
        calc
          ‖Complex.exp (Complex.I * ((-(t * Real.cos φ) : ℝ) : ℂ)) - 1‖
              ≤ |-(t * Real.cos φ)| := norm_cexp_I_mul_sub_one_le _
          _ = t * |Real.cos φ| := by rw [abs_neg, abs_mul, abs_of_pos ht]
      calc
        |Real.cos φ| * (‖Complex.exp (-Complex.I * (t : ℂ) * (Real.cos φ : ℂ)) - 1‖ / t)
            ≤ 1 * ((t * |Real.cos φ|) / t) := by gcongr; exact Real.abs_cos_le_one φ
        _ = |Real.cos φ| := by field_simp [ht.ne']
        _ ≤ 1 := Real.abs_cos_le_one φ
    · filter_upwards with φ _
      have hd : HasDerivAt (fun t : ℝ => Complex.exp (-Complex.I * (t : ℂ) * (Real.cos φ : ℂ)))
          (-Complex.I * (Real.cos φ : ℂ)) 0 := by
        have h1 : HasDerivAt (fun t : ℝ => -Complex.I * (t : ℂ) * (Real.cos φ : ℂ))
            (-Complex.I * (Real.cos φ : ℂ)) 0 := by
          simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul
            (-Complex.I)).mul_const (Real.cos φ : ℂ)
        simpa using h1.cexp
      have hsl := hd.tendsto_slope_zero_right
      have hsl' : Tendsto
          (fun t : ℝ => (Complex.exp (-Complex.I * (t : ℂ) * (Real.cos φ : ℂ)) - 1) / (t : ℂ))
          (𝓝[Set.Ioi 0] 0) (𝓝 (-Complex.I * (Real.cos φ : ℂ))) := by
        refine hsl.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        simp [div_eq_inv_mul, Complex.real_smul]
      have hmul := hsl'.const_mul (-Complex.I * (Real.cos φ : ℂ))
      convert hmul using 2
      simp only [f]
      have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination -((Real.cos φ : ℂ) ^ 2) * hI
  rw [htarget] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (_ : 0 < t)
  exact auxH_eq_integral_div.symm

/- Exact Fourier transform of the annulus-truncated Beurling–Ahlfors kernel. -/
private lemma fourier_annulus_kernel {ε R : ℝ} (hε : 0 < ε) (hεR : ε < R) {ξ : ℂ}
    (hξ : ξ ≠ 0) :
    (∫ w in {w : ℂ | ε < ‖w‖ ∧ ‖w‖ < R},
      (-(1 / (Real.pi : ℂ)) / w ^ 2) *
        Complex.exp (↑(-2 * Real.pi * inner ℝ w ξ) * Complex.I)) =
    beurlingMult ξ * (-(1 / (Real.pi : ℂ))) *
      (auxH (2 * Real.pi * ‖ξ‖ * ε) - auxH (2 * Real.pi * ‖ξ‖ * R)) := by
  have hξn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  let u : ℂ := ξ / (‖ξ‖ : ℂ)
  have hu : ‖u‖ = 1 := by
    simp [u, div_self hξn.ne']
  let A := mulUnitEquiv u hu
  have hrot :
      (∫ w in {w : ℂ | ε < ‖w‖ ∧ ‖w‖ < R},
        (-(1 / (Real.pi : ℂ)) / w ^ 2) *
          Complex.exp (↑(-2 * Real.pi * inner ℝ w ξ) * Complex.I)) =
      (∫ z in {z : ℂ | ε < ‖z‖ ∧ ‖z‖ < R},
        (-(1 / (Real.pi : ℂ)) / (u * z) ^ 2) *
          Complex.exp (↑(-2 * Real.pi * (‖ξ‖ * z.re)) * Complex.I)) := by
    have hmp := A.measurePreserving
    have hpre : A ⁻¹' {w : ℂ | ε < ‖w‖ ∧ ‖w‖ < R} = {z : ℂ | ε < ‖z‖ ∧ ‖z‖ < R} := by
      ext z
      simp [A, mulUnitEquiv, hu]
    have hcomp := hmp.setIntegral_preimage_emb A.toHomeomorph.measurableEmbedding
      (fun w : ℂ => (-(1 / (Real.pi : ℂ)) / w ^ 2) *
        Complex.exp (↑(-2 * Real.pi * inner ℝ w ξ) * Complex.I))
      {w : ℂ | ε < ‖w‖ ∧ ‖w‖ < R}
    rw [hpre] at hcomp
    rw [← hcomp]
    refine setIntegral_congr_fun
      ((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)).measurableSet fun z _ => ?_
    have hinn : inner ℝ (A z) ξ = ‖ξ‖ * z.re := by
      rw [Complex.inner]
      have h1 : conj u * ξ = (‖ξ‖ : ℂ) := by
        simp only [u, map_div₀, Complex.conj_ofReal]
        rw [div_mul_eq_mul_div, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
        have hne : (‖ξ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξn.ne'
        push_cast
        field_simp [hne]
      have hAz : A z = u * z := rfl
      rw [hAz, map_mul]
      calc
        (ξ * (conj u * conj z)).re = ((conj u * ξ) * conj z).re := by ring_nf
        _ = ((‖ξ‖ : ℂ) * conj z).re := by rw [h1]
        _ = ‖ξ‖ * z.re := by simp
    simp only [A, mulUnitEquiv, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk] at hinn ⊢
    rw [hinn]
  rw [hrot]
  have hu2 : (1 : ℂ) / u ^ 2 = beurlingMult ξ := by
    have hne : (‖ξ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξn.ne'
    have hconj : ξ * conj ξ = (‖ξ‖ : ℂ) ^ 2 := by
      rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
      push_cast; rfl
    simp only [u, beurlingMult]
    field_simp [hξ, hne]
    linear_combination -hconj
  -- Rewrite integrand using polar coordinates
  let g : ℂ → ℂ := fun z =>
    Set.indicator {z : ℂ | ε < ‖z‖ ∧ ‖z‖ < R}
      (fun z => (1 / z ^ 2) *
        Complex.exp (↑(-2 * Real.pi * (‖ξ‖ * z.re)) * Complex.I)) z
  have hfac :
      (∫ z in {z : ℂ | ε < ‖z‖ ∧ ‖z‖ < R},
        (-(1 / (Real.pi : ℂ)) / (u * z) ^ 2) *
          Complex.exp (↑(-2 * Real.pi * (‖ξ‖ * z.re)) * Complex.I)) =
      beurlingMult ξ * (-(1 / (Real.pi : ℂ))) * ∫ z : ℂ, g z := by
    have hmeas : MeasurableSet {z : ℂ | ε < ‖z‖ ∧ ‖z‖ < R} :=
      ((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)).measurableSet
    rw [← integral_indicator hmeas, ← integral_const_mul]
    congr 1
    funext z
    by_cases hz : z ∈ {z : ℂ | ε < ‖z‖ ∧ ‖z‖ < R}
    · simp only [Set.indicator_of_mem hz, g]
      rw [← hu2]
      ring
    · simp [Set.indicator_of_notMem hz, g]
  rw [hfac]
  congr 1
  -- Evaluate `∫ z, g z` by polar coordinates
  rw [← Complex.integral_comp_polarCoord_symm g]
  have htarget : polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi :=
    polarCoord_target
  rw [htarget]
  -- Simplify the polar integrand on `(Ioi 0) × (Ioo (-π) π)`
  have hpol :
      (∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
        p.1 • g (Complex.polarCoord.symm p)) =
      ∫ p in Set.Ioo ε R ×ˢ Set.Ioo (-Real.pi) Real.pi,
        ((1 / (p.1 : ℂ)) * Complex.exp (-2 * Complex.I * (p.2 : ℂ))) *
          Complex.exp (-Complex.I * ((2 * Real.pi * ‖ξ‖ * p.1 : ℝ) : ℂ) * (Real.cos p.2 : ℂ)) := by
    have hsub : Set.Ioo ε R ×ˢ Set.Ioo (-Real.pi) Real.pi ⊆
        Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi :=
      Set.prod_mono (fun r hr => hε.trans hr.1) Subset.rfl
    rw [← integral_indicator (measurableSet_Ioi.prod measurableSet_Ioo),
      ← integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
    congr 1
    funext ⟨r, φ⟩
    by_cases hmem : (r, φ) ∈ Set.Ioo ε R ×ˢ Set.Ioo (-Real.pi) Real.pi
    · have hmem0 : (r, φ) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := hsub hmem
      simp only [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem0]
      have hrpos : 0 < r := hε.trans hmem.1.1
      have hsymm : Complex.polarCoord.symm (r, φ) =
          (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) := by
        rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I, Complex.ofReal_cos,
          Complex.ofReal_sin]
      have hnorm : ‖Complex.polarCoord.symm (r, φ)‖ = r := by
        rw [hsymm, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrpos,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      have hre : (Complex.polarCoord.symm (r, φ)).re = r * Real.cos φ := by
        rw [Complex.polarCoord_symm_apply]
        simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
      have hgz : (Complex.polarCoord.symm (r, φ)) ∈ {z : ℂ | ε < ‖z‖ ∧ ‖z‖ < R} :=
        ⟨hnorm.symm ▸ hmem.1.1, hnorm.symm ▸ hmem.1.2⟩
      simp only [g, Set.indicator_of_mem hgz, Complex.real_smul, hre]
      rw [hsymm]
      have hexp1 : (1 : ℂ) / ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) ^ 2 =
          (1 / (r : ℂ) ^ 2) * Complex.exp (-2 * Complex.I * (φ : ℂ)) := by
        rw [mul_pow, ← Complex.exp_nat_mul, one_div, mul_inv, ← Complex.exp_neg, one_div]
        congr 2
        push_cast; ring
      rw [hexp1]
      have hrne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrpos.ne'
      have hexp2 : ↑(-2 * Real.pi * (‖ξ‖ * (r * Real.cos φ))) * Complex.I =
          -Complex.I * ↑(2 * Real.pi * ‖ξ‖ * r) * ↑(Real.cos φ) := by
        push_cast; ring
      rw [hexp2]
      field_simp [hrne]
    · simp only [Set.indicator_of_notMem hmem]
      by_cases hmem0 : (r, φ) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi
      · simp only [Set.indicator_of_mem hmem0]
        have hrpos : 0 < r := hmem0.1
        have hsymm : Complex.polarCoord.symm (r, φ) =
            (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) := by
          rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I, Complex.ofReal_cos,
            Complex.ofReal_sin]
        have hnorm : ‖Complex.polarCoord.symm (r, φ)‖ = r := by
          rw [hsymm, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrpos,
            Complex.norm_exp_ofReal_mul_I, mul_one]
        have hnot : (Complex.polarCoord.symm (r, φ)) ∉ {z : ℂ | ε < ‖z‖ ∧ ‖z‖ < R} := by
          intro h
          apply hmem
          exact ⟨⟨hnorm ▸ h.1, hnorm ▸ h.2⟩, hmem0.2⟩
        simp only [g, Set.indicator_of_notMem hnot, smul_zero]
      · simp [Set.indicator_of_notMem hmem0]
  rw [hpol]
  -- Fubini on `Ioo ε R × Ioo (-π) π`
  have hint_prod : IntegrableOn
      (fun p : ℝ × ℝ =>
        ((1 / (p.1 : ℂ)) * Complex.exp (-2 * Complex.I * (p.2 : ℂ))) *
          Complex.exp (-Complex.I * ((2 * Real.pi * ‖ξ‖ * p.1 : ℝ) : ℂ) * (Real.cos p.2 : ℂ)))
      (Set.Ioo ε R ×ˢ Set.Ioo (-Real.pi) Real.pi) volume := by
    have hcont : ContinuousOn
        (fun p : ℝ × ℝ =>
          ((1 / (p.1 : ℂ)) * Complex.exp (-2 * Complex.I * (p.2 : ℂ))) *
            Complex.exp (-Complex.I * ((2 * Real.pi * ‖ξ‖ * p.1 : ℝ) : ℂ) * (Real.cos p.2 : ℂ)))
        (Set.Icc ε R ×ˢ Set.Icc (-Real.pi) Real.pi) := by
      refine ContinuousOn.mul (ContinuousOn.mul ?_ (by fun_prop)) (by fun_prop)
      refine continuousOn_const.div (Complex.continuous_ofReal.comp continuous_fst).continuousOn ?_
      intro p hp
      exact Complex.ofReal_ne_zero.mpr (hε.trans_le hp.1.1).ne'
    exact (hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
  rw [Measure.volume_eq_prod, setIntegral_prod _ hint_prod]
  have hr_eq :
      (∫ r in Set.Ioo ε R, ∫ φ in Set.Ioo (-Real.pi) Real.pi,
        ((1 / (r : ℂ)) * Complex.exp (-2 * Complex.I * (φ : ℂ))) *
          Complex.exp (-Complex.I * ((2 * Real.pi * ‖ξ‖ * r : ℝ) : ℂ) * (Real.cos φ : ℂ))) =
      ∫ r in ε..R, (1 / (r : ℂ)) * ∫ φ in (-Real.pi)..Real.pi,
        Complex.exp (-2 * Complex.I * (φ : ℂ)) *
          Complex.exp (-Complex.I * ((2 * Real.pi * ‖ξ‖ * r : ℝ) : ℂ) * (Real.cos φ : ℂ)) := by
    rw [intervalIntegral.integral_of_le hεR.le, ← integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioc fun r _ => ?_
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      ← integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
    congr 1; funext φ; ring
  rw [hr_eq]
  -- Change of variable `t = c * r` with `c = 2 * π * ‖ξ‖ > 0`
  let c : ℝ := 2 * Real.pi * ‖ξ‖
  have hc : 0 < c := by positivity
  let Ψ : ℝ → ℂ := fun t =>
    (1 / (t : ℂ)) * ∫ φ in (-Real.pi)..Real.pi,
      Complex.exp (-2 * Complex.I * (φ : ℂ)) *
        Complex.exp (-Complex.I * (t : ℂ) * (Real.cos φ : ℂ))
  have hsub_c :
      (∫ r in ε..R, (1 / (r : ℂ)) * ∫ φ in (-Real.pi)..Real.pi,
        Complex.exp (-2 * Complex.I * (φ : ℂ)) *
          Complex.exp (-Complex.I * ((c * r : ℝ) : ℂ) * (Real.cos φ : ℂ))) =
      ∫ t in (c * ε)..(c * R), Ψ t := by
    have hcomp := intervalIntegral.integral_comp_mul_left (f := Ψ) (a := ε) (b := R) hc.ne'
    have hrew : (c : ℂ) • (∫ r in ε..R, Ψ (c * r)) = ∫ t in (c * ε)..(c * R), Ψ t := by
      have h' : (c : ℂ) * (c⁻¹ : ℝ) • (∫ t in (c * ε)..(c * R), Ψ t) =
          ∫ t in (c * ε)..(c * R), Ψ t := by
        rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hc.ne',
          Complex.ofReal_one, one_mul]
      simpa [smul_eq_mul, hcomp] using h'
    rw [← hrew, smul_eq_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r hr => ?_
    have hrpos : 0 < r := by
      rw [Set.uIcc_of_le hεR.le] at hr
      exact hε.trans_le hr.1
    simp only [Ψ]
    have hcne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
    have hrne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrpos.ne'
    push_cast
    field_simp [hcne, hrne]
  rw [hsub_c]
  -- Apply FTC using `hasDerivAt_auxH`
  have hderiv : ∀ t ∈ Set.uIcc (c * ε) (c * R), HasDerivAt (-auxH) (Ψ t) t := by
    intro t ht
    rw [Set.uIcc_of_le (by nlinarith : c * ε ≤ c * R)] at ht
    have htpos : 0 < t := lt_of_lt_of_le (by positivity) ht.1
    have hneg := (hasDerivAt_auxH htpos).neg
    convert hneg using 1
    simp only [Ψ]
    ring
  have hint_Ψ : IntervalIntegrable Ψ volume (c * ε) (c * R) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by nlinarith : c * ε ≤ c * R)]
    refine ContinuousOn.mul ?_ ?_
    · refine continuousOn_const.div Complex.continuous_ofReal.continuousOn fun t ht => ?_
      exact Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le (by positivity) ht.1).ne'
    · refine Continuous.continuousOn ?_
      refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous ?_
        continuous_const
      fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_Ψ
  simp only [Pi.neg_apply] at hftc
  rw [hftc]
  ring

private lemma beurlingTrunc_eq_fourierInv_of_fourier_integrable {f : ℂ → ℂ}
    (hf_cont : Continuous f) (hf_int : Integrable f) (hff_int : Integrable (𝓕 f))
    {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    beurlingTrunc ε f z =
      ∫ ξ : ℂ, Complex.exp (↑(2 * Real.pi * inner ℝ z ξ) * Complex.I) *
        (beurlingMult ξ * (-(1 / (Real.pi : ℂ))) * auxH (2 * Real.pi * ‖ξ‖ * ε)) * 𝓕 f ξ := by
  have hmeas_out : MeasurableSet {w : ℂ | ε < ‖w - z‖} :=
    (isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const)))
      |>.measurableSet
  have hint_out : IntegrableOn (fun w : ℂ => f w / (z - w) ^ 2) {w : ℂ | ε < ‖w - z‖} := by
    refine (hf_int.norm.const_mul (1 / ε ^ 2)).integrableOn.mono' ?_ ?_
    · exact (hf_cont.measurable.div
        ((continuous_const.sub continuous_id).pow 2).measurable).aestronglyMeasurable.restrict
    · filter_upwards [ae_restrict_mem hmeas_out] with w hw
      have hne : ε < ‖z - w‖ := by rwa [norm_sub_rev]
      have hpos : 0 < ‖z - w‖ := hε.trans hne
      rw [norm_div, norm_pow, one_div_mul_eq_div]
      gcongr
  -- Step 1: Truncate outer radius `R → ∞` on spatial side
  let A : ℝ → Set ℂ := fun R => {w : ℂ | ε < ‖w - z‖ ∧ ‖w - z‖ < R}
  have hmeas_ball : ∀ R : ℝ, MeasurableSet {w : ℂ | ‖w - z‖ < R} := fun R =>
    (isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const)
      |>.measurableSet
  have hmeas_A : ∀ R : ℝ, MeasurableSet (A R) := fun R => hmeas_out.inter (hmeas_ball R)
  have hspatial : Tendsto
      (fun R : ℝ => -(1 / (Real.pi : ℂ)) * ∫ w in A R, f w / (z - w) ^ 2)
      atTop (𝓝 (beurlingTrunc ε f z)) := by
    unfold beurlingTrunc
    refine Tendsto.const_mul _ ?_
    have hrewrite : ∀ R : ℝ,
        (∫ w in A R, f w / (z - w) ^ 2) =
        ∫ w in {w : ℂ | ε < ‖w - z‖}, Set.indicator {w : ℂ | ‖w - z‖ < R}
          (fun w => f w / (z - w) ^ 2) w := by
      intro R
      rw [setIntegral_indicator (hmeas_ball R)]
      rfl
    simp_rw [hrewrite]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun w : ℂ => ‖f w / (z - w) ^ 2‖) ?_ ?_ hint_out.norm ?_
    · exact Filter.Eventually.of_forall fun R =>
        hint_out.aestronglyMeasurable.indicator (hmeas_ball R)
    · refine Filter.Eventually.of_forall fun R => Filter.Eventually.of_forall fun w => ?_
      exact norm_indicator_le_norm_self _ _
    · filter_upwards with w
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop ‖w - z‖] with R hR
      exact (Set.indicator_of_mem (show w ∈ {w : ℂ | ‖w - z‖ < R} from hR)
        (fun w => f w / (z - w) ^ 2)).symm
  -- Step 2: Express the annulus integral via Fourier inversion + Fubini
  have hinv : ∀ w : ℂ, f w = ∫ ξ : ℂ,
      Complex.exp (↑(2 * Real.pi * inner ℝ w ξ) * Complex.I) * 𝓕 f ξ := by
    intro w
    have h := hf_cont.fourierInv_fourier_eq hf_int hff_int
    have hw := congrFun h w
    rw [Real.fourierInv_eq'] at hw
    rw [← hw]
    congr 1
    funext ξ
    rw [smul_eq_mul, real_inner_comm]
  have hR_eq : ∀ R : ℝ, ε < R →
      -(1 / (Real.pi : ℂ)) * (∫ w in A R, f w / (z - w) ^ 2) =
      ∫ ξ : ℂ, Complex.exp (↑(2 * Real.pi * inner ℝ z ξ) * Complex.I) *
        (beurlingMult ξ * (-(1 / (Real.pi : ℂ))) *
          (auxH (2 * Real.pi * ‖ξ‖ * ε) - auxH (2 * Real.pi * ‖ξ‖ * R))) * 𝓕 f ξ := by
    intro R hεR
    have hvol : volume (A R) < ∞ := by
      refine lt_of_le_of_lt (measure_mono (t := Metric.ball z R) ?_) ?_
      · intro w hw; simpa [Metric.mem_ball, dist_eq_norm] using hw.2
      · rw [Complex.volume_ball]; exact ENNReal.mul_lt_top (by finiteness) (by simp)
    have : IsFiniteMeasure (volume.restrict (A R)) := ⟨by simpa using hvol⟩
    let Φ : ℂ × ℂ → ℂ := fun p =>
      (-(1 / (Real.pi : ℂ)) / (z - p.1) ^ 2) *
        Complex.exp (↑(2 * Real.pi * inner ℝ p.1 p.2) * Complex.I) * 𝓕 f p.2
    have hΦ_int : Integrable Φ ((volume.restrict (A R)).prod volume) := by
      have hdom : Integrable (fun p : ℂ × ℂ => ((1 / (Real.pi * ε ^ 2)) : ℝ) * ‖𝓕 f p.2‖)
          ((volume.restrict (A R)).prod volume) :=
        (integrable_const ((1 / (Real.pi * ε ^ 2)) : ℝ)).mul_prod hff_int.norm
      refine hdom.mono' ?_ ?_
      · have h1 : AEStronglyMeasurable
            (fun p : ℂ × ℂ => (-(1 / (Real.pi : ℂ)) / (z - p.1) ^ 2) *
              Complex.exp (↑(2 * Real.pi * inner ℝ p.1 p.2) * Complex.I))
            ((volume.restrict (A R)).prod volume) := by
          refine ((measurable_const.div
            ((measurable_const.sub measurable_fst).pow_const 2)).mul ?_).aestronglyMeasurable
          exact (Continuous.measurable (by fun_prop))
        exact h1.mul hff_int.aestronglyMeasurable.comp_snd
      · have hae : ∀ᵐ p : ℂ × ℂ ∂((volume.restrict (A R)).prod volume), p.1 ∈ A R :=
          Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (hmeas_A R))
        filter_upwards [hae] with p hp
        simp only [Φ, norm_mul, norm_div, norm_neg, norm_one, norm_pow,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        have hlt : ε < ‖z - p.1‖ := by rw [norm_sub_rev]; exact hp.1
        have hpos : 0 < ‖z - p.1‖ := hε.trans hlt
        have hdiv : 1 / Real.pi / ‖z - p.1‖ ^ 2 ≤ 1 / (Real.pi * ε ^ 2) := by
          rw [div_div]
          gcongr
        exact mul_le_mul_of_nonneg_right hdiv (norm_nonneg _)
    have hlhs :
        -(1 / (Real.pi : ℂ)) * (∫ w in A R, f w / (z - w) ^ 2) =
        ∫ w in A R, ∫ ξ : ℂ, Φ (w, ξ) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun (hmeas_A R) fun w _ => ?_
      rw [hinv w, div_eq_mul_inv (∫ ξ : ℂ, _), ← integral_mul_const, ← integral_const_mul]
      congr 1
      funext ξ
      simp only [Φ]
      ring
    rw [hlhs, integral_integral_swap hΦ_int]
    have hzero : volume ({(0 : ℂ)} : Set ℂ) = 0 := measure_singleton 0
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr hzero] with ξ (hξ : ξ ≠ 0)
    have hpull : (∫ w in A R, Φ (w, ξ)) =
        (∫ w in A R, (-(1 / (Real.pi : ℂ)) / (z - w) ^ 2) *
          Complex.exp (↑(2 * Real.pi * inner ℝ w ξ) * Complex.I)) * 𝓕 f ξ := by
      rw [← integral_mul_const]
    rw [hpull]
    congr 1
    -- Translate `w = z - u`
    have htr :
        (∫ w in A R, (-(1 / (Real.pi : ℂ)) / (z - w) ^ 2) *
          Complex.exp (↑(2 * Real.pi * inner ℝ w ξ) * Complex.I)) =
        Complex.exp (↑(2 * Real.pi * inner ℝ z ξ) * Complex.I) *
          ∫ u in {u : ℂ | ε < ‖u‖ ∧ ‖u‖ < R}, (-(1 / (Real.pi : ℂ)) / u ^ 2) *
            Complex.exp (↑(-2 * Real.pi * inner ℝ u ξ) * Complex.I) := by
      have hmp : MeasurePreserving (fun u : ℂ => z - u) volume volume :=
        Measure.measurePreserving_sub_left volume z
      have hemb : MeasurableEmbedding (fun u : ℂ => z - u) :=
        measurableEmbedding_subLeft z
      have hpre : (fun u : ℂ => z - u) ⁻¹' A R = {u : ℂ | ε < ‖u‖ ∧ ‖u‖ < R} := by
        ext u
        simp [A]
      have hcomp := hmp.setIntegral_preimage_emb hemb
        (fun w : ℂ => (-(1 / (Real.pi : ℂ)) / (z - w) ^ 2) *
          Complex.exp (↑(2 * Real.pi * inner ℝ w ξ) * Complex.I)) (A R)
      rw [hpre] at hcomp
      rw [← hcomp, ← integral_const_mul]
      refine setIntegral_congr_fun
        ((isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_norm continuous_const)).measurableSet fun u _ => ?_
      have hsub : z - (z - u) = u := by ring
      have hinn : inner ℝ (z - u) ξ = inner ℝ z ξ - inner ℝ u ξ := inner_sub_left z u ξ
      rw [hsub, hinn]
      have hexp :
          Complex.exp (↑(2 * Real.pi * (inner ℝ z ξ - inner ℝ u ξ)) * Complex.I) =
          Complex.exp (↑(2 * Real.pi * inner ℝ z ξ) * Complex.I) *
            Complex.exp (↑(-2 * Real.pi * inner ℝ u ξ) * Complex.I) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [hexp]
      ring
    rw [htr, fourier_annulus_kernel hε hεR hξ]
  -- Step 3: Let `R → ∞` on the Fourier side via DCT
  have hf_lim : Tendsto
      (fun R : ℝ =>
        ∫ ξ : ℂ, Complex.exp (↑(2 * Real.pi * inner ℝ z ξ) * Complex.I) *
          (beurlingMult ξ * (-(1 / (Real.pi : ℂ))) *
            (auxH (2 * Real.pi * ‖ξ‖ * ε) - auxH (2 * Real.pi * ‖ξ‖ * R))) * 𝓕 f ξ)
      atTop
      (𝓝 (∫ ξ : ℂ, Complex.exp (↑(2 * Real.pi * inner ℝ z ξ) * Complex.I) *
        (beurlingMult ξ * (-(1 / (Real.pi : ℂ))) * auxH (2 * Real.pi * ‖ξ‖ * ε)) * 𝓕 f ξ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun ξ : ℂ => 4 * ‖𝓕 f ξ‖)
      ?_ ?_ (hff_int.norm.const_mul 4) ?_
    · refine Filter.Eventually.of_forall fun R => ?_
      have hmeas_auxH : Measurable auxH := by
        unfold auxH auxG
        have hcontG : Continuous auxG := by
          refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous ?_
            continuous_const
          fun_prop
        exact (measurable_const.div Complex.continuous_ofReal.measurable).mul hcontG.measurable
      have hm1 : Measurable (fun ξ : ℂ =>
          Complex.exp (↑(2 * Real.pi * inner ℝ z ξ) * Complex.I) *
          (beurlingMult ξ * (-(1 / (Real.pi : ℂ))) *
            (auxH (2 * Real.pi * ‖ξ‖ * ε) - auxH (2 * Real.pi * ‖ξ‖ * R)))) := by
        refine (Continuous.measurable (by fun_prop)).mul ?_
        refine ((measurable_beurlingMult.mul measurable_const).mul ?_)
        exact (hmeas_auxH.comp (by fun_prop)).sub (hmeas_auxH.comp (by fun_prop))
      exact hm1.aestronglyMeasurable.mul hff_int.aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R (hR : 0 < R)
      have hzero : volume ({(0 : ℂ)} : Set ℂ) = 0 := measure_singleton 0
      filter_upwards [compl_mem_ae_iff.mpr hzero] with ξ (hξ : ξ ≠ 0)
      have hξn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
      rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
        norm_mul, norm_mul, norm_neg, norm_div, norm_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      have hb1 : ‖beurlingMult ξ‖ ≤ 1 := norm_beurlingMult_le ξ
      have hb2 : ‖auxH (2 * Real.pi * ‖ξ‖ * ε) - auxH (2 * Real.pi * ‖ξ‖ * R)‖ ≤
          4 * Real.pi := by
        calc
          ‖auxH (2 * Real.pi * ‖ξ‖ * ε) - auxH (2 * Real.pi * ‖ξ‖ * R)‖
              ≤ ‖auxH (2 * Real.pi * ‖ξ‖ * ε)‖ + ‖auxH (2 * Real.pi * ‖ξ‖ * R)‖ :=
                norm_sub_le _ _
          _ ≤ 2 * Real.pi + 2 * Real.pi :=
                add_le_add (norm_auxH_le (by positivity)) (norm_auxH_le (by positivity))
          _ = 4 * Real.pi := by ring
      have hcoeff : ‖beurlingMult ξ‖ * (1 / Real.pi) *
          ‖auxH (2 * Real.pi * ‖ξ‖ * ε) - auxH (2 * Real.pi * ‖ξ‖ * R)‖ ≤ 4 := by
        calc
          ‖beurlingMult ξ‖ * (1 / Real.pi) *
              ‖auxH (2 * Real.pi * ‖ξ‖ * ε) - auxH (2 * Real.pi * ‖ξ‖ * R)‖
              ≤ 1 * (1 / Real.pi) * (4 * Real.pi) := by gcongr
          _ = 4 := by field_simp [Real.pi_pos.ne']
      exact mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)
    · have hzero : volume ({(0 : ℂ)} : Set ℂ) = 0 := measure_singleton 0
      filter_upwards [compl_mem_ae_iff.mpr hzero] with ξ (hξ : ξ ≠ 0)
      have hξn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
      have hmul_top : Tendsto (fun R : ℝ => 2 * Real.pi * ‖ξ‖ * R) atTop atTop :=
        tendsto_id.const_mul_atTop (by positivity)
      have hH0 : Tendsto (fun R : ℝ => auxH (2 * Real.pi * ‖ξ‖ * R)) atTop (𝓝 0) :=
        tendsto_auxH_atTop.comp hmul_top
      have hsub := (tendsto_const_nhds (x := auxH (2 * Real.pi * ‖ξ‖ * ε))).sub hH0
      simpa using ((hsub.const_mul (beurlingMult ξ * (-(1 / (Real.pi : ℂ))))).const_mul
        (Complex.exp (↑(2 * Real.pi * inner ℝ z ξ) * Complex.I))).mul_const (𝓕 f ξ)
  have hspatial' : Tendsto
      (fun R : ℝ =>
        ∫ ξ : ℂ, Complex.exp (↑(2 * Real.pi * inner ℝ z ξ) * Complex.I) *
          (beurlingMult ξ * (-(1 / (Real.pi : ℂ))) *
            (auxH (2 * Real.pi * ‖ξ‖ * ε) - auxH (2 * Real.pi * ‖ξ‖ * R))) * 𝓕 f ξ)
      atTop (𝓝 (beurlingTrunc ε f z)) := by
    refine hspatial.congr' ?_
    filter_upwards [eventually_gt_atTop ε] with R hR
    exact hR_eq R hR
  exact tendsto_nhds_unique hspatial' hf_lim

/- For any continuous `f ∈ L¹(ℂ)` with `𝓕 f ∈ L¹(ℂ)`, the truncated Beurling–Ahlfors integrals
converge pointwise everywhere as `ε → 0⁺` to `𝓕⁻ (beurlingMult * 𝓕 f)`. -/
private lemma tendsto_beurlingTrunc_of_fourier_integrable {f : ℂ → ℂ}
    (hf_cont : Continuous f) (hf_int : Integrable f) (hff_int : Integrable (𝓕 f)) (z : ℂ) :
    Tendsto (fun ε : ℝ => beurlingTrunc ε f z) (𝓝[Set.Ioi 0] 0)
      (𝓝 (𝓕⁻ (fun ξ => beurlingMult ξ * 𝓕 f ξ) z)) := by
  have hlim : Tendsto
      (fun ε : ℝ =>
        ∫ ξ : ℂ, Complex.exp (↑(2 * Real.pi * inner ℝ z ξ) * Complex.I) *
          (beurlingMult ξ * (-(1 / (Real.pi : ℂ))) * auxH (2 * Real.pi * ‖ξ‖ * ε)) * 𝓕 f ξ)
      (𝓝[Set.Ioi 0] 0)
      (𝓝 (∫ ξ : ℂ, Complex.exp (↑(2 * Real.pi * inner ℝ z ξ) * Complex.I) *
        (beurlingMult ξ * 𝓕 f ξ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun ξ : ℂ => 2 * ‖𝓕 f ξ‖)
      ?_ ?_ (hff_int.norm.const_mul 2) ?_
    · refine Filter.Eventually.of_forall fun ε => ?_
      have hmeas_auxH : Measurable auxH := by
        unfold auxH auxG
        have hcontG : Continuous auxG := by
          refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous ?_
            continuous_const
          fun_prop
        exact (measurable_const.div Complex.continuous_ofReal.measurable).mul hcontG.measurable
      have hm1 : Measurable (fun ξ : ℂ =>
          Complex.exp (↑(2 * Real.pi * inner ℝ z ξ) * Complex.I) *
          (beurlingMult ξ * (-(1 / (Real.pi : ℂ))) * auxH (2 * Real.pi * ‖ξ‖ * ε))) := by
        refine (Continuous.measurable (by fun_prop)).mul ?_
        exact (measurable_beurlingMult.mul measurable_const).mul (hmeas_auxH.comp (by fun_prop))
      exact hm1.aestronglyMeasurable.mul hff_int.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      have hzero : volume ({(0 : ℂ)} : Set ℂ) = 0 := measure_singleton 0
      filter_upwards [compl_mem_ae_iff.mpr hzero] with ξ (hξ : ξ ≠ 0)
      have hξn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
      rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
        norm_mul, norm_mul, norm_neg, norm_div, norm_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      have hcoeff : ‖beurlingMult ξ‖ * (1 / Real.pi) * ‖auxH (2 * Real.pi * ‖ξ‖ * ε)‖ ≤ 2 := by
        calc
          ‖beurlingMult ξ‖ * (1 / Real.pi) * ‖auxH (2 * Real.pi * ‖ξ‖ * ε)‖
              ≤ 1 * (1 / Real.pi) * (2 * Real.pi) := by
                gcongr
                · exact norm_beurlingMult_le ξ
                · exact norm_auxH_le (by positivity)
          _ = 2 := by field_simp [Real.pi_pos.ne']
      exact mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)
    · have hzero : volume ({(0 : ℂ)} : Set ℂ) = 0 := measure_singleton 0
      filter_upwards [compl_mem_ae_iff.mpr hzero] with ξ (hξ : ξ ≠ 0)
      have hξn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
      have hscale : Tendsto (fun ε : ℝ => 2 * Real.pi * ‖ξ‖ * ε) (𝓝[Set.Ioi 0] 0)
          (𝓝[Set.Ioi 0] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have h0 : Tendsto (fun ε : ℝ => 2 * Real.pi * ‖ξ‖ * ε) (𝓝[Set.Ioi 0] 0)
              (𝓝 (2 * Real.pi * ‖ξ‖ * 0)) :=
            (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).const_mul _
          simpa using h0
        · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
          exact Set.mem_Ioi.mpr (by positivity)
      have hH0 : Tendsto (fun ε : ℝ => auxH (2 * Real.pi * ‖ξ‖ * ε)) (𝓝[Set.Ioi 0] 0)
          (𝓝 (-(Real.pi : ℂ))) :=
        tendsto_auxH_zero.comp hscale
      have h1 := ((hH0.const_mul (beurlingMult ξ * (-(1 / (Real.pi : ℂ))))).const_mul
        (Complex.exp (↑(2 * Real.pi * inner ℝ z ξ) * Complex.I))).mul_const (𝓕 f ξ)
      convert h1 using 2
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
      field_simp [hpi]
  have heq : 𝓕⁻ (fun ξ => beurlingMult ξ * 𝓕 f ξ) z =
      ∫ ξ : ℂ, Complex.exp (↑(2 * Real.pi * inner ℝ z ξ) * Complex.I) *
        (beurlingMult ξ * 𝓕 f ξ) := by
    rw [Real.fourierInv_eq']
    congr 1
    funext ξ
    rw [smul_eq_mul, real_inner_comm]
  rw [heq]
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact (beurlingTrunc_eq_fourierInv_of_fourier_integrable hf_cont hf_int hff_int hε z).symm

private lemma beurlingTransform_eq_fourierInv_of_fourier_integrable {f : ℂ → ℂ}
    (hf_cont : Continuous f) (hf_int : Integrable f) (hff_int : Integrable (𝓕 f)) (z : ℂ) :
    beurlingTransform f z = 𝓕⁻ (fun ξ => beurlingMult ξ * 𝓕 f ξ) z :=
  (tendsto_beurlingTrunc_of_fourier_integrable hf_cont hf_int hff_int z).limUnder_eq

/- Fubini pairing identity for bounded Fourier multipliers applied to `f, g` with `𝓕 f, g ∈ L¹`. -/
private lemma integral_fourierInv_mul_conj {m f g : ℂ → ℂ} {C : ℝ}
    (hm_meas : Measurable m) (hm_bound : ∀ ξ, ‖m ξ‖ ≤ C)
    (hff_int : Integrable (𝓕 f)) (hg_int : Integrable g) :
    (∫ z : ℂ, (𝓕⁻ (fun ξ => m ξ * 𝓕 f ξ) z) * conj (g z)) =
      ∫ ξ : ℂ, m ξ * 𝓕 f ξ * conj (𝓕 g ξ) := by
  have hmff : Integrable (fun ξ => m ξ * 𝓕 f ξ) :=
    (hff_int.norm.const_mul (max C 0)).mono'
      (hm_meas.aestronglyMeasurable.mul hff_int.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ξ => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right ((hm_bound ξ).trans (le_max_left _ _)) (norm_nonneg _))
  let Φ : ℂ × ℂ → ℂ := fun p =>
    Complex.exp (↑(2 * Real.pi * inner ℝ p.1 p.2) * Complex.I) * (m p.2 * 𝓕 f p.2) * conj (g p.1)
  have hΦ_int : Integrable Φ (volume.prod volume) := by
    have hdom : Integrable (fun p : ℂ × ℂ => ‖g p.1‖ * ‖m p.2 * 𝓕 f p.2‖) (volume.prod volume) :=
      hg_int.norm.mul_prod hmff.norm
    refine hdom.mono' ?_ ?_
    · have h1 : AEStronglyMeasurable
          (fun p : ℂ × ℂ => Complex.exp (↑(2 * Real.pi * inner ℝ p.1 p.2) * Complex.I))
          (volume.prod volume) :=
        (Continuous.measurable (by fun_prop)).aestronglyMeasurable
      have h2 : AEStronglyMeasurable (fun p : ℂ × ℂ => m p.2 * 𝓕 f p.2) (volume.prod volume) :=
        hmff.aestronglyMeasurable.comp_snd
      have h3 : AEStronglyMeasurable (fun p : ℂ × ℂ => conj (g p.1)) (volume.prod volume) :=
        (Complex.continuous_conj.comp_aestronglyMeasurable hg_int.aestronglyMeasurable).comp_fst
      exact (h1.mul h2).mul h3
    · filter_upwards with p
      simp only [Φ, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
        RCLike.norm_conj]
      rw [mul_comm]
  have hlhs :
      (∫ z : ℂ, (𝓕⁻ (fun ξ => m ξ * 𝓕 f ξ) z) * conj (g z)) =
      ∫ z : ℂ, ∫ ξ : ℂ, Φ (z, ξ) := by
    congr 1
    funext z
    rw [Real.fourierInv_eq']
    simp only [smul_eq_mul, ← integral_mul_const]
    congr 1
    funext ξ
    simp only [Φ, real_inner_comm]
  rw [hlhs, integral_integral_swap hΦ_int]
  congr 1
  funext ξ
  have hconj_int :
      (∫ z : ℂ, Complex.exp (↑(2 * Real.pi * inner ℝ z ξ) * Complex.I) * conj (g z)) =
      conj (𝓕 g ξ) := by
    rw [Real.fourier_eq', ← integral_conj]
    congr 1
    funext z
    simp only [smul_eq_mul, map_mul, ← Complex.exp_conj]
    congr 2
    rw [Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  calc
    (∫ z : ℂ, Φ (z, ξ))
        = (∫ z : ℂ, (m ξ * 𝓕 f ξ) *
            (Complex.exp (↑(2 * Real.pi * inner ℝ z ξ) * Complex.I) * conj (g z))) := by
              congr 1; funext z; simp only [Φ]; ring
    _ = (m ξ * 𝓕 f ξ) *
          (∫ z : ℂ, Complex.exp (↑(2 * Real.pi * inner ℝ z ξ) * Complex.I) * conj (g z)) :=
            integral_const_mul _ _
    _ = m ξ * 𝓕 f ξ * conj (𝓕 g ξ) := by rw [hconj_int]

/-! ## Section 2: Space-time martingale transform bound via `BurkholderSharp` -/

open ProbabilityTheory
open MathlibExt.Probability.Martingale.BurkholderBellman
open MathlibExt.Probability.Martingale.BurkholderSharp

/- Sample space for a `2N`-step alternating-axis random walk started in `ℂ`. -/
private abbrev WalkSpace (N : ℕ) := ℂ × (Fin (2 * N) → Bool)

private def walkBox (R : ℝ) : Set ℂ :=
  {z : ℂ | |z.re| ≤ R ∧ |z.im| ≤ R}

private lemma measurableSet_walkBox (R : ℝ) : MeasurableSet (walkBox R) :=
  (isClosed_le (continuous_abs.comp Complex.continuous_re) continuous_const).measurableSet.inter
    (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const).measurableSet

private lemma volume_walkBox_lt_top (R : ℝ) : volume (walkBox R) < ∞ := by
  refine lt_of_le_of_lt (measure_mono (t := Metric.closedBall (0 : ℂ) (2 * max R 0)) ?_) ?_
  · intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    have hre : |z.re| ≤ max R 0 := hz.1.trans (le_max_left R 0)
    have him : |z.im| ≤ max R 0 := hz.2.trans (le_max_left R 0)
    have hnorm : ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
    linarith
  · rw [Complex.volume_closedBall]
    exact ENNReal.mul_lt_top (by finiteness) (by simp)

/- Uniform probability measure on `2N` independent coin flips. -/
private noncomputable def coinMeasure (N : ℕ) : Measure (Fin (2 * N) → Bool) :=
  ((2⁻¹ : ℝ≥0∞) ^ (2 * N)) • Measure.count

private instance isProbabilityMeasure_coinMeasure (N : ℕ) :
    IsProbabilityMeasure (coinMeasure N) := by
  constructor
  simp only [coinMeasure, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hcast : (((2 ^ (2 * N) : ℕ) : ENat) : ℝ≥0∞) = (2 : ℝ≥0∞) ^ (2 * N) := by
    simp [ENat.toENNReal_pow]
  rw [hcast, ← mul_pow, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_pow]

/- Finite product measure `(volume|_{[-R, R]^2}) ⊗ coinMeasure N`. -/
private noncomputable def walkMeasure (N : ℕ) (R : ℝ) : Measure (WalkSpace N) :=
  (volume.restrict (walkBox R)).prod (coinMeasure N)

private instance isFiniteMeasure_walkMeasure (N : ℕ) (R : ℝ) :
    IsFiniteMeasure (walkMeasure N R) := by
  have : IsFiniteMeasure (volume.restrict (walkBox R)) :=
    ⟨by simpa using volume_walkBox_lt_top R⟩
  unfold walkMeasure
  infer_instance

private def signBool (b : Bool) : ℝ :=
  if b then 1 else -1

private lemma signBool_sq (b : Bool) : signBool b * signBool b = 1 := by
  cases b <;> simp [signBool]

private def stepVec (h : ℝ) (m : ℕ) (b : Bool) : ℂ :=
  if Even m then ((signBool b * h : ℝ) : ℂ) else ((signBool b * h : ℝ) : ℂ) * Complex.I

private def walkShift (h : ℝ) (N n : ℕ) (σ : Fin (2 * N) → Bool) : ℂ :=
  ∑ i : Fin (2 * N), if (i : ℕ) < n then stepVec h i (σ i) else 0

private def walkPos (h : ℝ) (N n : ℕ) (ω : WalkSpace N) : ℂ :=
  ω.1 + walkShift h N n ω.2

private def walkProj (N n : ℕ) (ω : WalkSpace N) : WalkSpace N :=
  (ω.1, fun i => if (i : ℕ) < n then ω.2 i else false)

private lemma walkProj_comp_of_le {N m n : ℕ} (hmn : m ≤ n) :
    walkProj N m ∘ walkProj N n = walkProj N m := by
  funext ω
  ext
  · rfl
  · rename_i i
    simp only [Function.comp_apply, walkProj]
    split_ifs with h1 h2
    · rfl
    · exact absurd (lt_of_lt_of_le h1 hmn) h2
    · rfl

private lemma measurable_walkProj (N n : ℕ) : Measurable (walkProj N n) := by
  refine measurable_fst.prodMk (measurable_pi_iff.mpr fun i => ?_)
  by_cases hi : (i : ℕ) < n
  · simp only [hi, ↓reduceIte]
    exact (measurable_pi_apply i).comp measurable_snd
  · simp only [hi, ↓reduceIte]
    exact measurable_const

/- Filtration generated by the starting point and the first `n` coin flips. -/
private def walkFiltration (N : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (WalkSpace N)) where
  seq n := MeasurableSpace.comap (walkProj N n) inferInstance
  mono' m n hmn := by
    dsimp only
    rw [← walkProj_comp_of_le hmn, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_walkProj N m).comap_le
  le' n := (measurable_walkProj N n).comap_le

private def flipCoin {N : ℕ} (k : Fin (2 * N)) (σ : Fin (2 * N) → Bool) :
    Fin (2 * N) → Bool :=
  Function.update σ k (!σ k)

private def flipCoinEquiv {N : ℕ} (k : Fin (2 * N)) :
    (Fin (2 * N) → Bool) ≃ (Fin (2 * N) → Bool) where
  toFun := flipCoin k
  invFun := flipCoin k
  left_inv σ := by
    funext i
    by_cases h : i = k
    · subst h; simp [flipCoin]
    · simp [flipCoin, h]
  right_inv σ := by
    funext i
    by_cases h : i = k
    · subst h; simp [flipCoin]
    · simp [flipCoin, h]

private def flipCoord {N : ℕ} (k : Fin (2 * N)) (ω : WalkSpace N) : WalkSpace N :=
  (ω.1, flipCoin k ω.2)

private lemma walkProj_flipCoord {N n : ℕ} (k : Fin (2 * N)) (hk : n ≤ (k : ℕ))
    (ω : WalkSpace N) : walkProj N n (flipCoord k ω) = walkProj N n ω := by
  ext
  · rfl
  · rename_i i
    simp only [walkProj, flipCoord, flipCoin]
    split_ifs with hi
    · have hne : i ≠ k := fun h => by subst h; omega
      simp [hne]
    · rfl

private lemma measurePreserving_flipCoin {N : ℕ} (k : Fin (2 * N)) :
    MeasurePreserving (flipCoin k) (coinMeasure N) (coinMeasure N) := by
  have hmeas : Measurable (flipCoin k) := measurable_of_finite _
  refine ⟨hmeas, ?_⟩
  ext s hs
  rw [Measure.map_apply hmeas hs]
  simp only [coinMeasure, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.count_apply hs,
    Measure.count_apply (hmeas hs)]
  congr 2
  have hpre : flipCoin k ⁻¹' s = flipCoin k '' s := by
    ext σ
    constructor
    · intro hσ
      refine ⟨flipCoin k σ, hσ, (flipCoinEquiv k).left_inv σ⟩
    · rintro ⟨τ, hτ, rfl⟩
      have hinv : flipCoin k (flipCoin k τ) = τ := (flipCoinEquiv k).left_inv τ
      simpa [Set.mem_preimage, hinv] using hτ
  rw [hpre]
  exact (flipCoinEquiv k).injective.encard_image s

private lemma measurePreserving_flipCoord {N : ℕ} (R : ℝ) (k : Fin (2 * N)) :
    MeasurePreserving (flipCoord k) (walkMeasure N R) (walkMeasure N R) :=
  (MeasurePreserving.id (volume.restrict (walkBox R))).prod (measurePreserving_flipCoin k)

private lemma walkShift_succ_of_lt (h : ℝ) {N n : ℕ} (hn : n < 2 * N)
    (σ : Fin (2 * N) → Bool) :
    walkShift h N (n + 1) σ = walkShift h N n σ + stepVec h n (σ ⟨n, hn⟩) := by
  unfold walkShift
  have hsplit : ∀ i : Fin (2 * N),
      (if (i : ℕ) < n + 1 then stepVec h i (σ i) else 0) =
      (if (i : ℕ) < n then stepVec h i (σ i) else 0) +
      (if i = ⟨n, hn⟩ then stepVec h n (σ ⟨n, hn⟩) else 0) := by
    intro i
    by_cases heq : i = ⟨n, hn⟩
    · subst heq; simp
    · have hne : (i : ℕ) ≠ n := fun h' => heq (Fin.ext h')
      have hiff : (i : ℕ) < n + 1 ↔ (i : ℕ) < n := by omega
      simp [heq, hiff]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma walkShift_succ_of_ge (h : ℝ) {N n : ℕ} (hn : 2 * N ≤ n)
    (σ : Fin (2 * N) → Bool) :
    walkShift h N (n + 1) σ = walkShift h N n σ := by
  unfold walkShift
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : (i : ℕ) < n := lt_of_lt_of_le i.isLt hn
  have h2 : (i : ℕ) < n + 1 := Nat.lt_succ_of_lt h1
  simp [h1, h2]

private lemma walkShift_abs_le {h : ℝ} (hh : 0 ≤ h) (N n : ℕ) (σ : Fin (2 * N) → Bool) :
    |(walkShift h N n σ).re| ≤ (2 * N : ℝ) * h ∧
      |(walkShift h N n σ).im| ≤ (2 * N : ℝ) * h := by
  have hstep : ∀ i : Fin (2 * N),
      |(if (i : ℕ) < n then stepVec h i (σ i) else 0).re| ≤ h ∧
      |(if (i : ℕ) < n then stepVec h i (σ i) else 0).im| ≤ h := by
    intro i
    split_ifs with hi
    · unfold stepVec
      split_ifs
      · cases σ i <;> simp [signBool, abs_of_nonneg hh, hh]
      · cases σ i <;> simp [signBool, abs_of_nonneg hh, hh]
    · simp [hh]
  constructor
  · unfold walkShift
    rw [Complex.re_sum]
    calc
      |∑ i : Fin (2 * N), (if (i : ℕ) < n then stepVec h i (σ i) else 0).re|
          ≤ ∑ i : Fin (2 * N), |(if (i : ℕ) < n then stepVec h i (σ i) else 0).re| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin (2 * N), h := Finset.sum_le_sum fun i _ => (hstep i).1
      _ = (2 * N : ℝ) * h := by simp [Nat.cast_mul]
  · unfold walkShift
    rw [Complex.im_sum]
    calc
      |∑ i : Fin (2 * N), (if (i : ℕ) < n then stepVec h i (σ i) else 0).im|
          ≤ ∑ i : Fin (2 * N), |(if (i : ℕ) < n then stepVec h i (σ i) else 0).im| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin (2 * N), h := Finset.sum_le_sum fun i _ => (hstep i).2
      _ = (2 * N : ℝ) * h := by simp [Nat.cast_mul]

/- Discrete horizontal and vertical averaging / finite-difference operators on `ℂ → ℝ`. -/
private def avgX (h : ℝ) (φ : ℂ → ℝ) (z : ℂ) : ℝ :=
  (φ (z + (h : ℂ)) + φ (z - (h : ℂ))) / 2

private def avgY (h : ℝ) (φ : ℂ → ℝ) (z : ℂ) : ℝ :=
  (φ (z + (h : ℂ) * Complex.I) + φ (z - (h : ℂ) * Complex.I)) / 2

private def diffX (h : ℝ) (φ : ℂ → ℝ) (z : ℂ) : ℝ :=
  (φ (z + (h : ℂ)) - φ (z - (h : ℂ))) / 2

private def diffY (h : ℝ) (φ : ℂ → ℝ) (z : ℂ) : ℝ :=
  (φ (z + (h : ℂ) * Complex.I) - φ (z - (h : ℂ) * Complex.I)) / 2

/- Backward recursion computing exact conditional expectations of the alternating walk. -/
private def backRec (h : ℝ) : ℕ → (ℂ → ℝ) → (ℂ → ℝ)
  | 0, φ => φ
  | r + 1, φ => if Even r then avgY h (backRec h r φ) else avgX h (backRec h r φ)

private def backVal (h : ℝ) (N : ℕ) (φ : ℂ → ℝ) (n : ℕ) : ℂ → ℝ :=
  backRec h (2 * N - n) φ

private lemma backVal_step (h : ℝ) {N n : ℕ} (hn : n < 2 * N) (φ : ℂ → ℝ) :
    backVal h N φ n =
      if Even n then avgX h (backVal h N φ (n + 1)) else avgY h (backVal h N φ (n + 1)) := by
  unfold backVal
  have hsub : 2 * N - n = (2 * N - (n + 1)) + 1 := by omega
  rw [hsub, backRec]
  have hpar : Even (2 * N - (n + 1)) ↔ ¬ Even n := by
    rw [Nat.even_iff, Nat.even_iff]
    omega
  by_cases he : Even n
  · simp [he, hpar.not.mpr (not_not.mpr he)]
  · simp [he, hpar.mpr he]

private lemma continuous_backRec (h : ℝ) (r : ℕ) {φ : ℂ → ℝ} (hφ : Continuous φ) :
    Continuous (backRec h r φ) := by
  induction r with
  | zero => exact hφ
  | succ r ih =>
    unfold backRec
    split_ifs
    · unfold avgY; fun_prop
    · unfold avgX; fun_prop

private lemma abs_backRec_le (h : ℝ) (r : ℕ) {φ : ℂ → ℝ} {B : ℝ}
    (hB : ∀ z, |φ z| ≤ B) (z : ℂ) : |backRec h r φ z| ≤ B := by
  induction r generalizing z with
  | zero => exact hB z
  | succ r ih =>
    unfold backRec
    split_ifs
    · unfold avgY
      calc
        |(backRec h r φ (z + (h : ℂ) * Complex.I) +
            backRec h r φ (z - (h : ℂ) * Complex.I)) / 2|
            ≤ (|backRec h r φ (z + (h : ℂ) * Complex.I)| +
                |backRec h r φ (z - (h : ℂ) * Complex.I)|) / 2 := by
              rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
              gcongr
              exact abs_add_le _ _
        _ ≤ (B + B) / 2 := by linarith [ih (z + (h : ℂ) * Complex.I), ih (z - (h : ℂ) * Complex.I)]
        _ = B := by ring
    · unfold avgX
      calc
        |(backRec h r φ (z + (h : ℂ)) + backRec h r φ (z - (h : ℂ))) / 2|
            ≤ (|backRec h r φ (z + (h : ℂ))| + |backRec h r φ (z - (h : ℂ))|) / 2 := by
              rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
              gcongr
              exact abs_add_le _ _
        _ ≤ (B + B) / 2 := by linarith [ih (z + (h : ℂ)), ih (z - (h : ℂ))]
        _ = B := by ring

private lemma backRec_eq_zero_outside {h : ℝ} (hh : 0 ≤ h) (r : ℕ) {φ : ℂ → ℝ} {S : ℝ}
    (hS : ∀ z : ℂ, z ∉ walkBox S → φ z = 0) :
    ∀ z : ℂ, z ∉ walkBox (S + (r : ℝ) * h) → backRec h r φ z = 0 := by
  induction r with
  | zero =>
    intro z hz
    have h0 : S + ((0 : ℕ) : ℝ) * h = S := by simp
    rw [h0] at hz
    exact hS z hz
  | succ r ih =>
    intro z hz
    have hout : S + (r : ℝ) * h + h < |z.re| ∨ S + (r : ℝ) * h + h < |z.im| := by
      rw [walkBox, mem_ofPred_eq, not_and_or, not_le, not_le] at hz
      push_cast at hz
      rcases hz with h1 | h2
      · left; linarith
      · right; linarith
    unfold backRec
    split_ifs
    · unfold avgY
      have hp : z + (h : ℂ) * Complex.I ∉ walkBox (S + (r : ℝ) * h) := by
        rw [walkBox, mem_ofPred_eq, not_and_or, not_le, not_le]
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
          Complex.mul_im]
        rcases hout with h1 | h2
        · left; linarith
        · right; have := abs_sub_abs_le_abs_add z.im h
          rw [abs_of_nonneg hh] at this; linarith
      have hm : z - (h : ℂ) * Complex.I ∉ walkBox (S + (r : ℝ) * h) := by
        rw [walkBox, mem_ofPred_eq, not_and_or, not_le, not_le]
        simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_self, sub_zero, Complex.sub_im,
          Complex.mul_im, add_zero]
        rcases hout with h1 | h2
        · left; linarith
        · right; have := abs_sub_abs_le_abs_sub z.im h
          rw [abs_of_nonneg hh] at this; linarith
      rw [ih _ hp, ih _ hm]; norm_num
    · unfold avgX
      have hp : z + (h : ℂ) ∉ walkBox (S + (r : ℝ) * h) := by
        rw [walkBox, mem_ofPred_eq, not_and_or, not_le, not_le]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero]
        rcases hout with h1 | h2
        · left; have := abs_sub_abs_le_abs_add z.re h
          rw [abs_of_nonneg hh] at this; linarith
        · right; linarith
      have hm : z - (h : ℂ) ∉ walkBox (S + (r : ℝ) * h) := by
        rw [walkBox, mem_ofPred_eq, not_and_or, not_le, not_le]
        simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
        rcases hout with h1 | h2
        · left; have := abs_sub_abs_le_abs_sub z.re h
          rw [abs_of_nonneg hh] at this; linarith
        · right; linarith
      rw [ih _ hp, ih _ hm]; norm_num

private lemma integral_walkPos_eq {h S R : ℝ} (hh : 0 ≤ h) (N n : ℕ)
    (hSR : S + (2 * N : ℝ) * h ≤ R) {ψ : ℂ → ℝ} (hψ_cont : Continuous ψ)
    (hψ_supp : ∀ z : ℂ, z ∉ walkBox S → ψ z = 0) :
    (∫ ω : WalkSpace N, ψ (walkPos h N n ω) ∂walkMeasure N R) = ∫ z : ℂ, ψ z := by
  have hψ_bdd : ∃ B : ℝ, ∀ z, |ψ z| ≤ B := by
    have hcomp : IsCompact (walkBox S) := by
      have hsub : walkBox S ⊆ Metric.closedBall (0 : ℂ) (2 * max S 0) := by
        intro z hz
        rw [Metric.mem_closedBall, dist_zero_right]
        have hre : |z.re| ≤ max S 0 := hz.1.trans (le_max_left S 0)
        have him : |z.im| ≤ max S 0 := hz.2.trans (le_max_left S 0)
        linarith [Complex.norm_le_abs_re_add_abs_im z]
      have hcl : IsClosed (walkBox S) :=
        (isClosed_le (continuous_abs.comp Complex.continuous_re) continuous_const).inter
          (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const)
      exact (isCompact_closedBall (0 : ℂ) (2 * max S 0)).of_isClosed_subset hcl hsub
    obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn hψ_cont.continuousOn
    refine ⟨max B 0, fun z => ?_⟩
    by_cases hz : z ∈ walkBox S
    · exact (hB z hz).trans (le_max_left B 0)
    · rw [hψ_supp z hz, abs_zero]; exact le_max_right B 0
  obtain ⟨B, hB⟩ := hψ_bdd
  have hmeas_pos : Measurable (walkPos h N n) := by
    unfold walkPos
    exact measurable_fst.add ((measurable_of_finite (walkShift h N n)).comp measurable_snd)
  have hint_prod : Integrable (fun ω : WalkSpace N => ψ (walkPos h N n ω)) (walkMeasure N R) := by
    refine Integrable.of_bound (hψ_cont.measurable.comp hmeas_pos).aestronglyMeasurable B ?_
    filter_upwards with ω
    exact hB _
  rw [walkMeasure, integral_prod_symm _ hint_prod]
  have hinner : ∀ σ : Fin (2 * N) → Bool,
      (∫ z in walkBox R, ψ (z + walkShift h N n σ)) = ∫ w : ℂ, ψ w := by
    intro σ
    let s : ℂ := walkShift h N n σ
    have hs := walkShift_abs_le hh N n σ
    have hmp : MeasurePreserving (fun z : ℂ => z + s) volume volume :=
      measurePreserving_add_right volume s
    have hcomp := hmp.setIntegral_preimage_emb (measurableEmbedding_addRight s) ψ
      ((fun z : ℂ => z + s) '' walkBox R)
    have hpre : (fun z : ℂ => z + s) ⁻¹' ((fun z : ℂ => z + s) '' walkBox R) = walkBox R :=
      Set.preimage_image_eq _ (add_left_injective s)
    rw [hpre] at hcomp
    change (∫ z in walkBox R, ψ (z + s)) = ∫ w : ℂ, ψ w
    rw [hcomp]
    have hsub : walkBox S ⊆ (fun z : ℂ => z + s) '' walkBox R := by
      intro w hw
      refine ⟨w - s, ?_, sub_add_cancel w s⟩
      rw [walkBox, mem_ofPred_eq] at hw ⊢
      constructor
      · calc
          |(w - s).re| = |w.re - s.re| := rfl
          _ ≤ |w.re| + |s.re| := abs_sub _ _
          _ ≤ S + (2 * N : ℝ) * h := add_le_add hw.1 hs.1
          _ ≤ R := hSR
      · calc
          |(w - s).im| = |w.im - s.im| := rfl
          _ ≤ |w.im| + |s.im| := abs_sub _ _
          _ ≤ S + (2 * N : ℝ) * h := add_le_add hw.2 hs.2
          _ ≤ R := hSR
    have hmeas_img : MeasurableSet ((fun z : ℂ => z + s) '' walkBox R) :=
      (measurableEmbedding_addRight s).measurableSet_image.mpr (measurableSet_walkBox R)
    rw [← integral_indicator hmeas_img]
    congr 1
    funext w
    by_cases hw : w ∈ (fun z : ℂ => z + s) '' walkBox R
    · exact Set.indicator_of_mem hw ψ
    · rw [Set.indicator_of_notMem hw]
      exact (hψ_supp w (fun hws => hw (hsub hws))).symm
  simp_rw [walkPos, hinner, integral_const]
  simp [Measure.real, measure_univ]

/- The backward-expectation martingale `M_n(ω) = u_n(W_n(ω))`. -/
private def walkMart (h : ℝ) (N : ℕ) (φ : ℂ → ℝ) (n : ℕ) (ω : WalkSpace N) : ℝ :=
  backVal h N φ n (walkPos h N n ω)

/- Deterministic alternating sign value `(-1)^n` for `n < 2N` and `0` thereafter. -/
private def altSignVal (N : ℕ) (n : ℕ) : ℝ :=
  if n < 2 * N then (if Even n then 1 else -1) else 0

/- Deterministic alternating signs `(-1)^n` for `n < 2N` and `0` thereafter. -/
private def altSign (N : ℕ) (n : ℕ) (_ : WalkSpace N) : ℝ :=
  altSignVal N n

/- The contractive martingale transform of `walkMart` by `altSign`. -/
private def walkTrans (h : ℝ) (N : ℕ) (φ : ℂ → ℝ) : ℕ → WalkSpace N → ℝ
  | 0, _ => 0
  | n + 1, ω =>
      walkTrans h N φ n ω + altSign N n ω * (walkMart h N φ (n + 1) ω - walkMart h N φ n ω)

private lemma walkMart_comp_walkProj (h : ℝ) (N n : ℕ) (φ : ℂ → ℝ) (ω : WalkSpace N) :
    walkMart h N φ n (walkProj N n ω) = walkMart h N φ n ω := by
  unfold walkMart walkPos walkShift walkProj
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : (i : ℕ) < n
  · simp [hi]
  · simp [hi]

private lemma stronglyAdapted_walkMart (h : ℝ) (N : ℕ) {φ : ℂ → ℝ} (hφ : Continuous φ) :
    StronglyAdapted (walkFiltration N) (walkMart h N φ) := by
  intro n
  have hmeas_amb : Measurable (walkMart h N φ n) := by
    have hcont : Continuous (backVal h N φ n) := continuous_backRec h _ hφ
    have hpos : Measurable (walkPos h N n) :=
      measurable_fst.add ((measurable_of_finite (walkShift h N n)).comp measurable_snd)
    exact hcont.measurable.comp hpos
  have heq : walkMart h N φ n = walkMart h N φ n ∘ walkProj N n := by
    funext ω; exact (walkMart_comp_walkProj h N n φ ω).symm
  rw [heq]
  exact (hmeas_amb.comp (comap_measurable (walkProj N n))).stronglyMeasurable

private lemma memLp_walkMart (h : ℝ) (N : ℕ) (R p : ℝ) {φ : ℂ → ℝ} {B : ℝ}
    (hφ : Continuous φ) (hB : ∀ z, |φ z| ≤ B) (n : ℕ) :
    MemLp (walkMart h N φ n) (ENNReal.ofReal p) (walkMeasure N R) := by
  have had := (stronglyAdapted_walkMart h N hφ n).mono ((walkFiltration N).le n)
  refine MemLp.of_bound had.aestronglyMeasurable B ?_
  filter_upwards with ω
  exact abs_backRec_le h _ hB _

private lemma walkMart_avg_flip (h : ℝ) {N n : ℕ} (hn : n < 2 * N) (φ : ℂ → ℝ)
    (ω : WalkSpace N) :
    (walkMart h N φ (n + 1) ω + walkMart h N φ (n + 1) (flipCoord ⟨n, hn⟩ ω)) / 2 =
      walkMart h N φ n ω := by
  have hpos1 : walkPos h N (n + 1) ω =
      walkPos h N n ω + stepVec h n (ω.2 ⟨n, hn⟩) := by
    unfold walkPos
    rw [walkShift_succ_of_lt h hn, add_assoc]
  have hpos2 : walkPos h N (n + 1) (flipCoord ⟨n, hn⟩ ω) =
      walkPos h N n ω + stepVec h n (!(ω.2 ⟨n, hn⟩)) := by
    unfold walkPos flipCoord
    rw [walkShift_succ_of_lt h hn, add_assoc]
    have hshift : walkShift h N n (flipCoin ⟨n, hn⟩ ω.2) = walkShift h N n ω.2 := by
      unfold walkShift flipCoin
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with hi
      · have hne : i ≠ ⟨n, hn⟩ := fun h' => by
          have := congrArg Fin.val h'
          dsimp at this
          omega
        simp [hne]
      · rfl
    rw [hshift]
    simp [flipCoin]
  unfold walkMart
  rw [hpos1, hpos2, backVal_step h hn]
  by_cases he : Even n
  · simp only [he, ↓reduceIte, stepVec, avgX]
    cases ω.2 ⟨n, hn⟩
    · simp only [Bool.not_false, signBool, ↓reduceIte, Bool.false_eq_true, neg_mul, one_mul,
        Complex.ofReal_neg, ← sub_eq_add_neg]
      ring
    · simp only [Bool.not_true, signBool, ↓reduceIte, Bool.false_eq_true, neg_mul, one_mul,
        Complex.ofReal_neg, ← sub_eq_add_neg]
  · simp only [he, ↓reduceIte, stepVec, avgY]
    cases ω.2 ⟨n, hn⟩
    · simp only [Bool.not_false, signBool, ↓reduceIte, Bool.false_eq_true, neg_mul, one_mul,
        Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg]
      ring
    · simp only [Bool.not_true, signBool, ↓reduceIte, Bool.false_eq_true, neg_mul, one_mul,
        Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg]

private lemma martingale_walkMart (h : ℝ) (N : ℕ) (R : ℝ) {φ : ℂ → ℝ} {B : ℝ}
    (hφ : Continuous φ) (hB : ∀ z, |φ z| ≤ B) :
    Martingale (walkMart h N φ) (walkFiltration N) (walkMeasure N R) := by
  have hint : ∀ n, Integrable (walkMart h N φ n) (walkMeasure N R) := fun n =>
    (memLp_walkMart h N R 1 hφ hB n).integrable (by simp)
  refine martingale_nat (stronglyAdapted_walkMart h N hφ) hint fun n => ?_
  by_cases hn : n < 2 * N
  · refine ae_eq_condExp_of_forall_setIntegral_eq ((walkFiltration N).le n) (hint (n + 1))
      (fun s _ _ => (hint n).integrableOn) ?_
      (stronglyAdapted_walkMart h N hφ n).aestronglyMeasurable
    intro s hs _
    obtain ⟨A, hA, rfl⟩ := hs
    let k : Fin (2 * N) := ⟨n, hn⟩
    have hmp := measurePreserving_flipCoord R k
    have hpre : flipCoord k ⁻¹' (walkProj N n ⁻¹' A) = walkProj N n ⁻¹' A := by
      ext ω
      simp only [Set.mem_preimage]
      rw [walkProj_flipCoord k le_rfl ω]
    have hmeas_flip : MeasurableEmbedding (flipCoord k) := by
      let e : WalkSpace N ≃ᵐ WalkSpace N :=
        (MeasurableEquiv.refl ℂ).prodCongr
          { toEquiv := flipCoinEquiv k
            measurable_toFun := measurable_of_finite _
            measurable_invFun := measurable_of_finite _ }
      exact e.measurableEmbedding
    have hflip_eq :
        (∫ ω in walkProj N n ⁻¹' A, walkMart h N φ (n + 1) (flipCoord k ω) ∂walkMeasure N R) =
        ∫ ω in walkProj N n ⁻¹' A, walkMart h N φ (n + 1) ω ∂walkMeasure N R := by
      have h1 := hmp.setIntegral_preimage_emb hmeas_flip (walkMart h N φ (n + 1))
        (walkProj N n ⁻¹' A)
      rwa [hpre] at h1
    have hsum :
        (∫ ω in walkProj N n ⁻¹' A, walkMart h N φ n ω ∂walkMeasure N R) =
        ((∫ ω in walkProj N n ⁻¹' A, walkMart h N φ (n + 1) ω ∂walkMeasure N R) +
         (∫ ω in walkProj N n ⁻¹' A, walkMart h N φ (n + 1) (flipCoord k ω) ∂walkMeasure N R)) /
          2 := by
      have hint2 : IntegrableOn (fun ω => walkMart h N φ (n + 1) (flipCoord k ω))
          (walkProj N n ⁻¹' A) (walkMeasure N R) := by
        have hcomp : Integrable (fun ω => walkMart h N φ (n + 1) (flipCoord k ω))
            (walkMeasure N R) :=
          (hmp.integrable_comp_emb hmeas_flip).mpr (hint (n + 1))
        exact hcomp.integrableOn
      rw [← integral_add (hint (n + 1)).integrableOn hint2, ← integral_div]
      refine setIntegral_congr_fun ((measurable_walkProj N n) hA) fun ω _ => ?_
      exact (walkMart_avg_flip h hn φ ω).symm
    rw [hsum, hflip_eq]
    ring
  · have hge : 2 * N ≤ n := not_lt.mp hn
    have heq : walkMart h N φ (n + 1) = walkMart h N φ n := by
      funext ω
      unfold walkMart backVal walkPos
      have hsub1 : 2 * N - (n + 1) = 0 := by omega
      have hsub2 : 2 * N - n = 0 := by omega
      rw [hsub1, hsub2, walkShift_succ_of_ge h hge]
    rw [heq, condExp_of_stronglyMeasurable ((walkFiltration N).le n)
      (stronglyAdapted_walkMart h N hφ n) (hint n)]

private lemma isContractiveTransform_walkTrans (h : ℝ) (N : ℕ) (φ : ℂ → ℝ) :
    IsContractiveTransform (walkFiltration N) (walkMart h N φ) (walkTrans h N φ) (altSign N) where
  init ω := by simp [walkTrans]
  step n ω := by simp [walkTrans]
  bound n ω := by
    unfold altSign altSignVal
    split_ifs <;> norm_num
  predictable n := by
    unfold altSign
    exact stronglyMeasurable_const
  measurable_zero := stronglyMeasurable_const

private lemma walkMart_increment (h : ℝ) {N n : ℕ} (hn : n < 2 * N) (φ : ℂ → ℝ)
    (ω : WalkSpace N) :
    walkMart h N φ (n + 1) ω - walkMart h N φ n ω =
      signBool (ω.2 ⟨n, hn⟩) *
        (if Even n then diffX h (backVal h N φ (n + 1)) (walkPos h N n ω)
          else diffY h (backVal h N φ (n + 1)) (walkPos h N n ω)) := by
  have hpos1 : walkPos h N (n + 1) ω =
      walkPos h N n ω + stepVec h n (ω.2 ⟨n, hn⟩) := by
    unfold walkPos
    rw [walkShift_succ_of_lt h hn, add_assoc]
  unfold walkMart
  rw [hpos1, backVal_step h hn]
  by_cases he : Even n
  · simp only [he, ↓reduceIte, stepVec, avgX, diffX]
    cases ω.2 ⟨n, hn⟩ <;> simp [signBool, ← sub_eq_add_neg] <;> ring
  · simp only [he, ↓reduceIte, stepVec, avgY, diffY]
    cases ω.2 ⟨n, hn⟩ <;> simp [signBool, ← sub_eq_add_neg] <;> ring

/- Exact pairing identity between the martingale transform `walkTrans` and a second martingale. -/
private lemma integral_walkTrans_mul_walkMart {h S R : ℝ} (hh : 0 ≤ h) (N : ℕ)
    (hSR : S + (4 * N + 1 : ℝ) * h ≤ R) {f g : ℂ → ℝ} {Bf Bg : ℝ}
    (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf_bdd : ∀ z, |f z| ≤ Bf) (hg_bdd : ∀ z, |g z| ≤ Bg)
    (hf_supp : ∀ z, z ∉ walkBox S → f z = 0) :
    (∫ ω : WalkSpace N,
      walkTrans h N f (2 * N) ω * walkMart h N g (2 * N) ω ∂walkMeasure N R) =
    ∑ k ∈ Finset.range N,
      ((∫ z : ℂ, diffX h (backVal h N f (2 * k + 1)) z *
          diffX h (backVal h N g (2 * k + 1)) z) -
       (∫ z : ℂ, diffY h (backVal h N f (2 * k + 2)) z *
          diffY h (backVal h N g (2 * k + 2)) z)) := by
  have hMf := martingale_walkMart h N R hf_cont hf_bdd
  have hMg := martingale_walkMart h N R hg_cont hg_bdd
  have hTf := isContractiveTransform_walkTrans h N f
  have hG_ad : StronglyAdapted (walkFiltration N) (walkTrans h N f) :=
    hTf.adapted hMf.stronglyAdapted
  have hG_mem : ∀ n, MemLp (walkTrans h N f n) (ENNReal.ofReal 2) (walkMeasure N R) :=
    hTf.memLp hMf (fun n => memLp_walkMart h N R 2 hf_cont hf_bdd n)
  have hMf_mem : ∀ n, MemLp (walkMart h N f n) (ENNReal.ofReal 2) (walkMeasure N R) :=
    fun n => memLp_walkMart h N R 2 hf_cont hf_bdd n
  have hMg_mem : ∀ n, MemLp (walkMart h N g n) (ENNReal.ofReal 2) (walkMeasure N R) :=
    fun n => memLp_walkMart h N R 2 hg_cont hg_bdd n
  -- Telescoping via martingale orthogonality
  have htele : ∀ m : ℕ,
      (∫ ω : WalkSpace N, walkTrans h N f m ω * walkMart h N g m ω ∂walkMeasure N R) =
      ∑ n ∈ Finset.range m,
        ∫ ω : WalkSpace N,
          altSign N n ω * (walkMart h N f (n + 1) ω - walkMart h N f n ω) *
            (walkMart h N g (n + 1) ω - walkMart h N g n ω) ∂walkMeasure N R := by
    intro m
    induction m with
    | zero => simp [walkTrans]
    | succ m ih =>
      rw [Finset.sum_range_succ, ← ih]
      let G := walkTrans h N f
      let Mf := walkMart h N f
      let Mg := walkMart h N g
      have hprod : ∀ ω, G (m + 1) ω * Mg (m + 1) ω =
          G m ω * Mg m ω + G m ω * (Mg (m + 1) ω - Mg m ω) +
          (altSign N m ω * Mg m ω) * (Mf (m + 1) ω - Mf m ω) +
          altSign N m ω * (Mf (m + 1) ω - Mf m ω) * (Mg (m + 1) ω - Mg m ω) := by
        intro ω
        simp only [G, walkTrans]
        ring
      have hint_mul : ∀ {u v : WalkSpace N → ℝ},
          MemLp u (ENNReal.ofReal 2) (walkMeasure N R) →
          MemLp v (ENNReal.ofReal 2) (walkMeasure N R) →
          Integrable (fun ω => u ω * v ω) (walkMeasure N R) := by
        intro u v hu hv
        have h2 : ENNReal.ofReal 2 = 2 := by norm_num
        rw [h2] at hu hv
        exact hu.integrable_mul hv
      have h1 : Integrable (fun ω => G m ω * Mg m ω) (walkMeasure N R) :=
        hint_mul (hG_mem m) (hMg_mem m)
      have h2 : Integrable (fun ω => G m ω * (Mg (m + 1) ω - Mg m ω)) (walkMeasure N R) :=
        hint_mul (hG_mem m) ((hMg_mem (m + 1)).sub (hMg_mem m))
      have h3 : Integrable (fun ω => (altSign N m ω * Mg m ω) * (Mf (m + 1) ω - Mf m ω))
          (walkMeasure N R) := by
        have hcm : MemLp (fun ω => altSign N m ω * Mg m ω) (ENNReal.ofReal 2) (walkMeasure N R) :=
          (hMg_mem m).const_mul (altSignVal N m)
        exact hint_mul hcm ((hMf_mem (m + 1)).sub (hMf_mem m))
      have h4 : Integrable
          (fun ω => altSign N m ω * (Mf (m + 1) ω - Mf m ω) * (Mg (m + 1) ω - Mg m ω))
          (walkMeasure N R) := by
        have hcm : MemLp (fun ω => altSign N m ω * (Mf (m + 1) ω - Mf m ω))
            (ENNReal.ofReal 2) (walkMeasure N R) :=
          ((hMf_mem (m + 1)).sub (hMf_mem m)).const_mul (altSignVal N m)
        exact hint_mul hcm ((hMg_mem (m + 1)).sub (hMg_mem m))
      have horth1 : (∫ ω, G m ω * (Mg (m + 1) ω - Mg m ω) ∂walkMeasure N R) = 0 :=
        integral_mul_increment_eq_zero hMg (hG_ad m) h2
      have horth2 : (∫ ω, (altSign N m ω * Mg m ω) * (Mf (m + 1) ω - Mf m ω) ∂walkMeasure N R) =
          0 := by
        have hsm : StronglyMeasurable[walkFiltration N m] (fun ω => altSign N m ω * Mg m ω) :=
          (hTf.predictable m).mul (hMg.stronglyAdapted m)
        exact integral_mul_increment_eq_zero hMf hsm h3
      have h12 : Integrable (fun ω => G m ω * Mg m ω + G m ω * (Mg (m + 1) ω - Mg m ω))
          (walkMeasure N R) := h1.add h2
      have h123 : Integrable (fun ω => G m ω * Mg m ω + G m ω * (Mg (m + 1) ω - Mg m ω) +
          (altSign N m ω * Mg m ω) * (Mf (m + 1) ω - Mf m ω)) (walkMeasure N R) := h12.add h3
      have hprod_eq : (∫ ω, G (m + 1) ω * Mg (m + 1) ω ∂walkMeasure N R) =
          ∫ ω, ((G m ω * Mg m ω + G m ω * (Mg (m + 1) ω - Mg m ω) +
            (altSign N m ω * Mg m ω) * (Mf (m + 1) ω - Mf m ω)) +
            altSign N m ω * (Mf (m + 1) ω - Mf m ω) * (Mg (m + 1) ω - Mg m ω))
            ∂walkMeasure N R := by
        congr 1; funext ω; exact hprod ω
      change (∫ ω, G (m + 1) ω * Mg (m + 1) ω ∂walkMeasure N R) =
        (∫ ω, G m ω * Mg m ω ∂walkMeasure N R) +
        ∫ ω, altSign N m ω * (Mf (m + 1) ω - Mf m ω) * (Mg (m + 1) ω - Mg m ω)
          ∂walkMeasure N R
      rw [hprod_eq, integral_add h123 h4, integral_add h12 h3,
        integral_add h1 h2, horth1, horth2, add_zero, add_zero]
  rw [htele (2 * N)]
  -- Pair consecutive even/odd terms `n = 2*k` and `n = 2*k + 1`
  have hpair : ∀ (M : ℕ) (F : ℕ → ℝ),
      (∑ n ∈ Finset.range (2 * M), F n) =
      ∑ k ∈ Finset.range M, (F (2 * k) + F (2 * k + 1)) := by
    intro M F
    induction M with
    | zero => simp
    | succ M ih =>
      rw [mul_add, mul_one, Finset.sum_range_succ, Finset.sum_range_succ, ih,
        Finset.sum_range_succ, add_assoc]
  rw [hpair N]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_lt : k < N := Finset.mem_range.mp hk
  have h2k : 2 * k < 2 * N := by omega
  have h2k1 : 2 * k + 1 < 2 * N := by omega
  -- Evaluate the even step `2 * k`
  have heven :
      (∫ ω : WalkSpace N,
        altSign N (2 * k) ω * (walkMart h N f (2 * k + 1) ω - walkMart h N f (2 * k) ω) *
          (walkMart h N g (2 * k + 1) ω - walkMart h N g (2 * k) ω) ∂walkMeasure N R) =
      ∫ z : ℂ, diffX h (backVal h N f (2 * k + 1)) z * diffX h (backVal h N g (2 * k + 1)) z := by
    have heq : ∀ ω : WalkSpace N,
        altSign N (2 * k) ω * (walkMart h N f (2 * k + 1) ω - walkMart h N f (2 * k) ω) *
          (walkMart h N g (2 * k + 1) ω - walkMart h N g (2 * k) ω) =
        diffX h (backVal h N f (2 * k + 1)) (walkPos h N (2 * k) ω) *
          diffX h (backVal h N g (2 * k + 1)) (walkPos h N (2 * k) ω) := by
      intro ω
      rw [walkMart_increment h h2k f ω, walkMart_increment h h2k g ω]
      have hev : Even (2 * k) := even_two_mul k
      simp only [altSign, altSignVal, h2k, hev, ↓reduceIte, one_mul]
      calc
        signBool (ω.2 ⟨2 * k, h2k⟩) * diffX h (backVal h N f (2 * k + 1)) (walkPos h N (2 * k) ω) *
            (signBool (ω.2 ⟨2 * k, h2k⟩) *
              diffX h (backVal h N g (2 * k + 1)) (walkPos h N (2 * k) ω))
            = (signBool (ω.2 ⟨2 * k, h2k⟩) * signBool (ω.2 ⟨2 * k, h2k⟩)) *
                (diffX h (backVal h N f (2 * k + 1)) (walkPos h N (2 * k) ω) *
                  diffX h (backVal h N g (2 * k + 1)) (walkPos h N (2 * k) ω)) := by ring
        _ = diffX h (backVal h N f (2 * k + 1)) (walkPos h N (2 * k) ω) *
              diffX h (backVal h N g (2 * k + 1)) (walkPos h N (2 * k) ω) := by
            rw [signBool_sq, one_mul]
    simp_rw [heq]
    have hcont_prod : Continuous (fun z : ℂ =>
        diffX h (backVal h N f (2 * k + 1)) z * diffX h (backVal h N g (2 * k + 1)) z) := by
      have hc1 : Continuous (backVal h N f (2 * k + 1)) := continuous_backRec h _ hf_cont
      have hc2 : Continuous (backVal h N g (2 * k + 1)) := continuous_backRec h _ hg_cont
      unfold diffX; fun_prop
    have hsupp_prod : ∀ z : ℂ, z ∉ walkBox (S + (2 * N + 1 : ℝ) * h) →
        diffX h (backVal h N f (2 * k + 1)) z * diffX h (backVal h N g (2 * k + 1)) z = 0 := by
      intro z hz
      have hle_r : ((2 * N - (2 * k + 1) : ℕ) : ℝ) ≤ (2 * N : ℝ) := by
        exact_mod_cast Nat.sub_le (2 * N) (2 * k + 1)
      have hz1 : z + (h : ℂ) ∉ walkBox (S + ((2 * N - (2 * k + 1) : ℕ) : ℝ) * h) := by
        rw [walkBox, mem_ofPred_eq, not_and_or, not_le, not_le] at hz ⊢
        simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero]
        rcases hz with h1 | h2
        · left
          have habs := abs_sub_abs_le_abs_add z.re h
          rw [abs_of_nonneg hh] at habs
          nlinarith
        · right; nlinarith
      have hz2 : z - (h : ℂ) ∉ walkBox (S + ((2 * N - (2 * k + 1) : ℕ) : ℝ) * h) := by
        rw [walkBox, mem_ofPred_eq, not_and_or, not_le, not_le] at hz ⊢
        simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
        rcases hz with h1 | h2
        · left
          have habs := abs_sub_abs_le_abs_sub z.re h
          rw [abs_of_nonneg hh] at habs
          nlinarith
        · right; nlinarith
      have h0 : diffX h (backVal h N f (2 * k + 1)) z = 0 := by
        unfold diffX backVal
        rw [backRec_eq_zero_outside hh _ hf_supp _ hz1,
          backRec_eq_zero_outside hh _ hf_supp _ hz2]
        norm_num
      rw [h0, zero_mul]
    exact integral_walkPos_eq hh N (2 * k) (by linarith) hcont_prod hsupp_prod
  -- Evaluate the odd step `2 * k + 1`
  have hodd :
      (∫ ω : WalkSpace N,
        altSign N (2 * k + 1) ω * (walkMart h N f (2 * k + 2) ω - walkMart h N f (2 * k + 1) ω) *
          (walkMart h N g (2 * k + 2) ω - walkMart h N g (2 * k + 1) ω) ∂walkMeasure N R) =
      -(∫ z : ℂ, diffY h (backVal h N f (2 * k + 2)) z *
        diffY h (backVal h N g (2 * k + 2)) z) := by
    have heq : ∀ ω : WalkSpace N,
        altSign N (2 * k + 1) ω * (walkMart h N f (2 * k + 2) ω - walkMart h N f (2 * k + 1) ω) *
          (walkMart h N g (2 * k + 2) ω - walkMart h N g (2 * k + 1) ω) =
        -(diffY h (backVal h N f (2 * k + 2)) (walkPos h N (2 * k + 1) ω) *
          diffY h (backVal h N g (2 * k + 2)) (walkPos h N (2 * k + 1) ω)) := by
      intro ω
      rw [walkMart_increment h h2k1 f ω, walkMart_increment h h2k1 g ω]
      have hnev : ¬ Even (2 * k + 1) := by rw [Nat.even_iff]; omega
      simp only [altSign, altSignVal, h2k1, hnev, ↓reduceIte]
      calc
        (-1 : ℝ) * (signBool (ω.2 ⟨2 * k + 1, h2k1⟩) *
            diffY h (backVal h N f (2 * k + 2)) (walkPos h N (2 * k + 1) ω)) *
            (signBool (ω.2 ⟨2 * k + 1, h2k1⟩) *
              diffY h (backVal h N g (2 * k + 2)) (walkPos h N (2 * k + 1) ω))
            = -(signBool (ω.2 ⟨2 * k + 1, h2k1⟩) * signBool (ω.2 ⟨2 * k + 1, h2k1⟩)) *
                (diffY h (backVal h N f (2 * k + 2)) (walkPos h N (2 * k + 1) ω) *
                  diffY h (backVal h N g (2 * k + 2)) (walkPos h N (2 * k + 1) ω)) := by ring
        _ = -(diffY h (backVal h N f (2 * k + 2)) (walkPos h N (2 * k + 1) ω) *
              diffY h (backVal h N g (2 * k + 2)) (walkPos h N (2 * k + 1) ω)) := by
            rw [signBool_sq, neg_one_mul]
    simp_rw [heq, integral_neg]
    congr 1
    have hcont_prod : Continuous (fun z : ℂ =>
        diffY h (backVal h N f (2 * k + 2)) z * diffY h (backVal h N g (2 * k + 2)) z) := by
      have hc1 : Continuous (backVal h N f (2 * k + 2)) := continuous_backRec h _ hf_cont
      have hc2 : Continuous (backVal h N g (2 * k + 2)) := continuous_backRec h _ hg_cont
      unfold diffY; fun_prop
    have hsupp_prod : ∀ z : ℂ, z ∉ walkBox (S + (2 * N + 1 : ℝ) * h) →
        diffY h (backVal h N f (2 * k + 2)) z * diffY h (backVal h N g (2 * k + 2)) z = 0 := by
      intro z hz
      have hle_r : ((2 * N - (2 * k + 2) : ℕ) : ℝ) ≤ (2 * N : ℝ) := by
        exact_mod_cast Nat.sub_le (2 * N) (2 * k + 2)
      have hz1 : z + (h : ℂ) * Complex.I ∉ walkBox (S + ((2 * N - (2 * k + 2) : ℕ) : ℝ) * h) := by
        rw [walkBox, mem_ofPred_eq, not_and_or, not_le, not_le] at hz ⊢
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
          Complex.mul_im]
        rcases hz with h1 | h2
        · left; nlinarith
        · right
          have habs := abs_sub_abs_le_abs_add z.im h
          rw [abs_of_nonneg hh] at habs
          nlinarith
      have hz2 : z - (h : ℂ) * Complex.I ∉ walkBox (S + ((2 * N - (2 * k + 2) : ℕ) : ℝ) * h) := by
        rw [walkBox, mem_ofPred_eq, not_and_or, not_le, not_le] at hz ⊢
        simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_self, sub_zero, Complex.sub_im,
          Complex.mul_im, add_zero]
        rcases hz with h1 | h2
        · left; nlinarith
        · right
          have habs := abs_sub_abs_le_abs_sub z.im h
          rw [abs_of_nonneg hh] at habs
          nlinarith
      have h0 : diffY h (backVal h N f (2 * k + 2)) z = 0 := by
        unfold diffY backVal
        rw [backRec_eq_zero_outside hh _ hf_supp _ hz1,
          backRec_eq_zero_outside hh _ hf_supp _ hz2]
        norm_num
      rw [h0, zero_mul]
    exact integral_walkPos_eq hh N (2 * k + 1) (by linarith) hcont_prod hsupp_prod
  rw [heven, hodd, sub_eq_add_neg]

/- Discrete martingale pairing bound from Burkholder's sharp inequality (`p* - 1`). -/
private lemma abs_discrete_pairing_le_burkholder {p q h S : ℝ} (hp : 1 < p)
    (hpq : p.HolderConjugate q) (hh : 0 ≤ h) (N : ℕ) {f g : ℂ → ℝ} {Bf Bg : ℝ}
    (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf_bdd : ∀ z, |f z| ≤ Bf) (hg_bdd : ∀ z, |g z| ≤ Bg)
    (hf_supp : ∀ z, z ∉ walkBox S → f z = 0)
    (hg_supp : ∀ z, z ∉ walkBox S → g z = 0) :
    |∑ k ∈ Finset.range N,
      ((∫ z : ℂ, diffX h (backVal h N f (2 * k + 1)) z * diffX h (backVal h N g (2 * k + 1)) z) -
       (∫ z : ℂ, diffY h (backVal h N f (2 * k + 2)) z * diffY h (backVal h N g (2 * k + 2)) z))| ≤
    (pstar p - 1) * (∫ z : ℂ, |f z| ^ p) ^ (1 / p) * (∫ z : ℂ, |g z| ^ q) ^ (1 / q) := by
  let R : ℝ := S + (4 * N + 1 : ℝ) * h
  have hpair := integral_walkTrans_mul_walkMart hh N le_rfl hf_cont hg_cont hf_bdd hg_bdd
    hf_supp
  rw [← hpair]
  have hMf := martingale_walkMart h N R hf_cont hf_bdd
  have hTf := isContractiveTransform_walkTrans h N f
  have hMf_mem : ∀ n, MemLp (walkMart h N f n) (ENNReal.ofReal p) (walkMeasure N R) :=
    fun n => memLp_walkMart h N R p hf_cont hf_bdd n
  have hG_mem : MemLp (walkTrans h N f (2 * N)) (ENNReal.ofReal p) (walkMeasure N R) :=
    hTf.memLp hMf hMf_mem (2 * N)
  have hMg_mem : MemLp (walkMart h N g (2 * N)) (ENNReal.ofReal q) (walkMeasure N R) :=
    memLp_walkMart h N R q hg_cont hg_bdd (2 * N)
  have hhol := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (Filter.Eventually.of_forall fun ω => abs_nonneg (walkTrans h N f (2 * N) ω))
    (Filter.Eventually.of_forall fun ω => abs_nonneg (walkMart h N g (2 * N) ω))
    hG_mem.abs hMg_mem.abs
  have hburk := rpow_integral_le_burkholder_sharp hp hTf hMf hMf_mem (2 * N)
  have hfp_eq : (∫ ω : WalkSpace N, |walkMart h N f (2 * N) ω| ^ p ∂walkMeasure N R) =
      ∫ z : ℂ, |f z| ^ p := by
    have hcont : Continuous (fun z : ℂ => |f z| ^ p) :=
      (continuous_abs.comp hf_cont).rpow_const fun _ => Or.inr (by linarith)
    have hsupp : ∀ z, z ∉ walkBox S → |f z| ^ p = 0 := fun z hz => by
      rw [hf_supp z hz, abs_zero, Real.zero_rpow (by linarith)]
    have hfun : (fun ω : WalkSpace N => |walkMart h N f (2 * N) ω| ^ p) =
        fun ω => |f (walkPos h N (2 * N) ω)| ^ p := by
      funext ω; simp [walkMart, backVal, backRec]
    rw [hfun]
    have hSR_le : S + (2 * N : ℝ) * h ≤ R := by
      dsimp only [R]
      have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      nlinarith
    exact integral_walkPos_eq hh N (2 * N) hSR_le hcont hsupp
  have hgq_eq : (∫ ω : WalkSpace N, |walkMart h N g (2 * N) ω| ^ q ∂walkMeasure N R) =
      ∫ z : ℂ, |g z| ^ q := by
    have hq0 : 0 < q := hpq.symm.pos
    have hcont : Continuous (fun z : ℂ => |g z| ^ q) :=
      (continuous_abs.comp hg_cont).rpow_const fun _ => Or.inr hq0.le
    have hsupp : ∀ z, z ∉ walkBox S → |g z| ^ q = 0 := fun z hz => by
      rw [hg_supp z hz, abs_zero, Real.zero_rpow hq0.ne']
    have hfun : (fun ω : WalkSpace N => |walkMart h N g (2 * N) ω| ^ q) =
        fun ω => |g (walkPos h N (2 * N) ω)| ^ q := by
      funext ω; simp [walkMart, backVal, backRec]
    rw [hfun]
    have hSR_le : S + (2 * N : ℝ) * h ≤ R := by
      dsimp only [R]
      have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      nlinarith
    exact integral_walkPos_eq hh N (2 * N) hSR_le hcont hsupp
  have hq_nn : 0 ≤ (∫ ω : WalkSpace N, |walkMart h N g (2 * N) ω| ^ q ∂walkMeasure N R) ^ (1 / q) :=
    Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) _
  calc
    |∫ ω : WalkSpace N, walkTrans h N f (2 * N) ω * walkMart h N g (2 * N) ω ∂walkMeasure N R|
        ≤ ∫ ω : WalkSpace N,
            |walkTrans h N f (2 * N) ω * walkMart h N g (2 * N) ω| ∂walkMeasure N R :=
          abs_integral_le_integral_abs
    _ = ∫ ω : WalkSpace N,
          |walkTrans h N f (2 * N) ω| * |walkMart h N g (2 * N) ω| ∂walkMeasure N R := by
          simp_rw [abs_mul]
    _ ≤ (∫ ω : WalkSpace N, |walkTrans h N f (2 * N) ω| ^ p ∂walkMeasure N R) ^ (1 / p) *
          (∫ ω : WalkSpace N, |walkMart h N g (2 * N) ω| ^ q ∂walkMeasure N R) ^ (1 / q) := hhol
    _ ≤ ((pstar p - 1) *
          (∫ ω : WalkSpace N, |walkMart h N f (2 * N) ω| ^ p ∂walkMeasure N R) ^ (1 / p)) *
          (∫ ω : WalkSpace N, |walkMart h N g (2 * N) ω| ^ q ∂walkMeasure N R) ^ (1 / q) :=
          mul_le_mul_of_nonneg_right hburk hq_nn
    _ = (pstar p - 1) * (∫ z : ℂ, |f z| ^ p) ^ (1 / p) * (∫ z : ℂ, |g z| ^ q) ^ (1 / q) := by
          rw [hfp_eq, hgq_eq]

/-! ### Fourier evaluation and scaling limit of the discrete space-time transform -/

private lemma fourier_translate (f : ℂ → ℂ) (a ξ : ℂ) :
    𝓕 (fun z : ℂ => f (z + a)) ξ =
      Complex.exp (↑(2 * Real.pi * inner ℝ a ξ) * Complex.I) * 𝓕 f ξ := by
  rw [Real.fourier_eq', Real.fourier_eq', ← integral_const_mul]
  have hmp : MeasurePreserving (fun z : ℂ => z + a) volume volume :=
    measurePreserving_add_right volume a
  have hcomp := hmp.integral_comp (measurableEmbedding_addRight a)
    (fun w : ℂ => Complex.exp (↑(2 * Real.pi * inner ℝ a ξ) * Complex.I) *
      (Complex.exp (↑(-2 * Real.pi * inner ℝ w ξ) * Complex.I) • f w))
  rw [← hcomp]
  congr 1
  funext z
  simp only [smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
  congr 2
  rw [inner_add_left]
  push_cast
  ring

private lemma fourier_avgX (h : ℝ) {φ : ℂ → ℝ} (hφ : Integrable (fun z => (φ z : ℂ))) (ξ : ℂ) :
    𝓕 (fun z : ℂ => (avgX h φ z : ℂ)) ξ =
      (Real.cos (2 * Real.pi * h * ξ.re) : ℂ) * 𝓕 (fun z => (φ z : ℂ)) ξ := by
  have hfun : (fun z : ℂ => (avgX h φ z : ℂ)) =
      fun z => (1 / 2 : ℂ) * ((φ (z + (h : ℂ)) : ℂ) + (φ (z - (h : ℂ)) : ℂ)) := by
    funext z; unfold avgX; push_cast; ring
  rw [hfun, Real.fourier_eq']
  have h1 : Integrable (fun z : ℂ => Complex.exp (↑(-2 * Real.pi * inner ℝ z ξ) * Complex.I) *
      (φ (z + (h : ℂ)) : ℂ)) := by
    refine (hφ.comp_add_right (h : ℂ)).norm.mono' ?_ ?_
    · exact ((Continuous.measurable (by fun_prop)).aestronglyMeasurable).mul
        (hφ.comp_add_right (h : ℂ)).aestronglyMeasurable
    · filter_upwards with z
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have h2 : Integrable (fun z : ℂ => Complex.exp (↑(-2 * Real.pi * inner ℝ z ξ) * Complex.I) *
      (φ (z - (h : ℂ)) : ℂ)) := by
    have hsub : Integrable (fun z : ℂ => (φ (z - (h : ℂ)) : ℂ)) := by
      simpa [sub_eq_add_neg] using hφ.comp_add_right (-(h : ℂ))
    refine hsub.norm.mono' ?_ ?_
    · exact ((Continuous.measurable (by fun_prop)).aestronglyMeasurable).mul
        hsub.aestronglyMeasurable
    · filter_upwards with z
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hsplit :
      (∫ z : ℂ, Complex.exp (↑(-2 * Real.pi * inner ℝ z ξ) * Complex.I) •
        ((1 / 2 : ℂ) * ((φ (z + (h : ℂ)) : ℂ) + (φ (z - (h : ℂ)) : ℂ)))) =
      (1 / 2 : ℂ) * (𝓕 (fun z => (φ (z + (h : ℂ)) : ℂ)) ξ +
        𝓕 (fun z => (φ (z + (-(h : ℂ))) : ℂ)) ξ) := by
    simp_rw [smul_eq_mul, Real.fourier_eq', smul_eq_mul]
    rw [← integral_add h1 (by simpa [sub_eq_add_neg] using h2), ← integral_const_mul]
    congr 1; funext z; simp only [← sub_eq_add_neg]; ring
  rw [hsplit, fourier_translate (fun z => (φ z : ℂ)) (h : ℂ) ξ,
    fourier_translate (fun z => (φ z : ℂ)) (-(h : ℂ)) ξ]
  have hinn : inner ℝ (h : ℂ) ξ = h * ξ.re := by
    rw [Complex.inner]; simp [mul_comm]
  have hinn_neg : inner ℝ (-(h : ℂ)) ξ = -(h * ξ.re) := by
    rw [inner_neg_left, hinn]
  rw [hinn, hinn_neg]
  have hcos : (1 / 2 : ℂ) *
      (Complex.exp (↑(2 * Real.pi * (h * ξ.re)) * Complex.I) +
       Complex.exp (↑(2 * Real.pi * -(h * ξ.re)) * Complex.I)) =
      (Real.cos (2 * Real.pi * h * ξ.re) : ℂ) := by
    rw [Complex.ofReal_cos, Complex.cos]
    have ha : ↑(2 * Real.pi * (h * ξ.re)) * Complex.I =
        ((2 * Real.pi * h * ξ.re : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have hb : ↑(2 * Real.pi * -(h * ξ.re)) * Complex.I =
        -((2 * Real.pi * h * ξ.re : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [ha, hb]; ring
  calc
    (1 / 2 : ℂ) *
        (Complex.exp (↑(2 * Real.pi * (h * ξ.re)) * Complex.I) * 𝓕 (fun z => (φ z : ℂ)) ξ +
         Complex.exp (↑(2 * Real.pi * -(h * ξ.re)) * Complex.I) * 𝓕 (fun z => (φ z : ℂ)) ξ)
        = ((1 / 2 : ℂ) * (Complex.exp (↑(2 * Real.pi * (h * ξ.re)) * Complex.I) +
            Complex.exp (↑(2 * Real.pi * -(h * ξ.re)) * Complex.I))) *
          𝓕 (fun z => (φ z : ℂ)) ξ := by ring
    _ = (Real.cos (2 * Real.pi * h * ξ.re) : ℂ) * 𝓕 (fun z => (φ z : ℂ)) ξ := by rw [hcos]

private lemma fourier_avgY (h : ℝ) {φ : ℂ → ℝ} (hφ : Integrable (fun z => (φ z : ℂ))) (ξ : ℂ) :
    𝓕 (fun z : ℂ => (avgY h φ z : ℂ)) ξ =
      (Real.cos (2 * Real.pi * h * ξ.im) : ℂ) * 𝓕 (fun z => (φ z : ℂ)) ξ := by
  have hfun : (fun z : ℂ => (avgY h φ z : ℂ)) =
      fun z => (1 / 2 : ℂ) *
        ((φ (z + (h : ℂ) * Complex.I) : ℂ) + (φ (z - (h : ℂ) * Complex.I) : ℂ)) := by
    funext z; unfold avgY; push_cast; ring
  rw [hfun, Real.fourier_eq']
  have h1 : Integrable (fun z : ℂ => Complex.exp (↑(-2 * Real.pi * inner ℝ z ξ) * Complex.I) *
      (φ (z + (h : ℂ) * Complex.I) : ℂ)) := by
    refine (hφ.comp_add_right ((h : ℂ) * Complex.I)).norm.mono' ?_ ?_
    · exact ((Continuous.measurable (by fun_prop)).aestronglyMeasurable).mul
        (hφ.comp_add_right ((h : ℂ) * Complex.I)).aestronglyMeasurable
    · filter_upwards with z
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have h2 : Integrable (fun z : ℂ => Complex.exp (↑(-2 * Real.pi * inner ℝ z ξ) * Complex.I) *
      (φ (z + -((h : ℂ) * Complex.I)) : ℂ)) := by
    refine (hφ.comp_add_right (-((h : ℂ) * Complex.I))).norm.mono' ?_ ?_
    · exact ((Continuous.measurable (by fun_prop)).aestronglyMeasurable).mul
        (hφ.comp_add_right (-((h : ℂ) * Complex.I))).aestronglyMeasurable
    · filter_upwards with z
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hsplit :
      (∫ z : ℂ, Complex.exp (↑(-2 * Real.pi * inner ℝ z ξ) * Complex.I) •
        ((1 / 2 : ℂ) *
          ((φ (z + (h : ℂ) * Complex.I) : ℂ) + (φ (z - (h : ℂ) * Complex.I) : ℂ)))) =
      (1 / 2 : ℂ) * (𝓕 (fun z => (φ (z + (h : ℂ) * Complex.I) : ℂ)) ξ +
        𝓕 (fun z => (φ (z + -((h : ℂ) * Complex.I)) : ℂ)) ξ) := by
    simp_rw [smul_eq_mul, Real.fourier_eq', smul_eq_mul]
    rw [← integral_add h1 h2, ← integral_const_mul]
    congr 1; funext z; simp only [← sub_eq_add_neg]; ring
  rw [hsplit, fourier_translate (fun z => (φ z : ℂ)) ((h : ℂ) * Complex.I) ξ,
    fourier_translate (fun z => (φ z : ℂ)) (-((h : ℂ) * Complex.I)) ξ]
  have hinn : inner ℝ ((h : ℂ) * Complex.I) ξ = h * ξ.im := by
    rw [Complex.inner]; simp [mul_comm]
  have hinn_neg : inner ℝ (-((h : ℂ) * Complex.I)) ξ = -(h * ξ.im) := by
    rw [inner_neg_left, hinn]
  rw [hinn, hinn_neg]
  have hcos : (1 / 2 : ℂ) *
      (Complex.exp (↑(2 * Real.pi * (h * ξ.im)) * Complex.I) +
       Complex.exp (↑(2 * Real.pi * -(h * ξ.im)) * Complex.I)) =
      (Real.cos (2 * Real.pi * h * ξ.im) : ℂ) := by
    rw [Complex.ofReal_cos, Complex.cos]
    have ha : ↑(2 * Real.pi * (h * ξ.im)) * Complex.I =
        ((2 * Real.pi * h * ξ.im : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have hb : ↑(2 * Real.pi * -(h * ξ.im)) * Complex.I =
        -((2 * Real.pi * h * ξ.im : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [ha, hb]; ring
  calc
    (1 / 2 : ℂ) *
        (Complex.exp (↑(2 * Real.pi * (h * ξ.im)) * Complex.I) * 𝓕 (fun z => (φ z : ℂ)) ξ +
         Complex.exp (↑(2 * Real.pi * -(h * ξ.im)) * Complex.I) * 𝓕 (fun z => (φ z : ℂ)) ξ)
        = ((1 / 2 : ℂ) * (Complex.exp (↑(2 * Real.pi * (h * ξ.im)) * Complex.I) +
            Complex.exp (↑(2 * Real.pi * -(h * ξ.im)) * Complex.I))) *
          𝓕 (fun z => (φ z : ℂ)) ξ := by ring
    _ = (Real.cos (2 * Real.pi * h * ξ.im) : ℂ) * 𝓕 (fun z => (φ z : ℂ)) ξ := by rw [hcos]

private lemma fourier_diffX (h : ℝ) {φ : ℂ → ℝ} (hφ : Integrable (fun z => (φ z : ℂ))) (ξ : ℂ) :
    𝓕 (fun z : ℂ => (diffX h φ z : ℂ)) ξ =
      (Complex.I * (Real.sin (2 * Real.pi * h * ξ.re) : ℂ)) * 𝓕 (fun z => (φ z : ℂ)) ξ := by
  have hfun : (fun z : ℂ => (diffX h φ z : ℂ)) =
      fun z => (1 / 2 : ℂ) * ((φ (z + (h : ℂ)) : ℂ) - (φ (z - (h : ℂ)) : ℂ)) := by
    funext z; unfold diffX; push_cast; ring
  rw [hfun, Real.fourier_eq']
  have h1 : Integrable (fun z : ℂ => Complex.exp (↑(-2 * Real.pi * inner ℝ z ξ) * Complex.I) *
      (φ (z + (h : ℂ)) : ℂ)) := by
    refine (hφ.comp_add_right (h : ℂ)).norm.mono' ?_ ?_
    · exact ((Continuous.measurable (by fun_prop)).aestronglyMeasurable).mul
        (hφ.comp_add_right (h : ℂ)).aestronglyMeasurable
    · filter_upwards with z
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have h2 : Integrable (fun z : ℂ => Complex.exp (↑(-2 * Real.pi * inner ℝ z ξ) * Complex.I) *
      (φ (z + -(h : ℂ)) : ℂ)) := by
    refine (hφ.comp_add_right (-(h : ℂ))).norm.mono' ?_ ?_
    · exact ((Continuous.measurable (by fun_prop)).aestronglyMeasurable).mul
        (hφ.comp_add_right (-(h : ℂ))).aestronglyMeasurable
    · filter_upwards with z
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hsplit :
      (∫ z : ℂ, Complex.exp (↑(-2 * Real.pi * inner ℝ z ξ) * Complex.I) •
        ((1 / 2 : ℂ) * ((φ (z + (h : ℂ)) : ℂ) - (φ (z - (h : ℂ)) : ℂ)))) =
      (1 / 2 : ℂ) * (𝓕 (fun z => (φ (z + (h : ℂ)) : ℂ)) ξ -
        𝓕 (fun z => (φ (z + (-(h : ℂ))) : ℂ)) ξ) := by
    simp_rw [smul_eq_mul, Real.fourier_eq', smul_eq_mul]
    rw [← integral_sub h1 h2, ← integral_const_mul]
    congr 1; funext z; simp only [← sub_eq_add_neg]; ring
  rw [hsplit, fourier_translate (fun z => (φ z : ℂ)) (h : ℂ) ξ,
    fourier_translate (fun z => (φ z : ℂ)) (-(h : ℂ)) ξ]
  have hinn : inner ℝ (h : ℂ) ξ = h * ξ.re := by
    rw [Complex.inner]; simp [mul_comm]
  have hinn_neg : inner ℝ (-(h : ℂ)) ξ = -(h * ξ.re) := by
    rw [inner_neg_left, hinn]
  rw [hinn, hinn_neg]
  have hsin : (1 / 2 : ℂ) *
      (Complex.exp (↑(2 * Real.pi * (h * ξ.re)) * Complex.I) -
       Complex.exp (↑(2 * Real.pi * -(h * ξ.re)) * Complex.I)) =
      Complex.I * (Real.sin (2 * Real.pi * h * ξ.re) : ℂ) := by
    have ha : Complex.exp (↑(2 * Real.pi * (h * ξ.re)) * Complex.I) =
        (Real.cos (2 * Real.pi * h * ξ.re) : ℂ) +
        (Real.sin (2 * Real.pi * h * ξ.re) : ℂ) * Complex.I := by
      have : ↑(2 * Real.pi * (h * ξ.re)) * Complex.I =
          ((2 * Real.pi * h * ξ.re : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hb : Complex.exp (↑(2 * Real.pi * -(h * ξ.re)) * Complex.I) =
        (Real.cos (2 * Real.pi * h * ξ.re) : ℂ) -
        (Real.sin (2 * Real.pi * h * ξ.re) : ℂ) * Complex.I := by
      have : ↑(2 * Real.pi * -(h * ξ.re)) * Complex.I =
          ((-(2 * Real.pi * h * ξ.re) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
      ring
    rw [ha, hb]
    ring
  calc
    (1 / 2 : ℂ) *
        (Complex.exp (↑(2 * Real.pi * (h * ξ.re)) * Complex.I) * 𝓕 (fun z => (φ z : ℂ)) ξ -
         Complex.exp (↑(2 * Real.pi * -(h * ξ.re)) * Complex.I) * 𝓕 (fun z => (φ z : ℂ)) ξ)
        = ((1 / 2 : ℂ) * (Complex.exp (↑(2 * Real.pi * (h * ξ.re)) * Complex.I) -
            Complex.exp (↑(2 * Real.pi * -(h * ξ.re)) * Complex.I))) *
          𝓕 (fun z => (φ z : ℂ)) ξ := by ring
    _ = (Complex.I * (Real.sin (2 * Real.pi * h * ξ.re) : ℂ)) * 𝓕 (fun z => (φ z : ℂ)) ξ := by
          rw [hsin]

private lemma fourier_diffY (h : ℝ) {φ : ℂ → ℝ} (hφ : Integrable (fun z => (φ z : ℂ))) (ξ : ℂ) :
    𝓕 (fun z : ℂ => (diffY h φ z : ℂ)) ξ =
      (Complex.I * (Real.sin (2 * Real.pi * h * ξ.im) : ℂ)) * 𝓕 (fun z => (φ z : ℂ)) ξ := by
  have hfun : (fun z : ℂ => (diffY h φ z : ℂ)) =
      fun z => (1 / 2 : ℂ) *
        ((φ (z + (h : ℂ) * Complex.I) : ℂ) - (φ (z - (h : ℂ) * Complex.I) : ℂ)) := by
    funext z; unfold diffY; push_cast; ring
  rw [hfun, Real.fourier_eq']
  have h1 : Integrable (fun z : ℂ => Complex.exp (↑(-2 * Real.pi * inner ℝ z ξ) * Complex.I) *
      (φ (z + (h : ℂ) * Complex.I) : ℂ)) := by
    refine (hφ.comp_add_right ((h : ℂ) * Complex.I)).norm.mono' ?_ ?_
    · exact ((Continuous.measurable (by fun_prop)).aestronglyMeasurable).mul
        (hφ.comp_add_right ((h : ℂ) * Complex.I)).aestronglyMeasurable
    · filter_upwards with z
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have h2 : Integrable (fun z : ℂ => Complex.exp (↑(-2 * Real.pi * inner ℝ z ξ) * Complex.I) *
      (φ (z + -((h : ℂ) * Complex.I)) : ℂ)) := by
    refine (hφ.comp_add_right (-((h : ℂ) * Complex.I))).norm.mono' ?_ ?_
    · exact ((Continuous.measurable (by fun_prop)).aestronglyMeasurable).mul
        (hφ.comp_add_right (-((h : ℂ) * Complex.I))).aestronglyMeasurable
    · filter_upwards with z
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hsplit :
      (∫ z : ℂ, Complex.exp (↑(-2 * Real.pi * inner ℝ z ξ) * Complex.I) •
        ((1 / 2 : ℂ) *
          ((φ (z + (h : ℂ) * Complex.I) : ℂ) - (φ (z - (h : ℂ) * Complex.I) : ℂ)))) =
      (1 / 2 : ℂ) * (𝓕 (fun z => (φ (z + (h : ℂ) * Complex.I) : ℂ)) ξ -
        𝓕 (fun z => (φ (z + -((h : ℂ) * Complex.I)) : ℂ)) ξ) := by
    simp_rw [smul_eq_mul, Real.fourier_eq', smul_eq_mul]
    rw [← integral_sub h1 h2, ← integral_const_mul]
    congr 1; funext z; simp only [← sub_eq_add_neg]; ring
  rw [hsplit, fourier_translate (fun z => (φ z : ℂ)) ((h : ℂ) * Complex.I) ξ,
    fourier_translate (fun z => (φ z : ℂ)) (-((h : ℂ) * Complex.I)) ξ]
  have hinn : inner ℝ ((h : ℂ) * Complex.I) ξ = h * ξ.im := by
    rw [Complex.inner]; simp [mul_comm]
  have hinn_neg : inner ℝ (-((h : ℂ) * Complex.I)) ξ = -(h * ξ.im) := by
    rw [inner_neg_left, hinn]
  rw [hinn, hinn_neg]
  have hsin : (1 / 2 : ℂ) *
      (Complex.exp (↑(2 * Real.pi * (h * ξ.im)) * Complex.I) -
       Complex.exp (↑(2 * Real.pi * -(h * ξ.im)) * Complex.I)) =
      Complex.I * (Real.sin (2 * Real.pi * h * ξ.im) : ℂ) := by
    have ha : Complex.exp (↑(2 * Real.pi * (h * ξ.im)) * Complex.I) =
        (Real.cos (2 * Real.pi * h * ξ.im) : ℂ) +
        (Real.sin (2 * Real.pi * h * ξ.im) : ℂ) * Complex.I := by
      have : ↑(2 * Real.pi * (h * ξ.im)) * Complex.I =
          ((2 * Real.pi * h * ξ.im : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hb : Complex.exp (↑(2 * Real.pi * -(h * ξ.im)) * Complex.I) =
        (Real.cos (2 * Real.pi * h * ξ.im) : ℂ) -
        (Real.sin (2 * Real.pi * h * ξ.im) : ℂ) * Complex.I := by
      have : ↑(2 * Real.pi * -(h * ξ.im)) * Complex.I =
          ((-(2 * Real.pi * h * ξ.im) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
      ring
    rw [ha, hb]
    ring
  calc
    (1 / 2 : ℂ) *
        (Complex.exp (↑(2 * Real.pi * (h * ξ.im)) * Complex.I) * 𝓕 (fun z => (φ z : ℂ)) ξ -
         Complex.exp (↑(2 * Real.pi * -(h * ξ.im)) * Complex.I) * 𝓕 (fun z => (φ z : ℂ)) ξ)
        = ((1 / 2 : ℂ) * (Complex.exp (↑(2 * Real.pi * (h * ξ.im)) * Complex.I) -
            Complex.exp (↑(2 * Real.pi * -(h * ξ.im)) * Complex.I))) *
          𝓕 (fun z => (φ z : ℂ)) ξ := by ring
    _ = (Complex.I * (Real.sin (2 * Real.pi * h * ξ.im) : ℂ)) * 𝓕 (fun z => (φ z : ℂ)) ξ := by
          rw [hsin]

private lemma integrable_backRec (h : ℝ) (r : ℕ) {φ : ℂ → ℝ}
    (hφ : Integrable (fun z => (φ z : ℂ))) :
    Integrable (fun z => (backRec h r φ z : ℂ)) := by
  induction r with
  | zero => exact hφ
  | succ r ih =>
    unfold backRec
    split_ifs
    · have h1 : (fun z => (avgY h (backRec h r φ) z : ℂ)) =
          fun z => (1 / 2 : ℂ) *
            ((backRec h r φ (z + (h : ℂ) * Complex.I) : ℂ) +
             (backRec h r φ (z + -((h : ℂ) * Complex.I)) : ℂ)) := by
        funext z; unfold avgY; push_cast; simp [sub_eq_add_neg]; ring
      rw [h1]
      exact ((ih.comp_add_right _).add (ih.comp_add_right _)).const_mul _
    · have h1 : (fun z => (avgX h (backRec h r φ) z : ℂ)) =
          fun z => (1 / 2 : ℂ) *
            ((backRec h r φ (z + (h : ℂ)) : ℂ) + (backRec h r φ (z + -(h : ℂ)) : ℂ)) := by
        funext z; unfold avgX; push_cast; simp [sub_eq_add_neg]; ring
      rw [h1]
      exact ((ih.comp_add_right _).add (ih.comp_add_right _)).const_mul _

private lemma fourier_backRec_even_odd (h : ℝ) {φ : ℂ → ℝ}
    (hφ : Integrable (fun z => (φ z : ℂ))) (ξ : ℂ) :
    ∀ j : ℕ,
      𝓕 (fun z => (backRec h (2 * j) φ z : ℂ)) ξ =
        ((Real.cos (2 * Real.pi * h * ξ.re) * Real.cos (2 * Real.pi * h * ξ.im) : ℝ) : ℂ) ^ j *
          𝓕 (fun z => (φ z : ℂ)) ξ ∧
      𝓕 (fun z => (backRec h (2 * j + 1) φ z : ℂ)) ξ =
        (Real.cos (2 * Real.pi * h * ξ.im) : ℂ) *
          ((Real.cos (2 * Real.pi * h * ξ.re) * Real.cos (2 * Real.pi * h * ξ.im) : ℝ) : ℂ) ^ j *
          𝓕 (fun z => (φ z : ℂ)) ξ := by
  intro j
  induction j with
  | zero =>
    constructor
    · simp [backRec]
    · have h0 : backRec h 1 φ = avgY h φ := by simp [backRec]
      rw [h0, fourier_avgY h hφ ξ]
      simp
  | succ j ih =>
    have hev : backRec h (2 * (j + 1)) φ = avgX h (backRec h (2 * j + 1) φ) := by
      have hne : ¬ Even (2 * j + 1) := by rw [Nat.even_iff]; omega
      have hidx : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
      rw [hidx, backRec]
      simp [hne]
    have h2 : 𝓕 (fun z => (backRec h (2 * (j + 1)) φ z : ℂ)) ξ =
        ((Real.cos (2 * Real.pi * h * ξ.re) * Real.cos (2 * Real.pi * h * ξ.im) : ℝ) : ℂ) ^
          (j + 1) * 𝓕 (fun z => (φ z : ℂ)) ξ := by
      rw [hev, fourier_avgX h (integrable_backRec h (2 * j + 1) hφ) ξ, ih.2]
      push_cast; ring
    have hodd : backRec h (2 * (j + 1) + 1) φ = avgY h (backRec h (2 * (j + 1)) φ) := by
      have he : Even (2 * (j + 1)) := even_two_mul (j + 1)
      simp [backRec, he]
    refine ⟨h2, ?_⟩
    rw [hodd, fourier_avgY h (integrable_backRec h (2 * (j + 1)) hφ) ξ, h2]
    ring

/- Discrete Fourier multiplier arising from the `2N`-step alternating-axis martingale transform. -/
private noncomputable def discMult (h : ℝ) (N : ℕ) (ξ : ℂ) : ℝ :=
  ∑ j ∈ Finset.range N,
    ((Real.sin (2 * Real.pi * h * ξ.re)) ^ 2 * (Real.cos (2 * Real.pi * h * ξ.im)) ^ 2 -
      (Real.sin (2 * Real.pi * h * ξ.im)) ^ 2) *
    ((Real.cos (2 * Real.pi * h * ξ.re)) ^ 2 * (Real.cos (2 * Real.pi * h * ξ.im)) ^ 2) ^ j

private lemma abs_discMult_le_one (h : ℝ) (N : ℕ) (ξ : ℂ) : |discMult h N ξ| ≤ 1 := by
  let sx := (Real.sin (2 * Real.pi * h * ξ.re)) ^ 2
  let sy := (Real.sin (2 * Real.pi * h * ξ.im)) ^ 2
  let cx := (Real.cos (2 * Real.pi * h * ξ.re)) ^ 2
  let cy := (Real.cos (2 * Real.pi * h * ξ.im)) ^ 2
  have hsx0 : 0 ≤ sx := sq_nonneg _
  have hsy0 : 0 ≤ sy := sq_nonneg _
  have hcx0 : 0 ≤ cx := sq_nonneg _
  have hcy0 : 0 ≤ cy := sq_nonneg _
  have hpx : sx + cx = 1 := Real.sin_sq_add_cos_sq _
  have hpy : sy + cy = 1 := Real.sin_sq_add_cos_sq _
  have hr_nn : 0 ≤ cx * cy := mul_nonneg hcx0 hcy0
  have hr_le : cx * cy ≤ 1 := by nlinarith
  have h1r : 1 - cx * cy = sx * cy + sy := by nlinarith
  have hnum_le : |sx * cy - sy| ≤ 1 - cx * cy := by
    rw [h1r, abs_le]
    constructor <;> nlinarith
  unfold discMult
  change |∑ j ∈ Finset.range N, (sx * cy - sy) * (cx * cy) ^ j| ≤ 1
  rw [← Finset.mul_sum, abs_mul]
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.range N, (cx * cy) ^ j :=
    Finset.sum_nonneg fun j _ => pow_nonneg hr_nn j
  rw [abs_of_nonneg hsum_nn]
  have hgeom : (1 - cx * cy) * ∑ j ∈ Finset.range N, (cx * cy) ^ j = 1 - (cx * cy) ^ N := by
    have hg := geom_sum_mul (cx * cy) N
    linarith
  calc
    |sx * cy - sy| * ∑ j ∈ Finset.range N, (cx * cy) ^ j
        ≤ (1 - cx * cy) * ∑ j ∈ Finset.range N, (cx * cy) ^ j :=
          mul_le_mul_of_nonneg_right hnum_le hsum_nn
    _ = 1 - (cx * cy) ^ N := hgeom
    _ ≤ 1 := by linarith [pow_nonneg hr_nn N]

private lemma tendsto_discMult_re {ξ : ℂ} (hξ : ξ ≠ 0) :
    Tendsto (fun n : ℕ => discMult (1 / ((n : ℝ) + 1)) ((n + 1) ^ 3) ξ)
      atTop (𝓝 (beurlingMult ξ).re) := by
  have hξ2 : 0 < ξ.re ^ 2 + ξ.im ^ 2 := by
    have hnorm : 0 < ‖ξ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hξ)
    have hsq : ‖ξ‖ ^ 2 = ξ.re ^ 2 + ξ.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    linarith
  have hre_eq : (beurlingMult ξ).re = (ξ.re ^ 2 - ξ.im ^ 2) / (ξ.re ^ 2 + ξ.im ^ 2) := by
    unfold beurlingMult
    rw [Complex.div_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
    ring
  rw [hre_eq]
  let h : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  let N : ℕ → ℕ := fun n => (n + 1) ^ 3
  let ax : ℕ → ℝ := fun n => 2 * Real.pi * h n * ξ.re
  let ay : ℕ → ℝ := fun n => 2 * Real.pi * h n * ξ.im
  have hh_pos : ∀ n, 0 < h n := fun n => by positivity
  have hh_zero : Tendsto h atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hax_zero : Tendsto ax atTop (𝓝 0) := by
    simpa [ax] using (hh_zero.const_mul (2 * Real.pi)).mul_const ξ.re
  have hay_zero : Tendsto ay atTop (𝓝 0) := by
    simpa [ay] using (hh_zero.const_mul (2 * Real.pi)).mul_const ξ.im
  have hsin_div : ∀ c : ℝ,
      Tendsto (fun n : ℕ => Real.sin (2 * Real.pi * h n * c) / (2 * Real.pi * h n))
        atTop (𝓝 c) := by
    intro c
    by_cases hc : c = 0
    · simp [hc]
    · have ht0 : Tendsto (fun n : ℕ => 2 * Real.pi * h n * c) atTop (𝓝 0) := by
        simpa using (hh_zero.const_mul (2 * Real.pi)).mul_const c
      have hne : ∀ n, 2 * Real.pi * h n * c ≠ 0 := fun n => by
        exact mul_ne_zero (mul_ne_zero (by positivity) (hh_pos n).ne') hc
      have hderiv : HasDerivAt Real.sin 1 0 := by simpa using Real.hasDerivAt_sin 0
      have hlim := hderiv.tendsto_slope_zero
      have hcomp : Tendsto
          (fun n : ℕ => (2 * Real.pi * h n * c)⁻¹ * (Real.sin (2 * Real.pi * h n * c) - 0))
          atTop (𝓝 1) := by
        have hcomp0 := hlim.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht0
          (Filter.Eventually.of_forall fun n => hne n))
        refine hcomp0.congr fun n => ?_
        simp [smul_eq_mul]
      have hmul := hcomp.mul_const c
      simp only [sub_zero, one_mul] at hmul
      refine hmul.congr fun n => ?_
      have h1 : 2 * Real.pi * h n ≠ 0 := mul_ne_zero (by positivity) (hh_pos n).ne'
      field_simp [h1, hc]
  have hcx_one : Tendsto (fun n => (Real.cos (ax n)) ^ 2) atTop (𝓝 1) := by
    simpa using ((Real.continuous_cos.tendsto 0).comp hax_zero).pow 2
  have hcy_one : Tendsto (fun n => (Real.cos (ay n)) ^ 2) atTop (𝓝 1) := by
    simpa using ((Real.continuous_cos.tendsto 0).comp hay_zero).pow 2
  have hsx_lim : Tendsto (fun n => (Real.sin (ax n) / (2 * Real.pi * h n)) ^ 2)
      atTop (𝓝 (ξ.re ^ 2)) := (hsin_div ξ.re).pow 2
  have hsy_lim : Tendsto (fun n => (Real.sin (ay n) / (2 * Real.pi * h n)) ^ 2)
      atTop (𝓝 (ξ.im ^ 2)) := (hsin_div ξ.im).pow 2
  have hnum_lim : Tendsto
      (fun n => (Real.sin (ax n) / (2 * Real.pi * h n)) ^ 2 * (Real.cos (ay n)) ^ 2 -
        (Real.sin (ay n) / (2 * Real.pi * h n)) ^ 2)
      atTop (𝓝 (ξ.re ^ 2 - ξ.im ^ 2)) := by
    simpa using (hsx_lim.mul hcy_one).sub hsy_lim
  have hden_lim : Tendsto
      (fun n => (Real.sin (ax n) / (2 * Real.pi * h n)) ^ 2 * (Real.cos (ay n)) ^ 2 +
        (Real.sin (ay n) / (2 * Real.pi * h n)) ^ 2)
      atTop (𝓝 (ξ.re ^ 2 + ξ.im ^ 2)) := by
    simpa using (hsx_lim.mul hcy_one).add hsy_lim
  have hratio_lim : Tendsto
      (fun n =>
        ((Real.sin (ax n) / (2 * Real.pi * h n)) ^ 2 * (Real.cos (ay n)) ^ 2 -
          (Real.sin (ay n) / (2 * Real.pi * h n)) ^ 2) /
        ((Real.sin (ax n) / (2 * Real.pi * h n)) ^ 2 * (Real.cos (ay n)) ^ 2 +
          (Real.sin (ay n) / (2 * Real.pi * h n)) ^ 2))
      atTop (𝓝 ((ξ.re ^ 2 - ξ.im ^ 2) / (ξ.re ^ 2 + ξ.im ^ 2))) :=
    hnum_lim.div hden_lim hξ2.ne'
  -- Decay of `(cos² ax * cos² ay)^N → 0`
  have hpow_zero : Tendsto
      (fun n => ((Real.cos (ax n)) ^ 2 * (Real.cos (ay n)) ^ 2) ^ N n) atTop (𝓝 0) := by
    let δ : ℕ → ℝ := fun n =>
      (Real.sin (ax n)) ^ 2 * (Real.cos (ay n)) ^ 2 + (Real.sin (ay n)) ^ 2
    have h1_sub : ∀ n, (Real.cos (ax n)) ^ 2 * (Real.cos (ay n)) ^ 2 = 1 - δ n := fun n => by
      have hx := Real.sin_sq_add_cos_sq (ax n)
      have hy := Real.sin_sq_add_cos_sq (ay n)
      dsimp only [δ]; nlinarith
    have hden_ev : ∀ᶠ n : ℕ in atTop,
        (ξ.re ^ 2 + ξ.im ^ 2) / 2 ≤
        (Real.sin (ax n) / (2 * Real.pi * h n)) ^ 2 * (Real.cos (ay n)) ^ 2 +
          (Real.sin (ay n) / (2 * Real.pi * h n)) ^ 2 :=
      hden_lim.eventually (Ici_mem_nhds (by linarith))
    have hexp_lim : Tendsto
        (fun n : ℕ => Real.exp (-((2 * Real.pi) ^ 2 * ((ξ.re ^ 2 + ξ.im ^ 2) / 2) *
          ((n : ℝ) + 1)))) atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      have hc : 0 < (2 * Real.pi) ^ 2 * ((ξ.re ^ 2 + ξ.im ^ 2) / 2) := by positivity
      have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      exact tendsto_neg_atTop_atBot.comp (h1.const_mul_atTop hc)
    refine squeeze_zero' (Filter.Eventually.of_forall fun n => by positivity) ?_ hexp_lim
    filter_upwards [hden_ev] with n hn
    have hδ_ge : (2 * Real.pi) ^ 2 * ((ξ.re ^ 2 + ξ.im ^ 2) / 2) * (h n) ^ 2 ≤ δ n := by
      have h1 : 0 < (2 * Real.pi * h n) ^ 2 := sq_pos_of_pos (by positivity)
      have hmul := mul_le_mul_of_nonneg_left hn h1.le
      have hrhs : (2 * Real.pi * h n) ^ 2 *
          ((Real.sin (ax n) / (2 * Real.pi * h n)) ^ 2 * (Real.cos (ay n)) ^ 2 +
            (Real.sin (ay n) / (2 * Real.pi * h n)) ^ 2) = δ n := by
        have hne : (2 * Real.pi * h n) ^ 2 ≠ 0 := (sq_pos_of_pos (by positivity)).ne'
        dsimp only [δ]
        rw [mul_add, ← mul_assoc, div_pow, div_pow, mul_div_cancel₀ _ hne, mul_div_cancel₀ _ hne]
      linarith
    have hNh2 : (N n : ℝ) * (h n) ^ 2 = (n : ℝ) + 1 := by
      have hne : (n : ℝ) + 1 ≠ 0 := by positivity
      dsimp only [N, h]
      push_cast
      field_simp [hne]
    have hbase : (Real.cos (ax n)) ^ 2 * (Real.cos (ay n)) ^ 2 ≤ Real.exp (-(δ n)) := by
      rw [h1_sub n]
      linarith [Real.add_one_le_exp (-(δ n))]
    calc
      ((Real.cos (ax n)) ^ 2 * (Real.cos (ay n)) ^ 2) ^ N n
          ≤ (Real.exp (-(δ n))) ^ N n :=
            pow_le_pow_left₀ (by positivity) hbase (N n)
      _ = Real.exp (-(N n : ℝ) * δ n) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-((2 * Real.pi) ^ 2 * ((ξ.re ^ 2 + ξ.im ^ 2) / 2) * ((n : ℝ) + 1))) := by
            refine Real.exp_le_exp.mpr ?_
            have hN_nn : 0 ≤ (N n : ℝ) := Nat.cast_nonneg _
            have hmul := mul_le_mul_of_nonneg_left hδ_ge hN_nn
            have hlhs : (N n : ℝ) * ((2 * Real.pi) ^ 2 * ((ξ.re ^ 2 + ξ.im ^ 2) / 2) *
                (h n) ^ 2) = (2 * Real.pi) ^ 2 * ((ξ.re ^ 2 + ξ.im ^ 2) / 2) * ((n : ℝ) + 1) := by
              calc
                (N n : ℝ) * ((2 * Real.pi) ^ 2 * ((ξ.re ^ 2 + ξ.im ^ 2) / 2) * (h n) ^ 2)
                    = (2 * Real.pi) ^ 2 * ((ξ.re ^ 2 + ξ.im ^ 2) / 2) *
                        ((N n : ℝ) * (h n) ^ 2) := by ring
                _ = _ := by rw [hNh2]
            linarith
  have hprod_lim : Tendsto
      (fun n =>
        (((Real.sin (ax n) / (2 * Real.pi * h n)) ^ 2 * (Real.cos (ay n)) ^ 2 -
          (Real.sin (ay n) / (2 * Real.pi * h n)) ^ 2) /
        ((Real.sin (ax n) / (2 * Real.pi * h n)) ^ 2 * (Real.cos (ay n)) ^ 2 +
          (Real.sin (ay n) / (2 * Real.pi * h n)) ^ 2)) *
        (1 - ((Real.cos (ax n)) ^ 2 * (Real.cos (ay n)) ^ 2) ^ N n))
      atTop (𝓝 ((ξ.re ^ 2 - ξ.im ^ 2) / (ξ.re ^ 2 + ξ.im ^ 2))) := by
    simpa using hratio_lim.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow_zero)
  refine hprod_lim.congr' ?_
  have hden_pos : ∀ᶠ n : ℕ in atTop,
      0 < (Real.sin (ax n) / (2 * Real.pi * h n)) ^ 2 * (Real.cos (ay n)) ^ 2 +
        (Real.sin (ay n) / (2 * Real.pi * h n)) ^ 2 :=
    hden_lim.eventually (lt_mem_nhds hξ2)
  filter_upwards [hden_pos] with n hn
  have hscale : 0 < (2 * Real.pi * h n) ^ 2 := sq_pos_of_pos (by positivity)
  have h1r : 1 - (Real.cos (ax n)) ^ 2 * (Real.cos (ay n)) ^ 2 =
      (Real.sin (ax n)) ^ 2 * (Real.cos (ay n)) ^ 2 + (Real.sin (ay n)) ^ 2 := by
    have hx := Real.sin_sq_add_cos_sq (ax n)
    have hy := Real.sin_sq_add_cos_sq (ay n)
    nlinarith
  have h1r_pos : 0 < 1 - (Real.cos (ax n)) ^ 2 * (Real.cos (ay n)) ^ 2 := by
    rw [h1r]
    have hmul : 0 < (2 * Real.pi * h n) ^ 2 *
        ((Real.sin (ax n) / (2 * Real.pi * h n)) ^ 2 * (Real.cos (ay n)) ^ 2 +
          (Real.sin (ay n) / (2 * Real.pi * h n)) ^ 2) := mul_pos hscale hn
    have heq : (2 * Real.pi * h n) ^ 2 *
        ((Real.sin (ax n) / (2 * Real.pi * h n)) ^ 2 * (Real.cos (ay n)) ^ 2 +
          (Real.sin (ay n) / (2 * Real.pi * h n)) ^ 2) =
        (Real.sin (ax n)) ^ 2 * (Real.cos (ay n)) ^ 2 + (Real.sin (ay n)) ^ 2 := by
      have hne : (2 * Real.pi * h n) ^ 2 ≠ 0 := (sq_pos_of_pos (by positivity)).ne'
      rw [mul_add, ← mul_assoc, div_pow, div_pow, mul_div_cancel₀ _ hne, mul_div_cancel₀ _ hne]
    linarith
  have hgeom : ∑ j ∈ Finset.range (N n),
      ((Real.cos (ax n)) ^ 2 * (Real.cos (ay n)) ^ 2) ^ j =
      (1 - ((Real.cos (ax n)) ^ 2 * (Real.cos (ay n)) ^ 2) ^ N n) /
        (1 - (Real.cos (ax n)) ^ 2 * (Real.cos (ay n)) ^ 2) := by
    have hg := geom_sum_mul ((Real.cos (ax n)) ^ 2 * (Real.cos (ay n)) ^ 2) (N n)
    have hne : (1 - (Real.cos (ax n)) ^ 2 * (Real.cos (ay n)) ^ 2) ≠ 0 := h1r_pos.ne'
    field_simp [hne]
    linarith
  dsimp only [discMult]
  rw [← Finset.mul_sum]
  change _ = ((Real.sin (ax n)) ^ 2 * (Real.cos (ay n)) ^ 2 - (Real.sin (ay n)) ^ 2) *
    ∑ j ∈ Finset.range (N n), ((Real.cos (ax n)) ^ 2 * (Real.cos (ay n)) ^ 2) ^ j
  rw [hgeom, h1r]
  have hne0 : h n ≠ 0 := (hh_pos n).ne'
  have hne1 : 2 * Real.pi * h n ≠ 0 := by positivity
  have hne2 : (Real.sin (ax n)) ^ 2 * (Real.cos (ay n)) ^ 2 + (Real.sin (ay n)) ^ 2 ≠ 0 := by
    rw [← h1r]; exact h1r_pos.ne'
  have hne3 : (Real.sin (ax n) / (2 * Real.pi * h n)) ^ 2 * (Real.cos (ay n)) ^ 2 +
      (Real.sin (ay n) / (2 * Real.pi * h n)) ^ 2 ≠ 0 := hn.ne'
  rw [div_pow, div_pow] at hne3 ⊢
  field_simp [hne0, hne1, hne2, hne3]

/- Fourier pairing bound for the real part `(beurlingMult ξ).re` via Burkholder's inequality. -/
private lemma norm_integral_beurlingMult_re_le {p q : ℝ} (hp : 1 < p) (hpq : p.HolderConjugate q)
    {f g : ℂ → ℝ} (hf_supp : HasCompactSupport f) (hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f)
    (hg_supp : HasCompactSupport g) (hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g) :
    ‖∫ ξ : ℂ, ((beurlingMult ξ).re : ℂ) *
        𝓕 (fun z => (f z : ℂ)) ξ * conj (𝓕 (fun z => (g z : ℂ)) ξ)‖ ≤
    (pstar p - 1) * (∫ z : ℂ, |f z| ^ p) ^ (1 / p) * (∫ z : ℂ, |g z| ^ q) ^ (1 / q) := by
  let fc : ℂ → ℂ := fun z => (f z : ℂ)
  let gc : ℂ → ℂ := fun z => (g z : ℂ)
  have hf_cont : Continuous f := hf_smooth.continuous
  have hg_cont : Continuous g := hg_smooth.continuous
  let hfc_sch : SchwartzMap ℂ ℂ :=
    (hf_supp.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hf_smooth)
  let hgc_sch : SchwartzMap ℂ ℂ :=
    (hg_supp.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hg_smooth)
  have hfc_int : Integrable fc := hfc_sch.integrable (μ := volume)
  have hgc_int : Integrable gc := hgc_sch.integrable (μ := volume)
  have hffc_int : Integrable (𝓕 fc) := by
    let s : SchwartzMap ℂ ℂ := 𝓕 hfc_sch
    have h := s.integrable (μ := volume)
    have heq : (⇑s : ℂ → ℂ) = 𝓕 fc := rfl
    rwa [heq] at h
  have hfgc_int : Integrable (𝓕 gc) := by
    let s : SchwartzMap ℂ ℂ := 𝓕 hgc_sch
    have h := s.integrable (μ := volume)
    have heq : (⇑s : ℂ → ℂ) = 𝓕 gc := rfl
    rwa [heq] at h
  have hfg_bdd : ∃ B : ℝ, ∀ ξ, ‖𝓕 gc ξ‖ ≤ B := by
    refine ⟨∫ z, ‖gc z‖, fun ξ => Real.norm_fourier_le_integral_norm gc ξ⟩
  obtain ⟨Bfg, hBfg⟩ := hfg_bdd
  have hff_fg_int : Integrable (fun ξ : ℂ => ‖𝓕 fc ξ * conj (𝓕 gc ξ)‖) := by
    refine (hffc_int.norm.const_mul (max Bfg 0)).mono' ?_ ?_
    · exact (hffc_int.aestronglyMeasurable.mul
        (Complex.continuous_conj.comp_aestronglyMeasurable hfgc_int.aestronglyMeasurable)).norm
    · filter_upwards with ξ
      rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, RCLike.norm_conj, mul_comm]
      exact mul_le_mul_of_nonneg_right ((hBfg ξ).trans (le_max_left _ _)) (norm_nonneg _)
  -- Common box support and uniform bounds for `f, g`
  obtain ⟨R1, hR1⟩ := hf_supp.isCompact.isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨R2, hR2⟩ := hg_supp.isCompact.isBounded.subset_closedBall (0 : ℂ)
  let S : ℝ := max (max R1 R2) 0 + 1
  have hf_box : ∀ z, z ∉ walkBox S → f z = 0 := by
    intro z hz
    by_contra hne
    have hm : z ∈ tsupport f := subset_tsupport f hne
    have hb : ‖z‖ ≤ R1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hR1 hm
    apply hz
    exact ⟨(Complex.abs_re_le_norm z).trans
        (by linarith [le_max_left R1 R2, le_max_left (max R1 R2) 0]),
      (Complex.abs_im_le_norm z).trans
        (by linarith [le_max_left R1 R2, le_max_left (max R1 R2) 0])⟩
  have hg_box : ∀ z, z ∉ walkBox S → g z = 0 := by
    intro z hz
    by_contra hne
    have hm : z ∈ tsupport g := subset_tsupport g hne
    have hb : ‖z‖ ≤ R2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hR2 hm
    apply hz
    exact ⟨(Complex.abs_re_le_norm z).trans
        (by linarith [le_max_right R1 R2, le_max_left (max R1 R2) 0]),
      (Complex.abs_im_le_norm z).trans
        (by linarith [le_max_right R1 R2, le_max_left (max R1 R2) 0])⟩
  obtain ⟨Bf, hBf⟩ := hf_cont.bounded_above_of_compact_support hf_supp
  obtain ⟨Bg, hBg⟩ := hg_cont.bounded_above_of_compact_support hg_supp
  -- Express each discrete pairing in Fourier space
  have hdisc_fourier : ∀ (h : ℝ) (N : ℕ),
      Complex.ofReal (∑ k ∈ Finset.range N,
        ((∫ z : ℂ, diffX h (backVal h N f (2 * k + 1)) z *
            diffX h (backVal h N g (2 * k + 1)) z) -
         (∫ z : ℂ, diffY h (backVal h N f (2 * k + 2)) z *
            diffY h (backVal h N g (2 * k + 2)) z))) =
      ∫ ξ : ℂ, (discMult h N ξ : ℂ) * 𝓕 fc ξ * conj (𝓕 gc ξ) := by
    intro h N
    have hplanch : ∀ {u v : ℂ → ℝ}, Continuous u → Integrable (fun z => (u z : ℂ)) →
        Integrable (𝓕 (fun z => (u z : ℂ))) → Integrable (fun z => (v z : ℂ)) →
        Complex.ofReal (∫ z : ℂ, u z * v z) =
          ∫ ξ : ℂ, 𝓕 (fun z => (u z : ℂ)) ξ * conj (𝓕 (fun z => (v z : ℂ)) ξ) := by
      intro u v hu_cont hu_int hfu_int hv_int
      have hcast : Complex.ofReal (∫ z : ℂ, u z * v z) =
          ∫ z : ℂ, (u z : ℂ) * conj (v z : ℂ) := by
        change RCLike.ofReal (∫ z : ℂ, u z * v z) = _
        rw [← integral_ofReal]
        congr 1; funext z; simp
      rw [hcast]
      have hinv := (Complex.continuous_ofReal.comp hu_cont).fourierInv_fourier_eq hu_int hfu_int
      have h1 : (∫ z : ℂ, (u z : ℂ) * conj (v z : ℂ)) =
          ∫ z : ℂ, (𝓕⁻ (fun ξ => (1 : ℂ) * 𝓕 (fun z => (u z : ℂ)) ξ) z) * conj (v z : ℂ) := by
        congr 1; funext z
        have hz : 𝓕⁻ (fun ξ => (1 : ℂ) * 𝓕 (fun z => (u z : ℂ)) ξ) z = (u z : ℂ) := by
          simp only [one_mul]; exact congrFun hinv z
        rw [hz]
      rw [h1, integral_fourierInv_mul_conj (C := 1) measurable_const (fun _ => by simp)
        hfu_int hv_int]
      simp
    have hterm : ∀ k ∈ Finset.range N,
        Complex.ofReal
          ((∫ z : ℂ, diffX h (backVal h N f (2 * k + 1)) z *
              diffX h (backVal h N g (2 * k + 1)) z) -
           (∫ z : ℂ, diffY h (backVal h N f (2 * k + 2)) z *
              diffY h (backVal h N g (2 * k + 2)) z)) =
        ∫ ξ : ℂ,
          ((((Real.sin (2 * Real.pi * h * ξ.re)) ^ 2 * (Real.cos (2 * Real.pi * h * ξ.im)) ^ 2 -
              (Real.sin (2 * Real.pi * h * ξ.im)) ^ 2) *
            ((Real.cos (2 * Real.pi * h * ξ.re)) ^ 2 *
              (Real.cos (2 * Real.pi * h * ξ.im)) ^ 2) ^ (N - 1 - k) : ℝ) : ℂ) *
            𝓕 fc ξ * conj (𝓕 gc ξ) := by
      intro k hk
      have hk_lt : k < N := Finset.mem_range.mp hk
      let j : ℕ := N - 1 - k
      have hsub1 : 2 * N - (2 * k + 1) = 2 * j + 1 := by omega
      have hsub2 : 2 * N - (2 * k + 2) = 2 * j := by omega
      have hint_u1 : Integrable (fun z => (backVal h N f (2 * k + 1) z : ℂ)) :=
        integrable_backRec h _ hfc_int
      have hint_v1 : Integrable (fun z => (backVal h N g (2 * k + 1) z : ℂ)) :=
        integrable_backRec h _ hgc_int
      have hint_u2 : Integrable (fun z => (backVal h N f (2 * k + 2) z : ℂ)) :=
        integrable_backRec h _ hfc_int
      have hint_v2 : Integrable (fun z => (backVal h N g (2 * k + 2) z : ℂ)) :=
        integrable_backRec h _ hgc_int
      have hint_du1 : Integrable (fun z => (diffX h (backVal h N f (2 * k + 1)) z : ℂ)) := by
        have h1 : (fun z => (diffX h (backVal h N f (2 * k + 1)) z : ℂ)) =
            fun z => (1 / 2 : ℂ) * ((backVal h N f (2 * k + 1) (z + (h : ℂ)) : ℂ) -
              (backVal h N f (2 * k + 1) (z + -(h : ℂ)) : ℂ)) := by
          funext z; unfold diffX; push_cast; simp [sub_eq_add_neg]; ring
        rw [h1]; exact ((hint_u1.comp_add_right _).sub (hint_u1.comp_add_right _)).const_mul _
      have hint_dv1 : Integrable (fun z => (diffX h (backVal h N g (2 * k + 1)) z : ℂ)) := by
        have h1 : (fun z => (diffX h (backVal h N g (2 * k + 1)) z : ℂ)) =
            fun z => (1 / 2 : ℂ) * ((backVal h N g (2 * k + 1) (z + (h : ℂ)) : ℂ) -
              (backVal h N g (2 * k + 1) (z + -(h : ℂ)) : ℂ)) := by
          funext z; unfold diffX; push_cast; simp [sub_eq_add_neg]; ring
        rw [h1]; exact ((hint_v1.comp_add_right _).sub (hint_v1.comp_add_right _)).const_mul _
      have hint_du2 : Integrable (fun z => (diffY h (backVal h N f (2 * k + 2)) z : ℂ)) := by
        have h1 : (fun z => (diffY h (backVal h N f (2 * k + 2)) z : ℂ)) =
            fun z => (1 / 2 : ℂ) * ((backVal h N f (2 * k + 2) (z + (h : ℂ) * Complex.I) : ℂ) -
              (backVal h N f (2 * k + 2) (z + -((h : ℂ) * Complex.I)) : ℂ)) := by
          funext z; unfold diffY; push_cast; simp [sub_eq_add_neg]; ring
        rw [h1]; exact ((hint_u2.comp_add_right _).sub (hint_u2.comp_add_right _)).const_mul _
      have hint_dv2 : Integrable (fun z => (diffY h (backVal h N g (2 * k + 2)) z : ℂ)) := by
        have h1 : (fun z => (diffY h (backVal h N g (2 * k + 2)) z : ℂ)) =
            fun z => (1 / 2 : ℂ) * ((backVal h N g (2 * k + 2) (z + (h : ℂ) * Complex.I) : ℂ) -
              (backVal h N g (2 * k + 2) (z + -((h : ℂ) * Complex.I)) : ℂ)) := by
          funext z; unfold diffY; push_cast; simp [sub_eq_add_neg]; ring
        rw [h1]; exact ((hint_v2.comp_add_right _).sub (hint_v2.comp_add_right _)).const_mul _
      have hfdu1 : ∀ ξ, 𝓕 (fun z => (diffX h (backVal h N f (2 * k + 1)) z : ℂ)) ξ =
          (Complex.I * (Real.sin (2 * Real.pi * h * ξ.re) : ℂ) *
            (Real.cos (2 * Real.pi * h * ξ.im) : ℂ) *
            ((Real.cos (2 * Real.pi * h * ξ.re) *
              Real.cos (2 * Real.pi * h * ξ.im) : ℝ) : ℂ) ^ j) * 𝓕 fc ξ := by
        intro ξ
        rw [fourier_diffX h hint_u1 ξ]
        unfold backVal
        rw [hsub1, (fourier_backRec_even_odd h hfc_int ξ j).2]
        ring
      have hfdv1 : ∀ ξ, 𝓕 (fun z => (diffX h (backVal h N g (2 * k + 1)) z : ℂ)) ξ =
          (Complex.I * (Real.sin (2 * Real.pi * h * ξ.re) : ℂ) *
            (Real.cos (2 * Real.pi * h * ξ.im) : ℂ) *
            ((Real.cos (2 * Real.pi * h * ξ.re) *
              Real.cos (2 * Real.pi * h * ξ.im) : ℝ) : ℂ) ^ j) * 𝓕 gc ξ := by
        intro ξ
        rw [fourier_diffX h hint_v1 ξ]
        unfold backVal
        rw [hsub1, (fourier_backRec_even_odd h hgc_int ξ j).2]
        ring
      have hfdu2 : ∀ ξ, 𝓕 (fun z => (diffY h (backVal h N f (2 * k + 2)) z : ℂ)) ξ =
          (Complex.I * (Real.sin (2 * Real.pi * h * ξ.im) : ℂ) *
            ((Real.cos (2 * Real.pi * h * ξ.re) *
              Real.cos (2 * Real.pi * h * ξ.im) : ℝ) : ℂ) ^ j) * 𝓕 fc ξ := by
        intro ξ
        rw [fourier_diffY h hint_u2 ξ]
        unfold backVal
        rw [hsub2, (fourier_backRec_even_odd h hfc_int ξ j).1]
        ring
      have hfdv2 : ∀ ξ, 𝓕 (fun z => (diffY h (backVal h N g (2 * k + 2)) z : ℂ)) ξ =
          (Complex.I * (Real.sin (2 * Real.pi * h * ξ.im) : ℂ) *
            ((Real.cos (2 * Real.pi * h * ξ.re) *
              Real.cos (2 * Real.pi * h * ξ.im) : ℝ) : ℂ) ^ j) * 𝓕 gc ξ := by
        intro ξ
        rw [fourier_diffY h hint_v2 ξ]
        unfold backVal
        rw [hsub2, (fourier_backRec_even_odd h hgc_int ξ j).1]
        ring
      have htrig_le : ∀ a b : ℝ,
          ‖Complex.I * (Real.sin a : ℂ) * (Real.cos b : ℂ) *
            ((Real.cos a * Real.cos b : ℝ) : ℂ) ^ j‖ ≤ 1 := by
        intro a b
        simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          norm_pow]
        have h1 : |Real.sin a| ≤ 1 := Real.abs_sin_le_one a
        have h2 : |Real.cos b| ≤ 1 := Real.abs_cos_le_one b
        have h3 : |Real.cos a| * |Real.cos b| ≤ 1 := by
          nlinarith [Real.abs_cos_le_one a, abs_nonneg (Real.cos a), abs_nonneg (Real.cos b)]
        calc
          |Real.sin a| * |Real.cos b| * (|Real.cos a| * |Real.cos b|) ^ j
              ≤ 1 * 1 * 1 ^ j := by gcongr
          _ = 1 := by simp
      have htrig_le2 : ∀ a b : ℝ,
          ‖Complex.I * (Real.sin b : ℂ) * ((Real.cos a * Real.cos b : ℝ) : ℂ) ^ j‖ ≤ 1 := by
        intro a b
        simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          norm_pow]
        have h2 : |Real.sin b| ≤ 1 := Real.abs_sin_le_one b
        have h3 : |Real.cos a| * |Real.cos b| ≤ 1 := by
          nlinarith [Real.abs_cos_le_one a, Real.abs_cos_le_one b,
            abs_nonneg (Real.cos a), abs_nonneg (Real.cos b)]
        calc
          |Real.sin b| * (|Real.cos a| * |Real.cos b|) ^ j ≤ 1 * 1 ^ j := by gcongr
          _ = 1 := by simp
      have hffdu1 : Integrable (𝓕 (fun z => (diffX h (backVal h N f (2 * k + 1)) z : ℂ))) := by
        refine hffc_int.norm.mono' ?_ ?_
        · have heq : 𝓕 (fun z => (diffX h (backVal h N f (2 * k + 1)) z : ℂ)) = _ := funext hfdu1
          rw [heq]
          exact (Continuous.aestronglyMeasurable (by fun_prop)).mul hffc_int.aestronglyMeasurable
        · filter_upwards with ξ
          rw [hfdu1 ξ, norm_mul]
          exact mul_le_of_le_one_left (norm_nonneg _) (htrig_le _ _)
      have hffdu2 : Integrable (𝓕 (fun z => (diffY h (backVal h N f (2 * k + 2)) z : ℂ))) := by
        refine hffc_int.norm.mono' ?_ ?_
        · have heq : 𝓕 (fun z => (diffY h (backVal h N f (2 * k + 2)) z : ℂ)) = _ := funext hfdu2
          rw [heq]
          exact (Continuous.aestronglyMeasurable (by fun_prop)).mul hffc_int.aestronglyMeasurable
        · filter_upwards with ξ
          rw [hfdu2 ξ, norm_mul]
          exact mul_le_of_le_one_left (norm_nonneg _) (htrig_le2 _ _)
      have hcont_du1 : Continuous (diffX h (backVal h N f (2 * k + 1))) := by
        have := continuous_backRec h (2 * N - (2 * k + 1)) hf_cont; unfold diffX backVal; fun_prop
      have hcont_du2 : Continuous (diffY h (backVal h N f (2 * k + 2))) := by
        have := continuous_backRec h (2 * N - (2 * k + 2)) hf_cont; unfold diffY backVal; fun_prop
      rw [Complex.ofReal_sub, hplanch hcont_du1 hint_du1 hffdu1 hint_dv1,
        hplanch hcont_du2 hint_du2 hffdu2 hint_dv2]
      have hint_t1 : Integrable (fun ξ : ℂ =>
          𝓕 (fun z => (diffX h (backVal h N f (2 * k + 1)) z : ℂ)) ξ *
            conj (𝓕 (fun z => (diffX h (backVal h N g (2 * k + 1)) z : ℂ)) ξ)) := by
        refine hff_fg_int.mono' ?_ ?_
        · have heq : (fun ξ : ℂ =>
              𝓕 (fun z => (diffX h (backVal h N f (2 * k + 1)) z : ℂ)) ξ *
                conj (𝓕 (fun z => (diffX h (backVal h N g (2 * k + 1)) z : ℂ)) ξ)) =
            fun ξ => (((Real.sin (2 * Real.pi * h * ξ.re)) ^ 2 *
                (Real.cos (2 * Real.pi * h * ξ.im)) ^ 2 *
                ((Real.cos (2 * Real.pi * h * ξ.re)) ^ 2 *
                  (Real.cos (2 * Real.pi * h * ξ.im)) ^ 2) ^ j : ℝ) : ℂ) *
              (𝓕 fc ξ * conj (𝓕 gc ξ)) := by
            funext ξ
            rw [hfdu1 ξ, hfdv1 ξ, map_mul, map_mul, map_mul, map_mul, map_pow,
              Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_ofReal]
            have hI : Complex.I * -Complex.I = 1 := by simp [Complex.I_mul_I]
            have hpow : ∀ a b : ℂ, (a * b) ^ j * (a * b) ^ j = (a ^ 2 * b ^ 2) ^ j := by
              intro a b; rw [← mul_pow]; congr 1; ring
            simp only [Complex.ofReal_mul, Complex.ofReal_pow]
            linear_combination
              (↑(Real.sin (2 * Real.pi * h * ξ.re)) ^ 2 *
                ↑(Real.cos (2 * Real.pi * h * ξ.im)) ^ 2 *
                (↑(Real.cos (2 * Real.pi * h * ξ.re)) * ↑(Real.cos (2 * Real.pi * h * ξ.im))) ^ j *
                (↑(Real.cos (2 * Real.pi * h * ξ.re)) * ↑(Real.cos (2 * Real.pi * h * ξ.im))) ^ j) *
              (𝓕 fc ξ * conj (𝓕 gc ξ)) * hI +
              (↑(Real.sin (2 * Real.pi * h * ξ.re)) ^ 2 *
                ↑(Real.cos (2 * Real.pi * h * ξ.im)) ^ 2) *
              (𝓕 fc ξ * conj (𝓕 gc ξ)) *
              hpow (↑(Real.cos (2 * Real.pi * h * ξ.re))) (↑(Real.cos (2 * Real.pi * h * ξ.im)))
          rw [heq]
          exact (Continuous.aestronglyMeasurable (by fun_prop)).mul
            (hffc_int.aestronglyMeasurable.mul
              (Complex.continuous_conj.comp_aestronglyMeasurable hfgc_int.aestronglyMeasurable))
        · filter_upwards with ξ
          rw [hfdu1 ξ, hfdv1 ξ]
          let c1 : ℂ := Complex.I * ↑(Real.sin (2 * Real.pi * h * ξ.re)) *
            ↑(Real.cos (2 * Real.pi * h * ξ.im)) *
            ↑(Real.cos (2 * Real.pi * h * ξ.re) * Real.cos (2 * Real.pi * h * ξ.im)) ^ j
          have hc1 : ‖c1‖ ≤ 1 := htrig_le _ _
          change ‖(c1 * 𝓕 fc ξ) * conj (c1 * 𝓕 gc ξ)‖ ≤ ‖𝓕 fc ξ * conj (𝓕 gc ξ)‖
          simp only [norm_mul, RCLike.norm_conj]
          calc
            ‖c1‖ * ‖𝓕 fc ξ‖ * (‖c1‖ * ‖𝓕 gc ξ‖)
                ≤ 1 * ‖𝓕 fc ξ‖ * (1 * ‖𝓕 gc ξ‖) := by gcongr
            _ = ‖𝓕 fc ξ‖ * ‖𝓕 gc ξ‖ := by ring
      have hint_t2 : Integrable (fun ξ : ℂ =>
          𝓕 (fun z => (diffY h (backVal h N f (2 * k + 2)) z : ℂ)) ξ *
            conj (𝓕 (fun z => (diffY h (backVal h N g (2 * k + 2)) z : ℂ)) ξ)) := by
        refine hff_fg_int.mono' ?_ ?_
        · have heq : (fun ξ : ℂ =>
              𝓕 (fun z => (diffY h (backVal h N f (2 * k + 2)) z : ℂ)) ξ *
                conj (𝓕 (fun z => (diffY h (backVal h N g (2 * k + 2)) z : ℂ)) ξ)) =
            fun ξ => (((Real.sin (2 * Real.pi * h * ξ.im)) ^ 2 *
                ((Real.cos (2 * Real.pi * h * ξ.re)) ^ 2 *
                  (Real.cos (2 * Real.pi * h * ξ.im)) ^ 2) ^ j : ℝ) : ℂ) *
              (𝓕 fc ξ * conj (𝓕 gc ξ)) := by
            funext ξ
            rw [hfdu2 ξ, hfdv2 ξ, map_mul, map_mul, map_mul, map_pow,
              Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal]
            have hI : Complex.I * -Complex.I = 1 := by simp [Complex.I_mul_I]
            have hpow : ∀ a b : ℂ, (a * b) ^ j * (a * b) ^ j = (a ^ 2 * b ^ 2) ^ j := by
              intro a b; rw [← mul_pow]; congr 1; ring
            simp only [Complex.ofReal_mul, Complex.ofReal_pow]
            linear_combination
              (↑(Real.sin (2 * Real.pi * h * ξ.im)) ^ 2 *
                (↑(Real.cos (2 * Real.pi * h * ξ.re)) * ↑(Real.cos (2 * Real.pi * h * ξ.im))) ^ j *
                (↑(Real.cos (2 * Real.pi * h * ξ.re)) * ↑(Real.cos (2 * Real.pi * h * ξ.im))) ^ j) *
              (𝓕 fc ξ * conj (𝓕 gc ξ)) * hI +
              (↑(Real.sin (2 * Real.pi * h * ξ.im)) ^ 2) * (𝓕 fc ξ * conj (𝓕 gc ξ)) *
              hpow (↑(Real.cos (2 * Real.pi * h * ξ.re))) (↑(Real.cos (2 * Real.pi * h * ξ.im)))
          rw [heq]
          exact (Continuous.aestronglyMeasurable (by fun_prop)).mul
            (hffc_int.aestronglyMeasurable.mul
              (Complex.continuous_conj.comp_aestronglyMeasurable hfgc_int.aestronglyMeasurable))
        · filter_upwards with ξ
          rw [hfdu2 ξ, hfdv2 ξ]
          let c2 : ℂ := Complex.I * ↑(Real.sin (2 * Real.pi * h * ξ.im)) *
            ↑(Real.cos (2 * Real.pi * h * ξ.re) * Real.cos (2 * Real.pi * h * ξ.im)) ^ j
          have hc2 : ‖c2‖ ≤ 1 := htrig_le2 _ _
          change ‖(c2 * 𝓕 fc ξ) * conj (c2 * 𝓕 gc ξ)‖ ≤ ‖𝓕 fc ξ * conj (𝓕 gc ξ)‖
          simp only [norm_mul, RCLike.norm_conj]
          calc
            ‖c2‖ * ‖𝓕 fc ξ‖ * (‖c2‖ * ‖𝓕 gc ξ‖)
                ≤ 1 * ‖𝓕 fc ξ‖ * (1 * ‖𝓕 gc ξ‖) := by gcongr
            _ = ‖𝓕 fc ξ‖ * ‖𝓕 gc ξ‖ := by ring
      rw [← integral_sub hint_t1 hint_t2]
      congr 1
      funext ξ
      rw [hfdu1 ξ, hfdv1 ξ, hfdu2 ξ, hfdv2 ξ]
      simp only [map_mul, map_pow, Complex.conj_I, Complex.conj_ofReal]
      have hI : Complex.I * -Complex.I = 1 := by simp [Complex.I_mul_I]
      simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow]
      have hpow_sq : ∀ a b : ℂ, (a * b) ^ j * (a * b) ^ j = (a ^ 2 * b ^ 2) ^ j := by
        intro a b; rw [← mul_pow]; congr 1; ring
      linear_combination
        (↑(Real.sin (2 * Real.pi * h * ξ.re)) ^ 2 * ↑(Real.cos (2 * Real.pi * h * ξ.im)) ^ 2 *
          (↑(Real.cos (2 * Real.pi * h * ξ.re)) * ↑(Real.cos (2 * Real.pi * h * ξ.im))) ^ j *
          (↑(Real.cos (2 * Real.pi * h * ξ.re)) * ↑(Real.cos (2 * Real.pi * h * ξ.im))) ^ j -
         ↑(Real.sin (2 * Real.pi * h * ξ.im)) ^ 2 *
          (↑(Real.cos (2 * Real.pi * h * ξ.re)) * ↑(Real.cos (2 * Real.pi * h * ξ.im))) ^ j *
          (↑(Real.cos (2 * Real.pi * h * ξ.re)) * ↑(Real.cos (2 * Real.pi * h * ξ.im))) ^ j) *
        (𝓕 fc ξ * conj (𝓕 gc ξ)) * hI +
        (↑(Real.sin (2 * Real.pi * h * ξ.re)) ^ 2 * ↑(Real.cos (2 * Real.pi * h * ξ.im)) ^ 2 -
          ↑(Real.sin (2 * Real.pi * h * ξ.im)) ^ 2) * (𝓕 fc ξ * conj (𝓕 gc ξ)) *
        hpow_sq (↑(Real.cos (2 * Real.pi * h * ξ.re))) (↑(Real.cos (2 * Real.pi * h * ξ.im)))
    rw [Complex.ofReal_sum, Finset.sum_congr rfl hterm]
    rw [← integral_finsetSum]
    · congr 1
      funext ξ
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Complex.ofReal_sum]
      congr 2
      unfold discMult
      rw [← Finset.sum_range_reflect]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjlt : j < N := Finset.mem_range.mp hj
      congr 2
      omega
    · intro k hk
      refine hff_fg_int.mono' ?_ ?_
      · exact ((Continuous.aestronglyMeasurable (by fun_prop)).mul
          hffc_int.aestronglyMeasurable).mul
          (Complex.continuous_conj.comp_aestronglyMeasurable hfgc_int.aestronglyMeasurable)
      · filter_upwards with ξ
        rw [mul_assoc, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hle : |((Real.sin (2 * Real.pi * h * ξ.re)) ^ 2 *
              (Real.cos (2 * Real.pi * h * ξ.im)) ^ 2 -
              (Real.sin (2 * Real.pi * h * ξ.im)) ^ 2) *
            ((Real.cos (2 * Real.pi * h * ξ.re)) ^ 2 *
              (Real.cos (2 * Real.pi * h * ξ.im)) ^ 2) ^ (N - 1 - k)| ≤ 1 := by
          rw [abs_mul]
          have h1 : |(Real.sin (2 * Real.pi * h * ξ.re)) ^ 2 *
              (Real.cos (2 * Real.pi * h * ξ.im)) ^ 2 -
              (Real.sin (2 * Real.pi * h * ξ.im)) ^ 2| ≤ 1 := by
            have hs1 : (Real.sin (2 * Real.pi * h * ξ.re)) ^ 2 ≤ 1 := Real.sin_sq_le_one _
            have hc2 : (Real.cos (2 * Real.pi * h * ξ.im)) ^ 2 ≤ 1 := Real.cos_sq_le_one _
            have hs2 : (Real.sin (2 * Real.pi * h * ξ.im)) ^ 2 ≤ 1 := Real.sin_sq_le_one _
            rw [abs_le]; constructor <;> nlinarith [sq_nonneg (Real.sin (2 * Real.pi * h * ξ.re)),
              sq_nonneg (Real.cos (2 * Real.pi * h * ξ.im)),
              sq_nonneg (Real.sin (2 * Real.pi * h * ξ.im))]
          have h2 : |((Real.cos (2 * Real.pi * h * ξ.re)) ^ 2 *
              (Real.cos (2 * Real.pi * h * ξ.im)) ^ 2) ^ (N - 1 - k)| ≤ 1 := by
            rw [abs_of_nonneg (by positivity)]
            refine pow_le_one₀ (by positivity) ?_
            nlinarith [Real.cos_sq_le_one (2 * Real.pi * h * ξ.re),
              Real.cos_sq_le_one (2 * Real.pi * h * ξ.im),
              sq_nonneg (Real.cos (2 * Real.pi * h * ξ.re)),
              sq_nonneg (Real.cos (2 * Real.pi * h * ξ.im))]
          nlinarith [abs_nonneg ((Real.sin (2 * Real.pi * h * ξ.re)) ^ 2 *
              (Real.cos (2 * Real.pi * h * ξ.im)) ^ 2 -
              (Real.sin (2 * Real.pi * h * ξ.im)) ^ 2),
            abs_nonneg (((Real.cos (2 * Real.pi * h * ξ.re)) ^ 2 *
              (Real.cos (2 * Real.pi * h * ξ.im)) ^ 2) ^ (N - 1 - k))]
        exact mul_le_of_le_one_left (norm_nonneg _) hle
  -- Pass to the limit `h_n = 1/(n+1), N_n = (n+1)^3` via DCT
  have hlim : Tendsto
      (fun n : ℕ => ∫ ξ : ℂ, (discMult (1 / ((n : ℝ) + 1)) ((n + 1) ^ 3) ξ : ℂ) *
        𝓕 fc ξ * conj (𝓕 gc ξ))
      atTop
      (𝓝 (∫ ξ : ℂ, ((beurlingMult ξ).re : ℂ) * 𝓕 fc ξ * conj (𝓕 gc ξ))) := by
    refine tendsto_integral_of_dominated_convergence (fun ξ => ‖𝓕 fc ξ * conj (𝓕 gc ξ)‖)
      ?_ hff_fg_int ?_ ?_
    · intro n
      exact ((Continuous.aestronglyMeasurable (by unfold discMult; fun_prop)).mul
        hffc_int.aestronglyMeasurable).mul
        (Complex.continuous_conj.comp_aestronglyMeasurable hfgc_int.aestronglyMeasurable)
    · intro n
      filter_upwards with ξ
      rw [mul_assoc, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (abs_discMult_le_one _ _ _)
    · have hzero : volume ({(0 : ℂ)} : Set ℂ) = 0 := measure_singleton 0
      filter_upwards [compl_mem_ae_iff.mpr hzero] with ξ (hξ : ξ ≠ 0)
      exact ((Complex.continuous_ofReal.tendsto _).comp (tendsto_discMult_re hξ)).mul_const
        (𝓕 fc ξ) |>.mul_const (conj (𝓕 gc ξ))
  refine le_of_tendsto hlim.norm (Filter.Eventually.of_forall fun n => ?_)
  rw [← hdisc_fourier (1 / ((n : ℝ) + 1)) ((n + 1) ^ 3), Complex.norm_real, Real.norm_eq_abs]
  exact abs_discrete_pairing_le_burkholder hp hpq (by positivity) ((n + 1) ^ 3) hf_cont hg_cont
    (fun z => (hBf z).trans le_rfl) (fun z => (hBg z).trans le_rfl) hf_box hg_box

/- Fourier pairing bound for the imaginary part `(beurlingMult ξ).im` by 45° rotation. -/
private lemma norm_integral_beurlingMult_im_le {p q : ℝ} (hp : 1 < p) (hpq : p.HolderConjugate q)
    {f g : ℂ → ℝ} (hf_supp : HasCompactSupport f) (hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f)
    (hg_supp : HasCompactSupport g) (hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g) :
    ‖∫ ξ : ℂ, ((beurlingMult ξ).im : ℂ) *
        𝓕 (fun z => (f z : ℂ)) ξ * conj (𝓕 (fun z => (g z : ℂ)) ξ)‖ ≤
    (pstar p - 1) * (∫ z : ℂ, |f z| ^ p) ^ (1 / p) * (∫ z : ℂ, |g z| ^ q) ^ (1 / q) := by
  let u : ℂ := (1 + Complex.I) / (Real.sqrt 2 : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    simp only [u, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
    have h1 : ‖(1 : ℂ) + Complex.I‖ = Real.sqrt 2 := by
      rw [Complex.norm_eq_sqrt_sq_add_sq]; norm_num
    rw [h1, div_self (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
  let A : ℂ ≃ₗᵢ[ℝ] ℂ := mulUnitEquiv u hu_norm
  have hu2 : conj u / u = -Complex.I := by
    have hsqrt : (Real.sqrt 2 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    simp only [u, map_div₀, map_add, map_one, Complex.conj_I, Complex.conj_ofReal]
    have h1i : (1 : ℂ) + Complex.I ≠ 0 := by
      intro h; have := congrArg Complex.re h; norm_num at this
    field_simp [hsqrt, h1i]
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination hI
  have hu3 : u / conj u = Complex.I := by
    have h := congrArg Inv.inv hu2
    simp only [inv_div, inv_neg, Complex.inv_I, neg_neg] at h
    exact h
  let f' : ℂ → ℝ := f ∘ A
  let g' : ℂ → ℝ := g ∘ A
  have hf'_supp : HasCompactSupport f' := hf_supp.comp_homeomorph A.toHomeomorph
  have hg'_supp : HasCompactSupport g' := hg_supp.comp_homeomorph A.toHomeomorph
  have hf'_smooth : ContDiff ℝ (⊤ : ℕ∞) f' := hf_smooth.comp A.toContinuousLinearMap.contDiff
  have hg'_smooth : ContDiff ℝ (⊤ : ℕ∞) g' := hg_smooth.comp A.toContinuousLinearMap.contDiff
  have hbound := norm_integral_beurlingMult_re_le hp hpq hf'_supp hf'_smooth hg'_supp hg'_smooth
  have hmp := A.measurePreserving
  have hemb := A.toHomeomorph.measurableEmbedding
  have hfp_eq : (∫ z : ℂ, |f' z| ^ p) = ∫ z : ℂ, |f z| ^ p :=
    hmp.integral_comp hemb (fun z : ℂ => |f z| ^ p)
  have hgq_eq : (∫ z : ℂ, |g' z| ^ q) = ∫ z : ℂ, |g z| ^ q :=
    hmp.integral_comp hemb (fun z : ℂ => |g z| ^ q)
  have hmp' := A.symm.measurePreserving
  have hemb' := A.symm.toHomeomorph.measurableEmbedding
  have hneg_eq :
      (∫ η : ℂ, ((beurlingMult η).re : ℂ) *
        𝓕 (fun z => (f' z : ℂ)) η * conj (𝓕 (fun z => (g' z : ℂ)) η)) =
      -(∫ ξ : ℂ, ((beurlingMult ξ).im : ℂ) *
        𝓕 (fun z => (f z : ℂ)) ξ * conj (𝓕 (fun z => (g z : ℂ)) ξ)) := by
    have h1 := hmp'.integral_comp hemb'
      (fun η : ℂ => ((beurlingMult η).re : ℂ) *
        𝓕 (fun z => (f' z : ℂ)) η * conj (𝓕 (fun z => (g' z : ℂ)) η))
    rw [← h1, ← integral_neg]
    congr 1
    funext ξ
    have hfA : 𝓕 (fun z => (f' z : ℂ)) (A.symm ξ) = 𝓕 (fun z => (f z : ℂ)) ξ := by
      have := Real.fourier_comp_linearIsometry A (fun z => (f z : ℂ)) (A.symm ξ)
      simpa [f', Function.comp_def] using this
    have hgA : 𝓕 (fun z => (g' z : ℂ)) (A.symm ξ) = 𝓕 (fun z => (g z : ℂ)) ξ := by
      have := Real.fourier_comp_linearIsometry A (fun z => (g z : ℂ)) (A.symm ξ)
      simpa [g', Function.comp_def] using this
    have hbm : (beurlingMult (A.symm ξ)).re = -(beurlingMult ξ).im := by
      have hAsymm : A.symm ξ = conj u * ξ := rfl
      rw [hAsymm]
      have hbm' : beurlingMult (conj u * ξ) = Complex.I * beurlingMult ξ := by
        unfold beurlingMult
        rw [map_mul, Complex.conj_conj, mul_div_mul_comm, hu3]
      rw [hbm']
      simp
    rw [hfA, hgA, hbm, Complex.ofReal_neg]
    ring
  rw [hneg_eq, norm_neg, hfp_eq, hgq_eq] at hbound
  exact hbound

/-! ## Section 3: Sharp `L^p` bound on smooth compactly supported functions -/

/- Real-valued `L^p` duality on `ℂ`: if a continuous function `h : ℂ → ℝ` pairs against all
smooth compactly supported functions `g` with bound `A ‖g‖_q`, then `‖h‖_p ≤ A`. -/
private lemma eLpNorm_le_of_forall_integral_mul_le {p q A : ℝ} (hp : 1 < p)
    (hpq : p.HolderConjugate q) (hA : 0 ≤ A) {h : ℂ → ℝ} (hh_cont : Continuous h)
    (hdual : ∀ g : ℂ → ℝ, HasCompactSupport g → ContDiff ℝ (⊤ : ℕ∞) g →
      |∫ z : ℂ, h z * g z| ≤ A * (∫ z : ℂ, |g z| ^ q) ^ (1 / q)) :
    eLpNorm h (ENNReal.ofReal p) volume ≤ ENNReal.ofReal A := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := hpq.symm.pos
  have hq1 : 1 < q := hpq.symm.lt
  have hpq_mul : (p - 1) * q = p := by
    have h1 := hpq.inv_add_inv_eq_one
    have hne_p : p ≠ 0 := hp0.ne'
    have hne_q : q ≠ 0 := hq0.ne'
    field_simp [hne_p, hne_q] at h1
    nlinarith
  -- Step 1: Bound `∫_{closedBall 0 R} |h z|^p ≤ A^p` for every `R > 0`.
  have hball_bound : ∀ R : ℝ, 0 < R →
      (∫ z in Metric.closedBall (0 : ℂ) R, |h z| ^ p) ≤ A ^ p := by
    intro R hR
    let χ : ℂ → ℝ := fun z => max 0 (min 1 (R + 1 - ‖z‖))
    have hχ_cont : Continuous χ := by unfold χ; fun_prop
    have hχ_nn : ∀ z, 0 ≤ χ z := fun z => le_max_left _ _
    have hχ_le1 : ∀ z, χ z ≤ 1 := fun z => max_le (by norm_num) (min_le_left _ _)
    have hχ_one : ∀ z ∈ Metric.closedBall (0 : ℂ) R, χ z = 1 := by
      intro z hz
      have hn : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      have h1 : 1 ≤ R + 1 - ‖z‖ := by linarith
      simp [χ, min_eq_left h1]
    have hχ_zero : ∀ z, z ∉ Metric.closedBall (0 : ℂ) (R + 1) → χ z = 0 := by
      intro z hz
      have hn : R + 1 < ‖z‖ := by simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hz
      have h1 : min 1 (R + 1 - ‖z‖) ≤ 0 := (min_le_right _ _).trans (by linarith)
      simp [χ, max_eq_left h1]
    have hχ_supp : HasCompactSupport χ :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) (R + 1))
        fun z hz => by_contra fun hnot => hz (hχ_zero z hnot)
    let ψ : ℝ → ℝ := fun x => (max x 0) ^ (p - 1) - (max (-x) 0) ^ (p - 1)
    have hψ_cont : Continuous ψ := by
      unfold ψ
      refine Continuous.sub ?_ ?_
      · exact (continuous_id.max continuous_const).rpow_const fun _ => Or.inr (by linarith)
      · exact (continuous_neg.max continuous_const).rpow_const fun _ => Or.inr (by linarith)
    have hψ_mul : ∀ x : ℝ, x * ψ x = |x| ^ p := by
      intro x
      by_cases hx : 0 ≤ x
      · have h1 : max x 0 = x := max_eq_left hx
        have h2 : max (-x) 0 = 0 := max_eq_right (by linarith)
        simp only [ψ, h1, h2, Real.zero_rpow (by linarith : p - 1 ≠ 0), sub_zero,
          abs_of_nonneg hx]
        rcases hx.eq_or_lt with rfl | hpos
        · simp [Real.zero_rpow hp0.ne']
        · calc
            x * x ^ (p - 1) = x ^ (1 : ℝ) * x ^ (p - 1) := by rw [Real.rpow_one]
            _ = x ^ (1 + (p - 1)) := (Real.rpow_add hpos _ _).symm
            _ = x ^ p := by ring_nf
      · push Not at hx
        have hnx : 0 < -x := by linarith
        have h1 : max x 0 = 0 := max_eq_right hx.le
        have h2 : max (-x) 0 = -x := max_eq_left hnx.le
        simp only [ψ, h1, h2, Real.zero_rpow (by linarith : p - 1 ≠ 0), zero_sub,
          abs_of_neg hx]
        calc
          x * -((-x) ^ (p - 1)) = (-x) * (-x) ^ (p - 1) := by ring
          _ = (-x) ^ (1 : ℝ) * (-x) ^ (p - 1) := by rw [Real.rpow_one]
          _ = (-x) ^ p := by rw [← Real.rpow_add hnx]; ring_nf
    have hψ_abs : ∀ x : ℝ, |ψ x| = |x| ^ (p - 1) := by
      intro x
      by_cases hx : 0 ≤ x
      · have h1 : max x 0 = x := max_eq_left hx
        have h2 : max (-x) 0 = 0 := max_eq_right (by linarith)
        simp only [ψ, h1, h2, Real.zero_rpow (by linarith : p - 1 ≠ 0), sub_zero,
          abs_of_nonneg hx, abs_of_nonneg (Real.rpow_nonneg hx _)]
      · push Not at hx
        have hnx : 0 ≤ -x := by linarith
        have h1 : max x 0 = 0 := max_eq_right hx.le
        have h2 : max (-x) 0 = -x := max_eq_left hnx
        simp only [ψ, h1, h2, Real.zero_rpow (by linarith : p - 1 ≠ 0), zero_sub,
          abs_neg, abs_of_neg hx, abs_of_nonneg (Real.rpow_nonneg hnx _)]
    let g0 : ℂ → ℝ := fun z => χ z * ψ (h z)
    have hg0_cont : Continuous g0 := hχ_cont.mul (hψ_cont.comp hh_cont)
    have hg0_supp : HasCompactSupport g0 := hχ_supp.mul_right
    have hg0_tsupp : tsupport g0 ⊆ Metric.closedBall (0 : ℂ) (R + 1) := by
      refine closure_minimal ?_ Metric.isClosed_closedBall
      intro z hz
      by_contra hnot
      apply hz
      simp [g0, hχ_zero z hnot]
    -- Choose smooth approximations `g_n → g0` uniformly with support in `closedBall 0 (R + 1)`
    have happrox : ∀ n : ℕ, ∃ gn : ℂ → ℝ,
        HasCompactSupport gn ∧ ContDiff ℝ (⊤ : ℕ∞) gn ∧
        (∀ z, |gn z - g0 z| < 1 / ((n : ℝ) + 1)) ∧
        tsupport gn ⊆ Metric.closedBall (0 : ℂ) (R + 1) := by
      intro n
      obtain ⟨gn, hgn1, hgn2, hgn3⟩ :=
        hg0_cont.exists_contDiff_approx (⊤ : ℕ∞) (ε := fun _ => 1 / ((n : ℝ) + 1))
          continuous_const (fun _ => by positivity)
      refine ⟨gn, hg0_supp.mono hgn3, hgn1, fun z => ?_,
        closure_minimal (hgn3.trans ((subset_tsupport g0).trans hg0_tsupp))
          Metric.isClosed_closedBall⟩
      simpa [Real.dist_eq] using hgn2 z
    choose gn hgn_supp hgn_smooth hgn_dist hgn_tsupp using happrox
    have hK_meas : MeasurableSet (Metric.closedBall (0 : ℂ) (R + 1)) :=
      Metric.isClosed_closedBall.measurableSet
    have hK_vol : volume (Metric.closedBall (0 : ℂ) (R + 1)) < ∞ := by
      rw [Complex.volume_closedBall]
      exact ENNReal.mul_lt_top (by finiteness) (by simp)
    obtain ⟨Bh, hBh⟩ := (isCompact_closedBall (0 : ℂ) (R + 1)).exists_bound_of_continuousOn
      hh_cont.continuousOn
    obtain ⟨Bg0, hBg0⟩ := (isCompact_closedBall (0 : ℂ) (R + 1)).exists_bound_of_continuousOn
      hg0_cont.continuousOn
    have hBh0 : ∀ z ∈ Metric.closedBall (0 : ℂ) (R + 1), |h z| ≤ max Bh 0 := fun z hz =>
      (hBh z hz).trans (le_max_left _ _)
    have hBg00 : ∀ z ∈ Metric.closedBall (0 : ℂ) (R + 1), |g0 z| ≤ max Bg0 0 := fun z hz =>
      (hBg0 z hz).trans (le_max_left _ _)
    have hgn_zero : ∀ n z, z ∉ Metric.closedBall (0 : ℂ) (R + 1) → gn n z = 0 := by
      intro n z hz
      by_contra hne
      exact hz (hgn_tsupp n (subset_tsupport (gn n) hne))
    have hg0_zero : ∀ z, z ∉ Metric.closedBall (0 : ℂ) (R + 1) → g0 z = 0 := by
      intro z hz
      simp [g0, hχ_zero z hz]
    -- Pass to the limit in `∫ h * gn` and `∫ |gn|^q`
    have hlim_pair : Tendsto (fun n => ∫ z : ℂ, h z * gn n z) atTop
        (𝓝 (∫ z : ℂ, h z * g0 z)) := by
      let dom : ℂ → ℝ := Set.indicator (Metric.closedBall (0 : ℂ) (R + 1))
        (fun _ => max Bh 0 * (max Bg0 0 + 1))
      have hdom_int : Integrable dom :=
        (integrableOn_const (by exact hK_vol.ne)).integrable_indicator hK_meas
      refine tendsto_integral_of_dominated_convergence dom ?_ hdom_int ?_ ?_
      · intro n
        exact (hh_cont.mul (hgn_smooth n).continuous).aestronglyMeasurable
      · intro n
        filter_upwards with z
        by_cases hz : z ∈ Metric.closedBall (0 : ℂ) (R + 1)
        · simp only [dom, Set.indicator_of_mem hz, Real.norm_eq_abs, abs_mul]
          have h1 : |h z| ≤ max Bh 0 := hBh0 z hz
          have h2 : |gn n z| ≤ max Bg0 0 + 1 := by
            have hd : |gn n z - g0 z| < 1 / ((n : ℝ) + 1) := hgn_dist n z
            have hle1 : 1 / ((n : ℝ) + 1) ≤ 1 :=
              div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
            have htri := abs_sub_abs_le_abs_sub (gn n z) (g0 z)
            linarith [hBg00 z hz]
          exact mul_le_mul h1 h2 (abs_nonneg _) (le_max_right _ _)
        · simp only [dom, Set.indicator_of_notMem hz, hgn_zero n z hz, mul_zero, norm_zero,
            le_refl]
      · filter_upwards with z
        have hgn_lim : Tendsto (fun n => gn n z) atTop (𝓝 (g0 z)) := by
          rw [tendsto_iff_norm_sub_tendsto_zero]
          refine squeeze_zero (fun n => norm_nonneg _) (fun n => (hgn_dist n z).le)
            tendsto_one_div_add_atTop_nhds_zero_nat
        exact hgn_lim.const_mul (h z)
    have hlim_q : Tendsto (fun n => ∫ z : ℂ, |gn n z| ^ q) atTop
        (𝓝 (∫ z : ℂ, |g0 z| ^ q)) := by
      let dom : ℂ → ℝ := Set.indicator (Metric.closedBall (0 : ℂ) (R + 1))
        (fun _ => (max Bg0 0 + 1) ^ q)
      have hdom_int : Integrable dom :=
        (integrableOn_const (by exact hK_vol.ne)).integrable_indicator hK_meas
      refine tendsto_integral_of_dominated_convergence dom ?_ hdom_int ?_ ?_
      · intro n
        exact ((continuous_abs.comp (hgn_smooth n).continuous).rpow_const
          fun _ => Or.inr hq0.le).aestronglyMeasurable
      · intro n
        filter_upwards with z
        by_cases hz : z ∈ Metric.closedBall (0 : ℂ) (R + 1)
        · simp only [dom, Set.indicator_of_mem hz, Real.norm_eq_abs,
            abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
          have h2 : |gn n z| ≤ max Bg0 0 + 1 := by
            have hd : |gn n z - g0 z| < 1 / ((n : ℝ) + 1) := hgn_dist n z
            have hle1 : 1 / ((n : ℝ) + 1) ≤ 1 :=
              div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
            have htri := abs_sub_abs_le_abs_sub (gn n z) (g0 z)
            linarith [hBg00 z hz]
          exact Real.rpow_le_rpow (abs_nonneg _) h2 hq0.le
        · simp only [dom, Set.indicator_of_notMem hz, hgn_zero n z hz, abs_zero,
            Real.zero_rpow hq0.ne', norm_zero, le_refl]
      · filter_upwards with z
        have hgn_lim : Tendsto (fun n => gn n z) atTop (𝓝 (g0 z)) := by
          rw [tendsto_iff_norm_sub_tendsto_zero]
          refine squeeze_zero (fun n => norm_nonneg _) (fun n => (hgn_dist n z).le)
            tendsto_one_div_add_atTop_nhds_zero_nat
        exact ((continuous_abs.tendsto (g0 z)).comp hgn_lim).rpow_const (Or.inr hq0.le)
    have hdual_lim : |∫ z : ℂ, h z * g0 z| ≤ A * (∫ z : ℂ, |g0 z| ^ q) ^ (1 / q) := by
      have hrhs : Tendsto (fun n => A * (∫ z : ℂ, |gn n z| ^ q) ^ (1 / q)) atTop
          (𝓝 (A * (∫ z : ℂ, |g0 z| ^ q) ^ (1 / q))) :=
        (hlim_q.rpow_const (Or.inr (by positivity))).const_mul A
      exact le_of_tendsto_of_tendsto hlim_pair.abs hrhs
        (Filter.Eventually.of_forall fun n => hdual (gn n) (hgn_supp n) (hgn_smooth n))
    -- Evaluate `I = ∫ h * g0` and compare with `∫ |g0|^q`
    let I : ℝ := ∫ z : ℂ, χ z * |h z| ^ p
    have hI_eq : (∫ z : ℂ, h z * g0 z) = I := by
      congr 1; funext z
      simp only [g0]
      calc
        h z * (χ z * ψ (h z)) = χ z * (h z * ψ (h z)) := by ring
        _ = χ z * |h z| ^ p := by rw [hψ_mul]
    have hI_nn : 0 ≤ I :=
      integral_nonneg fun z => mul_nonneg (hχ_nn z) (Real.rpow_nonneg (abs_nonneg _) _)
    have hI_int : Integrable (fun z : ℂ => χ z * |h z| ^ p) := by
      have hcont : Continuous (fun z : ℂ => χ z * |h z| ^ p) :=
        hχ_cont.mul ((continuous_abs.comp hh_cont).rpow_const fun _ => Or.inr hp0.le)
      exact hcont.integrable_of_hasCompactSupport hχ_supp.mul_right
    have hg0q_int : Integrable (fun z : ℂ => |g0 z| ^ q) := by
      have hcont : Continuous (fun z : ℂ => |g0 z| ^ q) :=
        (continuous_abs.comp hg0_cont).rpow_const fun _ => Or.inr hq0.le
      exact hcont.integrable_of_hasCompactSupport
        (hg0_supp.comp_left (g := fun x : ℝ => |x| ^ q) (by simp [Real.zero_rpow hq0.ne']))
    have hg0q_le_I : (∫ z : ℂ, |g0 z| ^ q) ≤ I := by
      refine integral_mono hg0q_int hI_int fun z => ?_
      have habs : |g0 z| = χ z * |h z| ^ (p - 1) := by
        simp only [g0, abs_mul, abs_of_nonneg (hχ_nn z), hψ_abs]
      rw [habs, Real.mul_rpow (hχ_nn z) (Real.rpow_nonneg (abs_nonneg _) _),
        ← Real.rpow_mul (abs_nonneg _), hpq_mul]
      have hχq : (χ z) ^ q ≤ χ z :=
        Real.rpow_le_self_of_le_one (hχ_nn z) (hχ_le1 z) hq1.le
      exact mul_le_mul_of_nonneg_right hχq (Real.rpow_nonneg (abs_nonneg _) _)
    have hI_le_Ap : I ≤ A ^ p := by
      rw [hI_eq, abs_of_nonneg hI_nn] at hdual_lim
      have hI_le : I ≤ A * I ^ (1 / q) :=
        hdual_lim.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)
            hg0q_le_I (by positivity)) hA)
      rcases hI_nn.eq_or_lt with h0 | hpos
      · rw [← h0]; exact Real.rpow_nonneg hA p
      · have hIq_pos : 0 < I ^ (1 / q) := Real.rpow_pos_of_pos hpos _
        have hdecomp : I = I ^ (1 / p) * I ^ (1 / q) := by
          rw [← Real.rpow_add hpos, one_div, one_div, hpq.inv_add_inv_eq_one, Real.rpow_one]
        have hIp_le_A : I ^ (1 / p) ≤ A := by
          have h1 : I ^ (1 / p) * I ^ (1 / q) ≤ A * I ^ (1 / q) := hdecomp ▸ hI_le
          exact le_of_mul_le_mul_right h1 hIq_pos
        calc
          I = (I ^ (1 / p)) ^ p := by
            rw [← Real.rpow_mul hpos.le, one_div_mul_cancel hp0.ne', Real.rpow_one]
          _ ≤ A ^ p := Real.rpow_le_rpow (Real.rpow_nonneg hpos.le _) hIp_le_A hp0.le
    -- Compare `∫_{closedBall 0 R} |h|^p` with `I`
    have hball_le_I : (∫ z in Metric.closedBall (0 : ℂ) R, |h z| ^ p) ≤ I := by
      have hmeasR : MeasurableSet (Metric.closedBall (0 : ℂ) R) :=
        Metric.isClosed_closedBall.measurableSet
      rw [← integral_indicator hmeasR]
      refine integral_mono ?_ hI_int fun z => ?_
      · have hcont : Continuous (fun z : ℂ => |h z| ^ p) :=
          (continuous_abs.comp hh_cont).rpow_const fun _ => Or.inr hp0.le
        exact (hcont.continuousOn.integrableOn_compact
          (isCompact_closedBall (0 : ℂ) R)).integrable_indicator hmeasR
      · by_cases hz : z ∈ Metric.closedBall (0 : ℂ) R
        · simp [Set.indicator_of_mem hz, hχ_one z hz]
        · simp only [Set.indicator_of_notMem hz]
          exact mul_nonneg (hχ_nn z) (Real.rpow_nonneg (abs_nonneg _) _)
    exact hball_le_I.trans hI_le_Ap
  -- Step 2: Exhaust `ℂ` by closed balls of radius `n + 1` via monotone convergence.
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := by simp [hp0]
  have hp_ne_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  rw [eLpNorm_eq_eLpNorm' hp_ne0 hp_ne_top hh_cont.aestronglyMeasurable, eLpNorm', htoReal]
  have hlint_le : (∫⁻ z : ℂ, ‖h z‖ₑ ^ p) ≤ ENNReal.ofReal (A ^ p) := by
    let F : ℕ → ℂ → ℝ≥0∞ := fun n =>
      Set.indicator (Metric.closedBall (0 : ℂ) ((n : ℝ) + 1)) (fun z => ‖h z‖ₑ ^ p)
    have hF_meas : ∀ n, Measurable (F n) := fun n =>
      ((hh_cont.measurable.eNorm).pow_const p).indicator Metric.isClosed_closedBall.measurableSet
    have hF_mono : Monotone F := by
      intro m n hmn z
      by_cases hm : z ∈ Metric.closedBall (0 : ℂ) ((m : ℝ) + 1)
      · have hn : z ∈ Metric.closedBall (0 : ℂ) ((n : ℝ) + 1) := by
          refine Metric.closedBall_subset_closedBall ?_ hm
          have : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
          linarith
        simp [F, Set.indicator_of_mem hm, Set.indicator_of_mem hn]
      · simp [F, Set.indicator_of_notMem hm]
    have hF_sup : ∀ z : ℂ, ‖h z‖ₑ ^ p = ⨆ n : ℕ, F n z := by
      intro z
      refine le_antisymm ?_ (iSup_le fun n => Set.indicator_le_self _ _ z)
      obtain ⟨n, hn⟩ := exists_nat_gt ‖z‖
      refine le_iSup_of_le n ?_
      have hmem : z ∈ Metric.closedBall (0 : ℂ) ((n : ℝ) + 1) := by
        rw [Metric.mem_closedBall, dist_zero_right]; linarith
      simp [F, Set.indicator_of_mem hmem]
    calc
      (∫⁻ z : ℂ, ‖h z‖ₑ ^ p) = ∫⁻ z : ℂ, ⨆ n : ℕ, F n z := by
            congr 1; funext z; exact hF_sup z
      _ = ⨆ n : ℕ, ∫⁻ z : ℂ, F n z := lintegral_iSup hF_meas hF_mono
      _ ≤ ENNReal.ofReal (A ^ p) := by
            refine iSup_le fun n => ?_
            rw [lintegral_indicator Metric.isClosed_closedBall.measurableSet]
            have hcont : Continuous (fun z : ℂ => |h z| ^ p) :=
              (continuous_abs.comp hh_cont).rpow_const fun _ => Or.inr hp0.le
            have hint : IntegrableOn (fun z : ℂ => |h z| ^ p)
                (Metric.closedBall (0 : ℂ) ((n : ℝ) + 1)) :=
              hcont.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
            have heq : (∫⁻ z in Metric.closedBall (0 : ℂ) ((n : ℝ) + 1), ‖h z‖ₑ ^ p) =
                ENNReal.ofReal (∫ z in Metric.closedBall (0 : ℂ) ((n : ℝ) + 1), |h z| ^ p) := by
              rw [ofReal_integral_eq_lintegral_ofReal hint
                (Filter.Eventually.of_forall fun z => Real.rpow_nonneg (abs_nonneg _) _)]
              congr 1; funext z
              rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
            rw [heq]
            exact ENNReal.ofReal_le_ofReal (hball_bound ((n : ℝ) + 1) (by positivity))
  calc
    (∫⁻ z : ℂ, ‖h z‖ₑ ^ p) ^ (1 / p)
        ≤ (ENNReal.ofReal (A ^ p)) ^ (1 / p) := ENNReal.rpow_le_rpow hlint_le (by positivity)
    _ = ENNReal.ofReal ((A ^ p) ^ (1 / p)) :=
          (ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hA p) (by positivity))
    _ = ENNReal.ofReal A := by
          rw [← Real.rpow_mul hA, mul_one_div_cancel hp0.ne', Real.rpow_one]

/- An even real-valued bounded Fourier multiplier maps real-valued functions to real-valued
functions. -/
private lemma fourierInv_even_real_im_eq_zero {m : ℂ → ℝ} {u : ℂ → ℝ}
    (hm_even : ∀ ξ, m (-ξ) = m ξ) (z : ℂ) :
    (𝓕⁻ (fun ξ : ℂ => (m ξ : ℂ) * 𝓕 (fun w => (u w : ℂ)) ξ) z).im = 0 := by
  have hconj_f : ∀ ξ : ℂ, conj (𝓕 (fun w => (u w : ℂ)) ξ) = 𝓕 (fun w => (u w : ℂ)) (-ξ) := by
    intro ξ
    rw [Real.fourier_eq', Real.fourier_eq', ← integral_conj]
    congr 1; funext w
    simp only [smul_eq_mul, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    congr 2
    rw [Complex.conj_I, inner_neg_right]
    push_cast; ring
  have hconj_inv : conj (𝓕⁻ (fun ξ : ℂ => (m ξ : ℂ) * 𝓕 (fun w => (u w : ℂ)) ξ) z) =
      𝓕⁻ (fun ξ : ℂ => (m ξ : ℂ) * 𝓕 (fun w => (u w : ℂ)) ξ) z := by
    rw [Real.fourierInv_eq', ← integral_conj]
    have hmp : MeasurePreserving (fun ξ : ℂ => -ξ) volume volume :=
      Measure.measurePreserving_neg volume
    have hemb : MeasurableEmbedding (fun ξ : ℂ => -ξ) :=
      (Homeomorph.neg ℂ).measurableEmbedding
    have hcomp := hmp.integral_comp hemb
      (fun η : ℂ => Complex.exp (↑(2 * Real.pi * inner ℝ η z) * Complex.I) •
        ((m η : ℂ) * 𝓕 (fun w => (u w : ℂ)) η))
    rw [← hcomp]
    congr 1; funext ξ
    simp only [smul_eq_mul, map_mul, Complex.conj_ofReal, hconj_f ξ, hm_even ξ,
      ← Complex.exp_conj]
    congr 2
    rw [Complex.conj_I, inner_neg_left]
    push_cast; ring
  have him := congrArg Complex.im hconj_inv
  simp only [Complex.conj_im] at him
  linarith

private lemma continuous_neg_innerL :
    Continuous (fun p : ℂ × ℂ => (-innerₗ ℂ) p.1 p.2) := by
  have heq : (fun p : ℂ × ℂ => (-innerₗ ℂ) p.1 p.2) = fun p : ℂ × ℂ => -inner ℝ p.1 p.2 := by
    funext ⟨x, y⟩
    simp only [LinearMap.neg_apply]
    rfl
  rw [heq]
  exact (continuous_inner (𝕜 := ℝ) (E := ℂ)).neg

private lemma eLpNorm_fourierInv_beurlingMult_re_le {p : ℝ} (hp : 1 < p)
    {u : ℂ → ℝ} (hu_supp : HasCompactSupport u) (hu_smooth : ContDiff ℝ (⊤ : ℕ∞) u) :
    eLpNorm (fun z : ℂ =>
        (𝓕⁻ (fun ξ : ℂ => ((beurlingMult ξ).re : ℂ) * 𝓕 (fun w => (u w : ℂ)) ξ) z).re)
      (ENNReal.ofReal p) volume ≤
    ENNReal.ofReal (pstar p - 1) * eLpNorm u (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := by linarith
  have hpq : p.HolderConjugate (p / (p - 1)) := Real.holderConjugate_iff.mpr
    ⟨hp, by field_simp [show p - 1 ≠ 0 by linarith]; ring⟩
  let uc : ℂ → ℂ := fun w => (u w : ℂ)
  let hu_sch : SchwartzMap ℂ ℂ :=
    (hu_supp.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hu_smooth)
  have hfu_int : Integrable (𝓕 uc) := by
    let s : SchwartzMap ℂ ℂ := 𝓕 hu_sch
    have h := s.integrable (μ := volume)
    have heq : (⇑s : ℂ → ℂ) = 𝓕 uc := rfl
    rwa [heq] at h
  have hm_meas : Measurable (fun ξ : ℂ => ((beurlingMult ξ).re : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (Complex.continuous_re.measurable.comp
      measurable_beurlingMult)
  have hm_bound : ∀ ξ : ℂ, ‖((beurlingMult ξ).re : ℂ)‖ ≤ 1 := fun ξ => by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (norm_beurlingMult_le ξ)
  have hmfu_int : Integrable (fun ξ : ℂ => ((beurlingMult ξ).re : ℂ) * 𝓕 uc ξ) :=
    hfu_int.norm.mono' (hm_meas.aestronglyMeasurable.mul hfu_int.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ξ => by
        rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hm_bound ξ))
  have hcont_F : Continuous (𝓕⁻ (fun ξ : ℂ => ((beurlingMult ξ).re : ℂ) * 𝓕 uc ξ)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      continuous_neg_innerL hmfu_int
  have hcont_h : Continuous (fun z : ℂ =>
      (𝓕⁻ (fun ξ : ℂ => ((beurlingMult ξ).re : ℂ) * 𝓕 uc ξ) z).re) :=
    Complex.continuous_re.comp hcont_F
  have heven : ∀ ξ : ℂ, (beurlingMult (-ξ)).re = (beurlingMult ξ).re := fun ξ => by
    unfold beurlingMult; simp [neg_div_neg_eq]
  have hreal : ∀ z : ℂ,
      𝓕⁻ (fun ξ : ℂ => ((beurlingMult ξ).re : ℂ) * 𝓕 uc ξ) z =
      ((𝓕⁻ (fun ξ : ℂ => ((beurlingMult ξ).re : ℂ) * 𝓕 uc ξ) z).re : ℂ) := by
    intro z
    apply Complex.ext
    · simp
    · simpa using fourierInv_even_real_im_eq_zero heven z
  have hu_mem : MemLp u (ENNReal.ofReal p) volume :=
    hu_smooth.continuous.memLp_of_hasCompactSupport hu_supp
  have hu_eLp : eLpNorm u (ENNReal.ofReal p) volume =
      ENNReal.ofReal ((∫ z : ℂ, |u z| ^ p) ^ (1 / p)) := by
    have hp_ne0 : ENNReal.ofReal p ≠ 0 := by simp [hp0]
    have hp_ne_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [eLpNorm_eq_eLpNorm' hp_ne0 hp_ne_top hu_mem.aestronglyMeasurable, eLpNorm',
      ENNReal.toReal_ofReal hp0.le]
    have hint : Integrable (fun z : ℂ => |u z| ^ p) :=
      ((continuous_abs.comp hu_smooth.continuous).rpow_const fun _ => Or.inr hp0.le)
        |>.integrable_of_hasCompactSupport
          (hu_supp.comp_left (g := fun x : ℝ => |x| ^ p) (by simp [Real.zero_rpow hp0.ne']))
    have hlint : (∫⁻ z : ℂ, ‖u z‖ₑ ^ p) = ENNReal.ofReal (∫ z : ℂ, |u z| ^ p) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall fun z => Real.rpow_nonneg (abs_nonneg _) _)]
      congr 1; funext z
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
    rw [hlint, ENNReal.ofReal_rpow_of_nonneg
      (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) (by positivity)]
  have hβ : 0 ≤ pstar p - 1 := by linarith [one_le_pstar_sub_one hp]
  rw [hu_eLp, ← ENNReal.ofReal_mul hβ]
  refine eLpNorm_le_of_forall_integral_mul_le hp hpq
    (mul_nonneg hβ
      (Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) _))
    hcont_h fun g hg_supp hg_smooth => ?_
  have hg_int : Integrable (fun z : ℂ => (g z : ℂ)) :=
    (Complex.continuous_ofReal.comp hg_smooth.continuous).integrable_of_hasCompactSupport
      (hg_supp.comp_left Complex.ofReal_zero)
  have hcast :
      Complex.ofReal (∫ z : ℂ,
        (𝓕⁻ (fun ξ : ℂ => ((beurlingMult ξ).re : ℂ) * 𝓕 uc ξ) z).re * g z) =
      ∫ ξ : ℂ, ((beurlingMult ξ).re : ℂ) * 𝓕 uc ξ * conj (𝓕 (fun w => (g w : ℂ)) ξ) := by
    have h1 : Complex.ofReal (∫ z : ℂ,
        (𝓕⁻ (fun ξ : ℂ => ((beurlingMult ξ).re : ℂ) * 𝓕 uc ξ) z).re * g z) =
        ∫ z : ℂ, (𝓕⁻ (fun ξ : ℂ => ((beurlingMult ξ).re : ℂ) * 𝓕 uc ξ) z) * conj (g z : ℂ) := by
      change RCLike.ofReal _ = _
      rw [← integral_ofReal]
      congr 1; funext z
      rw [hreal z]
      simp
    rw [h1]
    exact integral_fourierInv_mul_conj hm_meas hm_bound hfu_int hg_int
  have hnorm_eq : |∫ z : ℂ,
      (𝓕⁻ (fun ξ : ℂ => ((beurlingMult ξ).re : ℂ) * 𝓕 uc ξ) z).re * g z| =
      ‖∫ ξ : ℂ, ((beurlingMult ξ).re : ℂ) * 𝓕 uc ξ * conj (𝓕 (fun w => (g w : ℂ)) ξ)‖ := by
    rw [← hcast, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_eq]
  exact norm_integral_beurlingMult_re_le hp hpq hu_supp hu_smooth hg_supp hg_smooth

private lemma eLpNorm_fourierInv_beurlingMult_im_le {p : ℝ} (hp : 1 < p)
    {u : ℂ → ℝ} (hu_supp : HasCompactSupport u) (hu_smooth : ContDiff ℝ (⊤ : ℕ∞) u) :
    eLpNorm (fun z : ℂ =>
        (𝓕⁻ (fun ξ : ℂ => ((beurlingMult ξ).im : ℂ) * 𝓕 (fun w => (u w : ℂ)) ξ) z).re)
      (ENNReal.ofReal p) volume ≤
    ENNReal.ofReal (pstar p - 1) * eLpNorm u (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := by linarith
  have hpq : p.HolderConjugate (p / (p - 1)) := Real.holderConjugate_iff.mpr
    ⟨hp, by field_simp [show p - 1 ≠ 0 by linarith]; ring⟩
  let uc : ℂ → ℂ := fun w => (u w : ℂ)
  let hu_sch : SchwartzMap ℂ ℂ :=
    (hu_supp.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hu_smooth)
  have hfu_int : Integrable (𝓕 uc) := by
    let s : SchwartzMap ℂ ℂ := 𝓕 hu_sch
    have h := s.integrable (μ := volume)
    have heq : (⇑s : ℂ → ℂ) = 𝓕 uc := rfl
    rwa [heq] at h
  have hm_meas : Measurable (fun ξ : ℂ => ((beurlingMult ξ).im : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (Complex.continuous_im.measurable.comp
      measurable_beurlingMult)
  have hm_bound : ∀ ξ : ℂ, ‖((beurlingMult ξ).im : ℂ)‖ ≤ 1 := fun ξ => by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (Complex.abs_im_le_norm _).trans (norm_beurlingMult_le ξ)
  have hmfu_int : Integrable (fun ξ : ℂ => ((beurlingMult ξ).im : ℂ) * 𝓕 uc ξ) :=
    hfu_int.norm.mono' (hm_meas.aestronglyMeasurable.mul hfu_int.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ξ => by
        rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hm_bound ξ))
  have hcont_F : Continuous (𝓕⁻ (fun ξ : ℂ => ((beurlingMult ξ).im : ℂ) * 𝓕 uc ξ)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      continuous_neg_innerL hmfu_int
  have hcont_h : Continuous (fun z : ℂ =>
      (𝓕⁻ (fun ξ : ℂ => ((beurlingMult ξ).im : ℂ) * 𝓕 uc ξ) z).re) :=
    Complex.continuous_re.comp hcont_F
  have heven : ∀ ξ : ℂ, (beurlingMult (-ξ)).im = (beurlingMult ξ).im := fun ξ => by
    unfold beurlingMult; simp [neg_div_neg_eq]
  have hreal : ∀ z : ℂ,
      𝓕⁻ (fun ξ : ℂ => ((beurlingMult ξ).im : ℂ) * 𝓕 uc ξ) z =
      ((𝓕⁻ (fun ξ : ℂ => ((beurlingMult ξ).im : ℂ) * 𝓕 uc ξ) z).re : ℂ) := by
    intro z
    apply Complex.ext
    · simp
    · simpa using fourierInv_even_real_im_eq_zero heven z
  have hu_mem : MemLp u (ENNReal.ofReal p) volume :=
    hu_smooth.continuous.memLp_of_hasCompactSupport hu_supp
  have hu_eLp : eLpNorm u (ENNReal.ofReal p) volume =
      ENNReal.ofReal ((∫ z : ℂ, |u z| ^ p) ^ (1 / p)) := by
    have hp_ne0 : ENNReal.ofReal p ≠ 0 := by simp [hp0]
    have hp_ne_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [eLpNorm_eq_eLpNorm' hp_ne0 hp_ne_top hu_mem.aestronglyMeasurable, eLpNorm',
      ENNReal.toReal_ofReal hp0.le]
    have hint : Integrable (fun z : ℂ => |u z| ^ p) :=
      ((continuous_abs.comp hu_smooth.continuous).rpow_const fun _ => Or.inr hp0.le)
        |>.integrable_of_hasCompactSupport
          (hu_supp.comp_left (g := fun x : ℝ => |x| ^ p) (by simp [Real.zero_rpow hp0.ne']))
    have hlint : (∫⁻ z : ℂ, ‖u z‖ₑ ^ p) = ENNReal.ofReal (∫ z : ℂ, |u z| ^ p) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall fun z => Real.rpow_nonneg (abs_nonneg _) _)]
      congr 1; funext z
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
    rw [hlint, ENNReal.ofReal_rpow_of_nonneg
      (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) (by positivity)]
  have hβ : 0 ≤ pstar p - 1 := by linarith [one_le_pstar_sub_one hp]
  rw [hu_eLp, ← ENNReal.ofReal_mul hβ]
  refine eLpNorm_le_of_forall_integral_mul_le hp hpq
    (mul_nonneg hβ
      (Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) _))
    hcont_h fun g hg_supp hg_smooth => ?_
  have hg_int : Integrable (fun z : ℂ => (g z : ℂ)) :=
    (Complex.continuous_ofReal.comp hg_smooth.continuous).integrable_of_hasCompactSupport
      (hg_supp.comp_left Complex.ofReal_zero)
  have hcast :
      Complex.ofReal (∫ z : ℂ,
        (𝓕⁻ (fun ξ : ℂ => ((beurlingMult ξ).im : ℂ) * 𝓕 uc ξ) z).re * g z) =
      ∫ ξ : ℂ, ((beurlingMult ξ).im : ℂ) * 𝓕 uc ξ * conj (𝓕 (fun w => (g w : ℂ)) ξ) := by
    have h1 : Complex.ofReal (∫ z : ℂ,
        (𝓕⁻ (fun ξ : ℂ => ((beurlingMult ξ).im : ℂ) * 𝓕 uc ξ) z).re * g z) =
        ∫ z : ℂ, (𝓕⁻ (fun ξ : ℂ => ((beurlingMult ξ).im : ℂ) * 𝓕 uc ξ) z) * conj (g z : ℂ) := by
      change RCLike.ofReal _ = _
      rw [← integral_ofReal]
      congr 1; funext z
      rw [hreal z]
      simp
    rw [h1]
    exact integral_fourierInv_mul_conj hm_meas hm_bound hfu_int hg_int
  have hnorm_eq : |∫ z : ℂ,
      (𝓕⁻ (fun ξ : ℂ => ((beurlingMult ξ).im : ℂ) * 𝓕 uc ξ) z).re * g z| =
      ‖∫ ξ : ℂ, ((beurlingMult ξ).im : ℂ) * 𝓕 uc ξ * conj (𝓕 (fun w => (g w : ℂ)) ξ)‖ := by
    rw [← hcast, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_eq]
  exact norm_integral_beurlingMult_im_le hp hpq hu_supp hu_smooth hg_supp hg_smooth

/- The `4 (p* - 1)` `L^p` bound for `beurlingTransform` on all smooth compactly supported
complex-valued functions `f : ℂ → ℂ`. -/
private lemma eLpNorm_beurlingTransform_le_of_smooth {p : ℝ} (hp : 1 < p)
    {f : ℂ → ℂ} (hf_supp : HasCompactSupport f) (hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f) :
    eLpNorm (beurlingTransform f) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (4 * (pstar p - 1)) * eLpNorm f (ENNReal.ofReal p) volume := by
  let u : ℂ → ℝ := fun z => (f z).re
  let v : ℂ → ℝ := fun z => (f z).im
  have hu_supp : HasCompactSupport u := hf_supp.comp_left Complex.zero_re
  have hv_supp : HasCompactSupport v := hf_supp.comp_left Complex.zero_im
  have hu_smooth : ContDiff ℝ (⊤ : ℕ∞) u := Complex.reCLM.contDiff.comp hf_smooth
  have hv_smooth : ContDiff ℝ (⊤ : ℕ∞) v := Complex.imCLM.contDiff.comp hf_smooth
  let hf_sch : SchwartzMap ℂ ℂ := hf_supp.toSchwartzMap hf_smooth
  let hu_sch : SchwartzMap ℂ ℂ :=
    (hu_supp.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hu_smooth)
  let hv_sch : SchwartzMap ℂ ℂ :=
    (hv_supp.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hv_smooth)
  have hf_int : Integrable f := hf_sch.integrable (μ := volume)
  have hu_int : Integrable (fun z => (u z : ℂ)) := hu_sch.integrable (μ := volume)
  have hv_int : Integrable (fun z => (v z : ℂ)) := hv_sch.integrable (μ := volume)
  have hff_int : Integrable (𝓕 f) := by
    let s : SchwartzMap ℂ ℂ := 𝓕 hf_sch
    have h := s.integrable (μ := volume)
    have heq : (⇑s : ℂ → ℂ) = 𝓕 f := rfl
    rwa [heq] at h
  have hfu_int : Integrable (𝓕 (fun z => (u z : ℂ))) := by
    let s : SchwartzMap ℂ ℂ := 𝓕 hu_sch
    have h := s.integrable (μ := volume)
    have heq : (⇑s : ℂ → ℂ) = 𝓕 (fun z => (u z : ℂ)) := rfl
    rwa [heq] at h
  have hfv_int : Integrable (𝓕 (fun z => (v z : ℂ))) := by
    let s : SchwartzMap ℂ ℂ := 𝓕 hv_sch
    have h := s.integrable (μ := volume)
    have heq : (⇑s : ℂ → ℂ) = 𝓕 (fun z => (v z : ℂ)) := rfl
    rwa [heq] at h
  -- Split `beurlingTransform f` into the four real-valued pieces `T_re u, T_im v, T_im u, T_re v`
  let T_re : (ℂ → ℝ) → ℂ → ℝ := fun w z =>
    (𝓕⁻ (fun ξ : ℂ => ((beurlingMult ξ).re : ℂ) * 𝓕 (fun x => (w x : ℂ)) ξ) z).re
  let T_im : (ℂ → ℝ) → ℂ → ℝ := fun w z =>
    (𝓕⁻ (fun ξ : ℂ => ((beurlingMult ξ).im : ℂ) * 𝓕 (fun x => (w x : ℂ)) ξ) z).re
  have hff_split : ∀ ξ : ℂ,
      𝓕 f ξ = 𝓕 (fun z => (u z : ℂ)) ξ + Complex.I * 𝓕 (fun z => (v z : ℂ)) ξ := by
    intro ξ
    have hf_eq : f = fun z => (u z : ℂ) + Complex.I * (v z : ℂ) := by
      funext z; simp [u, v, mul_comm Complex.I, Complex.re_add_im]
    rw [hf_eq, Real.fourier_eq', Real.fourier_eq', Real.fourier_eq']
    have h1 : Integrable (fun z : ℂ =>
        Complex.exp (↑(-2 * Real.pi * inner ℝ z ξ) * Complex.I) * (u z : ℂ)) := by
      refine hu_int.norm.mono' ?_ ?_
      · exact (Continuous.measurable (by fun_prop)).aestronglyMeasurable.mul
          hu_int.aestronglyMeasurable
      · filter_upwards with z; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have h2 : Integrable (fun z : ℂ =>
        Complex.exp (↑(-2 * Real.pi * inner ℝ z ξ) * Complex.I) *
          (Complex.I * (v z : ℂ))) := by
      refine (hv_int.const_mul Complex.I).norm.mono' ?_ ?_
      · exact (Continuous.measurable (by fun_prop)).aestronglyMeasurable.mul
          (hv_int.const_mul Complex.I).aestronglyMeasurable
      · filter_upwards with z; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    simp_rw [smul_eq_mul, mul_add]
    rw [integral_add h1 h2, ← integral_const_mul]
    congr 2; funext z; ring
  have hre_even : ∀ ξ : ℂ, (beurlingMult (-ξ)).re = (beurlingMult ξ).re := fun ξ => by
    unfold beurlingMult; simp [neg_div_neg_eq]
  have him_even : ∀ ξ : ℂ, (beurlingMult (-ξ)).im = (beurlingMult ξ).im := fun ξ => by
    unfold beurlingMult; simp [neg_div_neg_eq]
  have hB_split : ∀ z : ℂ,
      beurlingTransform f z =
        ((T_re u z : ℂ) - (T_im v z : ℂ)) + Complex.I * ((T_im u z : ℂ) + (T_re v z : ℂ)) := by
    intro z
    rw [beurlingTransform_eq_fourierInv_of_fourier_integrable hf_smooth.continuous hf_int hff_int z]
    have hmul_int : ∀ (m : ℂ → ℝ) {F : ℂ → ℂ}, Measurable m → (∀ ξ, |m ξ| ≤ 1) →
        Integrable F → Integrable (fun ξ : ℂ =>
          Complex.exp (↑(2 * Real.pi * inner ℝ ξ z) * Complex.I) * ((m ξ : ℂ) * F ξ)) := by
      intro m F hm hb hF
      refine hF.norm.mono' ?_ ?_
      · exact (Continuous.measurable (by fun_prop)).aestronglyMeasurable.mul
          ((Complex.continuous_ofReal.measurable.comp hm).aestronglyMeasurable.mul
            hF.aestronglyMeasurable)
      · filter_upwards with ξ
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, Complex.norm_real,
          Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (hb ξ)
    have hmre : Measurable (fun ξ : ℂ => (beurlingMult ξ).re) :=
      Complex.continuous_re.measurable.comp measurable_beurlingMult
    have hmim : Measurable (fun ξ : ℂ => (beurlingMult ξ).im) :=
      Complex.continuous_im.measurable.comp measurable_beurlingMult
    have hbre : ∀ ξ, |(beurlingMult ξ).re| ≤ 1 := fun ξ =>
      (Complex.abs_re_le_norm _).trans (norm_beurlingMult_le ξ)
    have hbim : ∀ ξ, |(beurlingMult ξ).im| ≤ 1 := fun ξ =>
      (Complex.abs_im_le_norm _).trans (norm_beurlingMult_le ξ)
    have h1 := hmul_int _ hmre hbre hfu_int
    have h2 : Integrable (fun ξ : ℂ =>
        -(Complex.exp (↑(2 * Real.pi * inner ℝ ξ z) * Complex.I) *
          (((beurlingMult ξ).im : ℂ) * 𝓕 (fun x => (v x : ℂ)) ξ))) :=
      (hmul_int _ hmim hbim hfv_int).neg
    have h3 : Integrable (fun ξ : ℂ =>
        Complex.I * (Complex.exp (↑(2 * Real.pi * inner ℝ ξ z) * Complex.I) *
          (((beurlingMult ξ).im : ℂ) * 𝓕 (fun x => (u x : ℂ)) ξ))) :=
      (hmul_int _ hmim hbim hfu_int).const_mul Complex.I
    have h4 : Integrable (fun ξ : ℂ =>
        Complex.I * (Complex.exp (↑(2 * Real.pi * inner ℝ ξ z) * Complex.I) *
          (((beurlingMult ξ).re : ℂ) * 𝓕 (fun x => (v x : ℂ)) ξ))) :=
      (hmul_int _ hmre hbre hfv_int).const_mul Complex.I
    have h12 : Integrable (fun ξ : ℂ =>
        Complex.exp (↑(2 * Real.pi * inner ℝ ξ z) * Complex.I) *
          (((beurlingMult ξ).re : ℂ) * 𝓕 (fun x => (u x : ℂ)) ξ) +
        -(Complex.exp (↑(2 * Real.pi * inner ℝ ξ z) * Complex.I) *
          (((beurlingMult ξ).im : ℂ) * 𝓕 (fun x => (v x : ℂ)) ξ))) := h1.add h2
    have h123 : Integrable (fun ξ : ℂ =>
        (Complex.exp (↑(2 * Real.pi * inner ℝ ξ z) * Complex.I) *
          (((beurlingMult ξ).re : ℂ) * 𝓕 (fun x => (u x : ℂ)) ξ) +
        -(Complex.exp (↑(2 * Real.pi * inner ℝ ξ z) * Complex.I) *
          (((beurlingMult ξ).im : ℂ) * 𝓕 (fun x => (v x : ℂ)) ξ))) +
        Complex.I * (Complex.exp (↑(2 * Real.pi * inner ℝ ξ z) * Complex.I) *
          (((beurlingMult ξ).im : ℂ) * 𝓕 (fun x => (u x : ℂ)) ξ))) := h12.add h3
    have hint_eq :
        𝓕⁻ (fun ξ : ℂ => beurlingMult ξ * 𝓕 f ξ) z =
        𝓕⁻ (fun ξ : ℂ => ((beurlingMult ξ).re : ℂ) * 𝓕 (fun x => (u x : ℂ)) ξ) z -
        𝓕⁻ (fun ξ : ℂ => ((beurlingMult ξ).im : ℂ) * 𝓕 (fun x => (v x : ℂ)) ξ) z +
        Complex.I * 𝓕⁻ (fun ξ : ℂ => ((beurlingMult ξ).im : ℂ) * 𝓕 (fun x => (u x : ℂ)) ξ) z +
        Complex.I * 𝓕⁻ (fun ξ : ℂ => ((beurlingMult ξ).re : ℂ) * 𝓕 (fun x => (v x : ℂ)) ξ) z := by
      simp only [Real.fourierInv_eq', smul_eq_mul]
      rw [← integral_const_mul Complex.I, ← integral_const_mul Complex.I, sub_eq_add_neg,
        ← integral_neg, ← integral_add h1 h2, ← integral_add h12 h3, ← integral_add h123 h4]
      congr 1; funext ξ
      rw [hff_split ξ]
      have hbm : beurlingMult ξ = ((beurlingMult ξ).re : ℂ) +
          Complex.I * ((beurlingMult ξ).im : ℂ) := by
        rw [mul_comm Complex.I, Complex.re_add_im]
      conv_lhs => rw [hbm]
      have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination
        Complex.exp (↑(2 * Real.pi * inner ℝ ξ z) * Complex.I) *
          ((beurlingMult ξ).im : ℂ) * 𝓕 (fun x => (v x : ℂ)) ξ * hI
    rw [hint_eq]
    have hr1 : 𝓕⁻ (fun ξ : ℂ => ((beurlingMult ξ).re : ℂ) * 𝓕 (fun x => (u x : ℂ)) ξ) z =
        (T_re u z : ℂ) :=
      Complex.ext (by simp [T_re]) (by simpa using fourierInv_even_real_im_eq_zero hre_even z)
    have hr2 : 𝓕⁻ (fun ξ : ℂ => ((beurlingMult ξ).im : ℂ) * 𝓕 (fun x => (v x : ℂ)) ξ) z =
        (T_im v z : ℂ) :=
      Complex.ext (by simp [T_im]) (by simpa using fourierInv_even_real_im_eq_zero him_even z)
    have hr3 : 𝓕⁻ (fun ξ : ℂ => ((beurlingMult ξ).im : ℂ) * 𝓕 (fun x => (u x : ℂ)) ξ) z =
        (T_im u z : ℂ) :=
      Complex.ext (by simp [T_im]) (by simpa using fourierInv_even_real_im_eq_zero him_even z)
    have hr4 : 𝓕⁻ (fun ξ : ℂ => ((beurlingMult ξ).re : ℂ) * 𝓕 (fun x => (v x : ℂ)) ξ) z =
        (T_re v z : ℂ) :=
      Complex.ext (by simp [T_re]) (by simpa using fourierInv_even_real_im_eq_zero hre_even z)
    rw [hr1, hr2, hr3, hr4]
    ring
  -- Combine the four real-valued bounds via Minkowski's inequality
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le
  have hcont_piece : ∀ (w : ℂ → ℝ) (hw_supp : HasCompactSupport w)
      (hw_smooth : ContDiff ℝ (⊤ : ℕ∞) w),
      Continuous (T_re w) ∧ Continuous (T_im w) := by
    intro w hw_supp hw_smooth
    let hw_sch : SchwartzMap ℂ ℂ :=
      (hw_supp.comp_left Complex.ofReal_zero).toSchwartzMap
        (Complex.ofRealCLM.contDiff.comp hw_smooth)
    have hfw_int : Integrable (𝓕 (fun x => (w x : ℂ))) := by
      let s : SchwartzMap ℂ ℂ := 𝓕 hw_sch
      have h := s.integrable (μ := volume)
      have heq : (⇑s : ℂ → ℂ) = 𝓕 (fun x => (w x : ℂ)) := rfl
      rwa [heq] at h
    constructor
    · refine Complex.continuous_re.comp (VectorFourier.fourierIntegral_continuous
        Real.continuous_fourierChar continuous_neg_innerL ?_)
      refine hfw_int.norm.mono'
        ((Complex.continuous_ofReal.measurable.comp
          (Complex.continuous_re.measurable.comp measurable_beurlingMult)).aestronglyMeasurable.mul
            hfw_int.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun ξ => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_of_le_one_left (norm_nonneg _)
            ((Complex.abs_re_le_norm _).trans (norm_beurlingMult_le ξ)))
    · refine Complex.continuous_re.comp (VectorFourier.fourierIntegral_continuous
        Real.continuous_fourierChar continuous_neg_innerL ?_)
      refine hfw_int.norm.mono'
        ((Complex.continuous_ofReal.measurable.comp
          (Complex.continuous_im.measurable.comp measurable_beurlingMult)).aestronglyMeasurable.mul
            hfw_int.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun ξ => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_of_le_one_left (norm_nonneg _)
            ((Complex.abs_im_le_norm _).trans (norm_beurlingMult_le ξ)))
  have hc_u := hcont_piece u hu_supp hu_smooth
  have hc_v := hcont_piece v hv_supp hv_smooth
  have hB_cont : Continuous (beurlingTransform f) := by
    have heq : beurlingTransform f = fun z =>
        ((T_re u z : ℂ) - (T_im v z : ℂ)) + Complex.I * ((T_im u z : ℂ) + (T_re v z : ℂ)) :=
      funext hB_split
    rw [heq]
    have := hc_u.1; have := hc_u.2; have := hc_v.1; have := hc_v.2
    fun_prop
  have hu_le : eLpNorm u (ENNReal.ofReal p) volume ≤ eLpNorm f (ENNReal.ofReal p) volume :=
    eLpNorm_mono_ae hu_smooth.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => Complex.abs_re_le_norm (f z))
  have hv_le : eLpNorm v (ENNReal.ofReal p) volume ≤ eLpNorm f (ENNReal.ofReal p) volume :=
    eLpNorm_mono_ae hv_smooth.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => Complex.abs_im_le_norm (f z))
  have h1 : eLpNorm (T_re u) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (pstar p - 1) * eLpNorm f (ENNReal.ofReal p) volume :=
    (eLpNorm_fourierInv_beurlingMult_re_le hp hu_supp hu_smooth).trans (by gcongr)
  have h2 : eLpNorm (T_im v) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (pstar p - 1) * eLpNorm f (ENNReal.ofReal p) volume :=
    (eLpNorm_fourierInv_beurlingMult_im_le hp hv_supp hv_smooth).trans (by gcongr)
  have h3 : eLpNorm (T_im u) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (pstar p - 1) * eLpNorm f (ENNReal.ofReal p) volume :=
    (eLpNorm_fourierInv_beurlingMult_im_le hp hu_supp hu_smooth).trans (by gcongr)
  have h4 : eLpNorm (T_re v) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (pstar p - 1) * eLpNorm f (ENNReal.ofReal p) volume :=
    (eLpNorm_fourierInv_beurlingMult_re_le hp hv_supp hv_smooth).trans (by gcongr)
  have hβ : 0 ≤ pstar p - 1 := by linarith [one_le_pstar_sub_one hp]
  have htri : ∀ z : ℂ,
      ‖beurlingTransform f z‖ ≤
        ‖T_re u z‖ + ‖T_im v z‖ + ‖T_im u z‖ + ‖T_re v z‖ := by
    intro z
    rw [hB_split z]
    calc
      ‖((T_re u z : ℂ) - (T_im v z : ℂ)) + Complex.I * ((T_im u z : ℂ) + (T_re v z : ℂ))‖
          ≤ ‖(T_re u z : ℂ) - (T_im v z : ℂ)‖ +
              ‖Complex.I * ((T_im u z : ℂ) + (T_re v z : ℂ))‖ := norm_add_le _ _
      _ ≤ (‖(T_re u z : ℂ)‖ + ‖(T_im v z : ℂ)‖) +
            (‖(T_im u z : ℂ)‖ + ‖(T_re v z : ℂ)‖) := by
          rw [norm_mul, Complex.norm_I, one_mul]
          exact add_le_add (norm_sub_le _ _) (norm_add_le _ _)
      _ = ‖T_re u z‖ + ‖T_im v z‖ + ‖T_im u z‖ + ‖T_re v z‖ := by
          simp only [Complex.norm_real]; ring
  have hnorm_sum :
      eLpNorm (fun z : ℂ => ‖T_re u z‖ + ‖T_im v z‖ + ‖T_im u z‖ + ‖T_re v z‖)
        (ENNReal.ofReal p) volume ≤
      eLpNorm (T_re u) (ENNReal.ofReal p) volume +
        eLpNorm (T_im v) (ENNReal.ofReal p) volume +
        eLpNorm (T_im u) (ENNReal.ofReal p) volume +
        eLpNorm (T_re v) (ENNReal.ofReal p) volume := by
    calc
      eLpNorm (fun z : ℂ => (‖T_re u z‖ + ‖T_im v z‖ + ‖T_im u z‖) + ‖T_re v z‖)
          (ENNReal.ofReal p) volume
          ≤ eLpNorm (fun z : ℂ => (‖T_re u z‖ + ‖T_im v z‖) + ‖T_im u z‖)
              (ENNReal.ofReal p) volume +
            eLpNorm (fun z : ℂ => ‖T_re v z‖) (ENNReal.ofReal p) volume :=
          eLpNorm_add_le hp1
      _ ≤ (eLpNorm (fun z : ℂ => ‖T_re u z‖ + ‖T_im v z‖) (ENNReal.ofReal p) volume +
            eLpNorm (fun z : ℂ => ‖T_im u z‖) (ENNReal.ofReal p) volume) +
            eLpNorm (fun z : ℂ => ‖T_re v z‖) (ENNReal.ofReal p) volume :=
          add_le_add (eLpNorm_add_le hp1) le_rfl
      _ ≤ ((eLpNorm (fun z : ℂ => ‖T_re u z‖) (ENNReal.ofReal p) volume +
            eLpNorm (fun z : ℂ => ‖T_im v z‖) (ENNReal.ofReal p) volume) +
            eLpNorm (fun z : ℂ => ‖T_im u z‖) (ENNReal.ofReal p) volume) +
            eLpNorm (fun z : ℂ => ‖T_re v z‖) (ENNReal.ofReal p) volume :=
          add_le_add (add_le_add (eLpNorm_add_le hp1) le_rfl) le_rfl
      _ = _ := by
          rw [eLpNorm_norm _ hc_u.1.aestronglyMeasurable,
            eLpNorm_norm _ hc_v.2.aestronglyMeasurable,
            eLpNorm_norm _ hc_u.2.aestronglyMeasurable,
            eLpNorm_norm _ hc_v.1.aestronglyMeasurable]
  calc
    eLpNorm (beurlingTransform f) (ENNReal.ofReal p) volume
        ≤ eLpNorm (fun z : ℂ => ‖T_re u z‖ + ‖T_im v z‖ + ‖T_im u z‖ + ‖T_re v z‖)
            (ENNReal.ofReal p) volume :=
          eLpNorm_mono_real hB_cont.aestronglyMeasurable htri
    _ ≤ eLpNorm (T_re u) (ENNReal.ofReal p) volume +
          eLpNorm (T_im v) (ENNReal.ofReal p) volume +
          eLpNorm (T_im u) (ENNReal.ofReal p) volume +
          eLpNorm (T_re v) (ENNReal.ofReal p) volume := hnorm_sum
    _ ≤ ENNReal.ofReal (pstar p - 1) * eLpNorm f (ENNReal.ofReal p) volume +
          ENNReal.ofReal (pstar p - 1) * eLpNorm f (ENNReal.ofReal p) volume +
          ENNReal.ofReal (pstar p - 1) * eLpNorm f (ENNReal.ofReal p) volume +
          ENNReal.ofReal (pstar p - 1) * eLpNorm f (ENNReal.ofReal p) volume :=
          add_le_add (add_le_add (add_le_add h1 h2) h3) h4
    _ = ENNReal.ofReal (4 * (pstar p - 1)) * eLpNorm f (ENNReal.ofReal p) volume := by
          rw [show (4 : ℝ) * (pstar p - 1) =
              ((pstar p - 1) + (pstar p - 1)) + ((pstar p - 1) + (pstar p - 1)) by ring,
            ENNReal.ofReal_add (by linarith) (by linarith),
            ENNReal.ofReal_add hβ hβ]
          ring

/-! ## Section 4: Extension to `L^p`, maximal truncation bounds, and main theorems -/

private lemma beurlingTransform_continuous_of_smooth {f : ℂ → ℂ}
    (hf_supp : HasCompactSupport f) (hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f) :
    Continuous (beurlingTransform f) := by
  let hf_sch : SchwartzMap ℂ ℂ := hf_supp.toSchwartzMap hf_smooth
  have hf_int : Integrable f := hf_sch.integrable (μ := volume)
  have hff_int : Integrable (𝓕 f) := by
    let s : SchwartzMap ℂ ℂ := 𝓕 hf_sch
    have h := s.integrable (μ := volume)
    have heq : (⇑s : ℂ → ℂ) = 𝓕 f := rfl
    rwa [heq] at h
  have heq : beurlingTransform f = 𝓕⁻ (fun ξ => beurlingMult ξ * 𝓕 f ξ) :=
    funext (beurlingTransform_eq_fourierInv_of_fourier_integrable hf_smooth.continuous
      hf_int hff_int)
  rw [heq]
  refine VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    continuous_neg_innerL ?_
  refine hff_int.norm.mono'
    (measurable_beurlingMult.aestronglyMeasurable.mul hff_int.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ξ => by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_beurlingMult_le ξ))

private lemma memLp_beurlingTransform_of_smooth {p : ℝ} (hp : 1 < p) {f : ℂ → ℂ}
    (hf_supp : HasCompactSupport f) (hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f) :
    MemLp (beurlingTransform f) (ENNReal.ofReal p) volume := by
  have hf_mem : MemLp f (ENNReal.ofReal p) volume :=
    hf_smooth.continuous.memLp_of_hasCompactSupport hf_supp
  refine lt_of_le_of_lt (eLpNorm_beurlingTransform_le_of_smooth hp hf_supp hf_smooth) ?_
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf_mem.eLpNorm_lt_top

private lemma beurlingTransform_add_of_smooth {f g : ℂ → ℂ}
    (hf_supp : HasCompactSupport f) (hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f)
    (hg_supp : HasCompactSupport g) (hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g) (z : ℂ) :
    beurlingTransform (f + g) z = beurlingTransform f z + beurlingTransform g z := by
  let hf_sch : SchwartzMap ℂ ℂ := hf_supp.toSchwartzMap hf_smooth
  let hg_sch : SchwartzMap ℂ ℂ := hg_supp.toSchwartzMap hg_smooth
  have hf_int : Integrable f := hf_sch.integrable (μ := volume)
  have hg_int : Integrable g := hg_sch.integrable (μ := volume)
  have hff_int : Integrable (𝓕 f) := by
    let s : SchwartzMap ℂ ℂ := 𝓕 hf_sch
    have h := s.integrable (μ := volume)
    have heq : (⇑s : ℂ → ℂ) = 𝓕 f := rfl
    rwa [heq] at h
  have hfg_int : Integrable (𝓕 g) := by
    let s : SchwartzMap ℂ ℂ := 𝓕 hg_sch
    have h := s.integrable (μ := volume)
    have heq : (⇑s : ℂ → ℂ) = 𝓕 g := rfl
    rwa [heq] at h
  have h1 := tendsto_beurlingTrunc_of_fourier_integrable hf_smooth.continuous hf_int hff_int z
  have h2 := tendsto_beurlingTrunc_of_fourier_integrable hg_smooth.continuous hg_int hfg_int z
  have hsum : Tendsto (fun ε : ℝ => beurlingTrunc ε (f + g) z) (𝓝[Set.Ioi 0] 0)
      (𝓝 (beurlingTransform f z + beurlingTransform g z)) := by
    unfold beurlingTransform
    rw [h1.limUnder_eq, h2.limUnder_eq]
    refine (h1.add h2).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hmeas_out : MeasurableSet {w : ℂ | ε < ‖w - z‖} :=
      (isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const)))
        |>.measurableSet
    have hint_k : ∀ {h : ℂ → ℂ}, Continuous h → Integrable h →
        IntegrableOn (fun w : ℂ => h w / (z - w) ^ 2) {w : ℂ | ε < ‖w - z‖} := by
      intro h hh_cont hh_int
      refine (hh_int.norm.const_mul (1 / ε ^ 2)).integrableOn.mono'
        (hh_cont.measurable.div
          ((continuous_const.sub continuous_id).pow 2).measurable).aestronglyMeasurable.restrict ?_
      filter_upwards [ae_restrict_mem hmeas_out] with w hw
      have hne : ε < ‖z - w‖ := by rwa [norm_sub_rev]
      have hpos : 0 < ‖z - w‖ := hε.trans hne
      rw [norm_div, norm_pow, one_div_mul_eq_div]
      gcongr
    unfold beurlingTrunc
    have heq_int : (∫ w in {w : ℂ | ε < ‖w - z‖}, (f + g) w / (z - w) ^ 2) =
        (∫ w in {w : ℂ | ε < ‖w - z‖}, f w / (z - w) ^ 2) +
        (∫ w in {w : ℂ | ε < ‖w - z‖}, g w / (z - w) ^ 2) := by
      have hsplit : (fun w : ℂ => (f + g) w / (z - w) ^ 2) =
          fun w => f w / (z - w) ^ 2 + g w / (z - w) ^ 2 := by
        funext w; simp [add_div]
      rw [hsplit, integral_add (hint_k hf_smooth.continuous hf_int)
        (hint_k hg_smooth.continuous hg_int)]
    rw [heq_int, mul_add]
  exact hsum.limUnder_eq

private lemma beurlingTransform_smul_of_smooth {f : ℂ → ℂ} (c : ℂ)
    (hf_supp : HasCompactSupport f) (hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f) (z : ℂ) :
    beurlingTransform (c • f) z = c * beurlingTransform f z := by
  let hf_sch : SchwartzMap ℂ ℂ := hf_supp.toSchwartzMap hf_smooth
  have hf_int : Integrable f := hf_sch.integrable (μ := volume)
  have hff_int : Integrable (𝓕 f) := by
    let s : SchwartzMap ℂ ℂ := 𝓕 hf_sch
    have h := s.integrable (μ := volume)
    have heq : (⇑s : ℂ → ℂ) = 𝓕 f := rfl
    rwa [heq] at h
  have h1 := tendsto_beurlingTrunc_of_fourier_integrable hf_smooth.continuous hf_int hff_int z
  have hsmul : Tendsto (fun ε : ℝ => beurlingTrunc ε (c • f) z) (𝓝[Set.Ioi 0] 0)
      (𝓝 (c * beurlingTransform f z)) := by
    unfold beurlingTransform
    rw [h1.limUnder_eq]
    refine (h1.const_mul c).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε _
    unfold beurlingTrunc
    have hsplit : (fun w : ℂ => (c • f) w / (z - w) ^ 2) =
        fun w => c * (f w / (z - w) ^ 2) := by
      funext w; simp [mul_div_assoc]
    rw [hsplit, integral_const_mul]
    ring
  exact hsmul.limUnder_eq

/- Submodule of `Lp ℂ (ofReal p) volume` represented by smooth compactly supported functions. -/
private def smoothSubmodule (p : ℝ) :
    Submodule ℂ (Lp ℂ (ENNReal.ofReal p) (volume : Measure ℂ)) where
  carrier := {F | ∃ f : ℂ → ℂ, F =ᵐ[volume] f ∧ HasCompactSupport f ∧ ContDiff ℝ (⊤ : ℕ∞) f}
  zero_mem' := ⟨0, Lp.coeFn_zero _ _ _, HasCompactSupport.zero, contDiff_const⟩
  add_mem' := by
    rintro F G ⟨f, hf, hf1, hf2⟩ ⟨g, hg, hg1, hg2⟩
    refine ⟨f + g, ?_, hf1.add hg1, hf2.add hg2⟩
    filter_upwards [Lp.coeFn_add F G, hf, hg] with z hadd hfz hgz
    change ((F + G : Lp ℂ (ENNReal.ofReal p) (volume : Measure ℂ)) : ℂ → ℂ) z = (f + g) z
    rw [hadd, Pi.add_apply, hfz, hgz, Pi.add_apply]
  smul_mem' := by
    rintro c F ⟨f, hf, hf1, hf2⟩
    refine ⟨c • f, ?_, hf1.smul_left, hf2.const_smul c⟩
    filter_upwards [Lp.coeFn_smul c F, hf] with z hsm hfz
    change ((c • F : Lp ℂ (ENNReal.ofReal p) (volume : Measure ℂ)) : ℂ → ℂ) z = (c • f) z
    rw [hsm, Pi.smul_apply, hfz, Pi.smul_apply]

private lemma denseRange_smoothSubmodule_subtypeL {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] :
    DenseRange (smoothSubmodule p).subtypeL := by
  have hdense := MeasureTheory.Lp.dense_hasCompactSupport_contDiff
    (E := ℂ) (F := ℂ) (μ := volume) (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top
  intro F
  have hmem := hdense F
  have hset : Set.range (smoothSubmodule p).subtypeL =
      {f : Lp ℂ (ENNReal.ofReal p) (volume : Measure ℂ) |
        ∃ g : ℂ → ℂ, f =ᵐ[volume] g ∧ HasCompactSupport g ∧ ContDiff ℝ (⊤ : ℕ∞) g} := by
    ext G
    constructor
    · rintro ⟨⟨x, hx⟩, rfl⟩; exact hx
    · intro hG; exact ⟨⟨G, hG⟩, rfl⟩
  rw [hset]
  exact hmem

/- Linear map implementing `beurlingTransform` on the dense smooth submodule of `L^p(ℂ)`. -/
private def beurlingOnSmoothLM {p : ℝ} (hp : 1 < p) :
    smoothSubmodule p →ₗ[ℂ] Lp ℂ (ENNReal.ofReal p) (volume : Measure ℂ) where
  toFun x :=
    (memLp_beurlingTransform_of_smooth hp
      (Classical.choose_spec x.2).2.1 (Classical.choose_spec x.2).2.2).toLp
      (beurlingTransform (Classical.choose x.2))
  map_add' x y := by
    let rx := Classical.choose x.2
    let ry := Classical.choose y.2
    let rxy := Classical.choose (x + y).2
    have hrx_ae : (x.1 : ℂ → ℂ) =ᵐ[volume] rx := (Classical.choose_spec x.2).1
    have hrx_supp : HasCompactSupport rx := (Classical.choose_spec x.2).2.1
    have hrx_sm : ContDiff ℝ (⊤ : ℕ∞) rx := (Classical.choose_spec x.2).2.2
    have hry_ae : (y.1 : ℂ → ℂ) =ᵐ[volume] ry := (Classical.choose_spec y.2).1
    have hry_supp : HasCompactSupport ry := (Classical.choose_spec y.2).2.1
    have hry_sm : ContDiff ℝ (⊤ : ℕ∞) ry := (Classical.choose_spec y.2).2.2
    have hrxy_ae : ((x + y).1 : ℂ → ℂ) =ᵐ[volume] rxy := (Classical.choose_spec (x + y).2).1
    have hrxy_supp : HasCompactSupport rxy := (Classical.choose_spec (x + y).2).2.1
    have hrxy_sm : ContDiff ℝ (⊤ : ℕ∞) rxy := (Classical.choose_spec (x + y).2).2.2
    have hEq : rxy = rx + ry := by
      have hae : rxy =ᵐ[volume] rx + ry := by
        filter_upwards [hrxy_ae, Lp.coeFn_add x.1 y.1, hrx_ae, hry_ae] with z h1 h2 h3 h4
        rw [← h1]
        change ((x.1 + y.1 : Lp ℂ (ENNReal.ofReal p) volume) : ℂ → ℂ) z = rx z + ry z
        rw [h2, Pi.add_apply, h3, h4]
      exact (hrxy_sm.continuous.ae_eq_iff_eq volume
        (hrx_sm.continuous.add hry_sm.continuous)).mp hae
    have hmx := memLp_beurlingTransform_of_smooth hp hrx_supp hrx_sm
    have hmy := memLp_beurlingTransform_of_smooth hp hry_supp hry_sm
    have hmxy := memLp_beurlingTransform_of_smooth hp hrxy_supp hrxy_sm
    apply Lp.ext
    filter_upwards [hmxy.coeFn_toLp,
      Lp.coeFn_add (hmx.toLp (beurlingTransform rx)) (hmy.toLp (beurlingTransform ry)),
      hmx.coeFn_toLp, hmy.coeFn_toLp] with z h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, h3, h4, hEq]
    exact beurlingTransform_add_of_smooth hrx_supp hrx_sm hry_supp hry_sm z
  map_smul' c x := by
    let rx := Classical.choose x.2
    let rcx := Classical.choose (c • x).2
    have hrx_ae : (x.1 : ℂ → ℂ) =ᵐ[volume] rx := (Classical.choose_spec x.2).1
    have hrx_supp : HasCompactSupport rx := (Classical.choose_spec x.2).2.1
    have hrx_sm : ContDiff ℝ (⊤ : ℕ∞) rx := (Classical.choose_spec x.2).2.2
    have hrcx_ae : ((c • x).1 : ℂ → ℂ) =ᵐ[volume] rcx := (Classical.choose_spec (c • x).2).1
    have hrcx_supp : HasCompactSupport rcx := (Classical.choose_spec (c • x).2).2.1
    have hrcx_sm : ContDiff ℝ (⊤ : ℕ∞) rcx := (Classical.choose_spec (c • x).2).2.2
    have hEq : rcx = c • rx := by
      have hae : rcx =ᵐ[volume] c • rx := by
        filter_upwards [hrcx_ae, Lp.coeFn_smul c x.1, hrx_ae] with z h1 h2 h3
        rw [← h1]
        change ((c • x.1 : Lp ℂ (ENNReal.ofReal p) volume) : ℂ → ℂ) z = c • rx z
        rw [h2, Pi.smul_apply, h3]
      exact (hrcx_sm.continuous.ae_eq_iff_eq volume
        (hrx_sm.continuous.const_smul c)).mp hae
    have hmx := memLp_beurlingTransform_of_smooth hp hrx_supp hrx_sm
    have hmcx := memLp_beurlingTransform_of_smooth hp hrcx_supp hrcx_sm
    apply Lp.ext
    filter_upwards [hmcx.coeFn_toLp,
      Lp.coeFn_smul c (hmx.toLp (beurlingTransform rx)), hmx.coeFn_toLp] with z h1 h2 h3
    rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, hEq, smul_eq_mul]
    exact beurlingTransform_smul_of_smooth c hrx_supp hrx_sm z

private lemma norm_beurlingOnSmoothLM_le {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (x : smoothSubmodule p) :
    ‖beurlingOnSmoothLM hp x‖ ≤ 4 * (pstar p - 1) * ‖x‖ := by
  let rx := Classical.choose x.2
  have hrx_ae : (x.1 : ℂ → ℂ) =ᵐ[volume] rx := (Classical.choose_spec x.2).1
  have hrx_supp : HasCompactSupport rx := (Classical.choose_spec x.2).2.1
  have hrx_sm : ContDiff ℝ (⊤ : ℕ∞) rx := (Classical.choose_spec x.2).2.2
  have hC0 : 0 ≤ 4 * (pstar p - 1) := by linarith [one_le_pstar_sub_one hp]
  have hle := eLpNorm_beurlingTransform_le_of_smooth hp hrx_supp hrx_sm
  have hmemB := memLp_beurlingTransform_of_smooth hp hrx_supp hrx_sm
  have hmemR : MemLp rx (ENNReal.ofReal p) volume :=
    hrx_sm.continuous.memLp_of_hasCompactSupport hrx_supp
  rw [Lp.norm_def, show ‖x‖ = (eLpNorm rx (ENNReal.ofReal p) volume).toReal from by
    change ‖x.1‖ = _
    rw [Lp.norm_def, eLpNorm_congr_ae hrx_ae]]
  have htoLp_eq : eLpNorm ((beurlingOnSmoothLM hp x : Lp ℂ (ENNReal.ofReal p) volume) : ℂ → ℂ)
      (ENNReal.ofReal p) volume = eLpNorm (beurlingTransform rx) (ENNReal.ofReal p) volume :=
    eLpNorm_congr_ae hmemB.coeFn_toLp
  rw [htoLp_eq]
  have htoReal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hmemR.eLpNorm_ne_top) hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC0] at htoReal

/- Continuous linear extension of `beurlingTransform` from `C_c^∞(ℂ, ℂ)` to `L^p(ℂ)`. -/
private def beurlingOnSmoothCLM {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)] :
    smoothSubmodule p →L[ℂ] Lp ℂ (ENNReal.ofReal p) (volume : Measure ℂ) :=
  (beurlingOnSmoothLM hp).mkContinuous (4 * (pstar p - 1)) (norm_beurlingOnSmoothLM_le hp)

private def beurlingLp {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)] :
    Lp ℂ (ENNReal.ofReal p) (volume : Measure ℂ) →L[ℂ]
      Lp ℂ (ENNReal.ofReal p) (volume : Measure ℂ) :=
  (beurlingOnSmoothCLM hp).extend (smoothSubmodule p).subtypeL

private lemma opNorm_beurlingLp_le {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)] :
    ‖beurlingLp hp‖ ≤ 4 * (pstar p - 1) := by
  have hC0 : 0 ≤ 4 * (pstar p - 1) := by linarith [one_le_pstar_sub_one hp]
  have h1 : ‖beurlingOnSmoothCLM hp‖ ≤ 4 * (pstar p - 1) :=
    ContinuousLinearMap.opNorm_le_bound (beurlingOnSmoothCLM hp) hC0 fun x => by
      simpa only [beurlingOnSmoothCLM, LinearMap.mkContinuous_apply] using
        norm_beurlingOnSmoothLM_le hp x
  have h2 : ‖beurlingLp hp‖ ≤ ((1 : NNReal) : ℝ) * ‖beurlingOnSmoothCLM hp‖ :=
    ContinuousLinearMap.opNorm_extend_le (N := (1 : NNReal)) (beurlingOnSmoothCLM hp)
      (denseRange_smoothSubmodule_subtypeL (p := p)) (fun x => by simp)
  simpa using h2.trans (by simpa using h1)

private lemma eLpNorm_beurlingLp_le {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (F : Lp ℂ (ENNReal.ofReal p) (volume : Measure ℂ)) :
    eLpNorm (beurlingLp hp F : ℂ → ℂ) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (4 * (pstar p - 1)) * eLpNorm (F : ℂ → ℂ) (ENNReal.ofReal p) volume := by
  have hC0 : 0 ≤ 4 * (pstar p - 1) := by linarith [one_le_pstar_sub_one hp]
  have hnorm : ‖beurlingLp hp F‖ ≤ (4 * (pstar p - 1)) * ‖F‖ :=
    (ContinuousLinearMap.le_opNorm (beurlingLp hp) F).trans
      (mul_le_mul_of_nonneg_right (opNorm_beurlingLp_le hp) (norm_nonneg F))
  rw [Lp.norm_def, Lp.norm_def] at hnorm
  have hne1 : eLpNorm (beurlingLp hp F : ℂ → ℂ) (ENNReal.ofReal p) volume ≠ ⊤ :=
    (Lp.memLp (beurlingLp hp F)).eLpNorm_ne_top
  have hne2 : eLpNorm (F : ℂ → ℂ) (ENNReal.ofReal p) volume ≠ ⊤ :=
    (Lp.memLp F).eLpNorm_ne_top
  rw [← ENNReal.ofReal_toReal hne1, ← ENNReal.ofReal_toReal hne2, ← ENNReal.ofReal_mul hC0]
  exact ENNReal.ofReal_le_ofReal hnorm

private lemma beurlingLp_smooth_ae_eq {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    {f : ℂ → ℂ} (hf_supp : HasCompactSupport f) (hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f) :
    (beurlingLp hp
      ((hf_smooth.continuous.memLp_of_hasCompactSupport hf_supp).toLp f) : ℂ → ℂ) =ᵐ[volume]
      beurlingTransform f := by
  have hf_mem : MemLp f (ENNReal.ofReal p) volume :=
    hf_smooth.continuous.memLp_of_hasCompactSupport hf_supp
  let x : smoothSubmodule p :=
    ⟨hf_mem.toLp f, ⟨f, hf_mem.coeFn_toLp, hf_supp, hf_smooth⟩⟩
  have hext : beurlingLp hp (hf_mem.toLp f) = beurlingOnSmoothLM hp x := by
    have h1 : beurlingLp hp ((smoothSubmodule p).subtypeL x) = beurlingOnSmoothCLM hp x :=
      ContinuousLinearMap.extend_eq (beurlingOnSmoothCLM hp)
        (denseRange_smoothSubmodule_subtypeL (p := p)) (IsUniformInducing.mk rfl) x
    simpa only [beurlingOnSmoothCLM, LinearMap.mkContinuous_apply, Submodule.subtypeL_apply]
      using h1
  rw [hext]
  let rep_x : ℂ → ℂ := Classical.choose x.2
  have hrep_ae : (x.1 : ℂ → ℂ) =ᵐ[volume] rep_x := (Classical.choose_spec x.2).1
  have hrep_supp : HasCompactSupport rep_x := (Classical.choose_spec x.2).2.1
  have hrep_smooth : ContDiff ℝ (⊤ : ℕ∞) rep_x := (Classical.choose_spec x.2).2.2
  have hEq : rep_x = f := by
    have hae : rep_x =ᵐ[volume] f := hrep_ae.symm.trans hf_mem.coeFn_toLp
    exact (hrep_smooth.continuous.ae_eq_iff_eq volume hf_smooth.continuous).mp hae
  have hcoe := (memLp_beurlingTransform_of_smooth hp hrep_supp hrep_smooth).coeFn_toLp
  filter_upwards [hcoe] with z hz
  change ((memLp_beurlingTransform_of_smooth hp hrep_supp hrep_smooth).toLp
    (beurlingTransform rep_x) : ℂ → ℂ) z = beurlingTransform f z
  rw [hz, hEq]

/-! ### Centered 2D Hardy–Littlewood maximal function and weak-type `(1, 1)` / `(p, p)` bounds -/

/- Radius-truncated centered Hardy–Littlewood maximal function on `ℂ`. -/
private def hlMaxR (R : ℝ) (g : ℂ → ℝ≥0∞) (z : ℂ) : ℝ≥0∞ :=
  ⨆ r ∈ Set.Ioc (0 : ℝ) R, (volume (Metric.ball z r))⁻¹ * ∫⁻ w in Metric.ball z r, g w

/- Centered Hardy–Littlewood maximal function on `ℂ`. -/
private def hlMax (g : ℂ → ℝ≥0∞) (z : ℂ) : ℝ≥0∞ :=
  ⨆ r ∈ Set.Ioi (0 : ℝ), (volume (Metric.ball z r))⁻¹ * ∫⁻ w in Metric.ball z r, g w

private lemma weak_type_one_hlMaxR (R : ℝ) (g : ℂ → ℝ≥0∞) {t : ℝ≥0∞}
    (_ht0 : 0 < t) (_ht_top : t ≠ ⊤) :
    t * volume {z : ℂ | t < hlMaxR R g z} ≤ 25 * ∫⁻ w : ℂ, g w := by
  let E : Set ℂ := {z : ℂ | t < hlMaxR R g z}
  have hex : ∀ z : ℂ, z ∈ E → ∃ r : ℝ, r ∈ Set.Ioc (0 : ℝ) R ∧
      t * volume (Metric.ball z r) ≤ ∫⁻ w in Metric.ball z r, g w := by
    intro z hz
    have hlt : t < ⨆ r ∈ Set.Ioc (0 : ℝ) R,
        (volume (Metric.ball z r))⁻¹ * ∫⁻ w in Metric.ball z r, g w := hz
    obtain ⟨r, hrt⟩ := lt_iSup_iff.mp hlt
    obtain ⟨hr_mem, hrt'⟩ := lt_iSup_iff.mp hrt
    refine ⟨r, hr_mem, ?_⟩
    have hvol_pos : 0 < volume (Metric.ball z r) := by
      rw [Complex.volume_ball]
      exact ENNReal.mul_pos (pow_ne_zero 2 (ENNReal.ofReal_pos.mpr hr_mem.1).ne')
        (ENNReal.coe_ne_zero.mpr NNReal.pi_ne_zero)
    have hvol_top : volume (Metric.ball z r) ≠ ⊤ := by
      rw [Complex.volume_ball]
      exact ENNReal.mul_ne_top (by finiteness) (by simp)
    have hle := mul_le_mul' (le_refl (volume (Metric.ball z r))) hrt'.le
    rw [← mul_assoc, ENNReal.mul_inv_cancel hvol_pos.ne' hvol_top, one_mul] at hle
    rwa [mul_comm] at hle
  choose r hr_mem hr_ineq using fun z : E => hex z.1 z.2
  let r' : ℂ → ℝ := fun z => if hz : z ∈ E then r ⟨z, hz⟩ else 0
  have hr'_le : ∀ z ∈ E, r' z ≤ R := fun z hz => by simp [r', hz, (hr_mem ⟨z, hz⟩).2]
  have hr'_pos : ∀ z ∈ E, 0 < r' z := fun z hz => by simp [r', hz, (hr_mem ⟨z, hz⟩).1]
  have hr'_ineq : ∀ z ∈ E, t * volume (Metric.ball z (r' z)) ≤
      ∫⁻ w in Metric.ball z (r' z), g w := fun z hz => by
    simp only [r', hz, ↓reduceDIte]
    exact hr_ineq ⟨z, hz⟩
  obtain ⟨u, huE, hu_disj, hu_cov⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_ball E id r' R hr'_le 5 (by norm_num)
  have hu_count : u.Countable := by
    refine hu_disj.countable_of_isOpen (fun b _ => Metric.isOpen_ball) fun b hb => ?_
    exact ⟨b, Metric.mem_ball_self (hr'_pos b (huE hb))⟩
  have hE_sub : E ⊆ ⋃ b ∈ u, Metric.ball b (5 * r' b) := by
    intro z hz
    obtain ⟨b, hbu, hsub⟩ := hu_cov z hz
    exact Set.mem_biUnion hbu (hsub (Metric.mem_ball_self (hr'_pos z hz)))
  have : Countable u := hu_count.to_subtype
  have hvol5 : ∀ b ∈ u, volume (Metric.ball b (5 * r' b)) = 25 * volume (Metric.ball b (r' b)) := by
    intro b hb
    rw [Complex.volume_ball, Complex.volume_ball, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 5),
      mul_pow]
    have h25 : (ENNReal.ofReal 5) ^ 2 = 25 := by norm_num
    rw [h25, mul_assoc]
  have hdisj_sub : Pairwise (Function.onFun Disjoint fun b : u => Metric.ball b.1 (r' b.1)) := by
    intro a b hab
    exact hu_disj a.2 b.2 (Subtype.coe_ne_coe.mpr hab)
  calc
    t * volume E
        ≤ t * volume (⋃ b ∈ u, Metric.ball b (5 * r' b)) := mul_le_mul' le_rfl (measure_mono hE_sub)
    _ = t * volume (⋃ b : u, Metric.ball b.1 (5 * r' b.1)) := by rw [Set.biUnion_eq_iUnion]
    _ ≤ t * ∑' b : u, volume (Metric.ball b.1 (5 * r' b.1)) :=
          mul_le_mul' le_rfl (measure_iUnion_le _)
    _ = ∑' b : u, t * volume (Metric.ball b.1 (5 * r' b.1)) := by rw [ENNReal.tsum_mul_left]
    _ = ∑' b : u, 25 * (t * volume (Metric.ball b.1 (r' b.1))) := by
          refine tsum_congr fun b => ?_
          rw [hvol5 b.1 b.2]; ring
    _ = 25 * ∑' b : u, t * volume (Metric.ball b.1 (r' b.1)) := by rw [ENNReal.tsum_mul_left]
    _ ≤ 25 * ∑' b : u, ∫⁻ w in Metric.ball b.1 (r' b.1), g w :=
          mul_le_mul' le_rfl (tsum_le_tsum fun b => hr'_ineq b.1 (huE b.2))
    _ = 25 * ∫⁻ w in (⋃ b : u, Metric.ball b.1 (r' b.1)), g w := by
          rw [lintegral_iUnion (fun b => Metric.isOpen_ball.measurableSet) hdisj_sub]
    _ ≤ 25 * ∫⁻ w : ℂ, g w :=
          mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _)

private lemma weak_type_one_hlMax (g : ℂ → ℝ≥0∞) {t : ℝ≥0∞} (ht0 : 0 < t) (ht_top : t ≠ ⊤) :
    t * volume {z : ℂ | t < hlMax g z} ≤ 25 * ∫⁻ w : ℂ, g w := by
  let A : ℕ → Set ℂ := fun n => {z : ℂ | t < hlMaxR ((n : ℝ) + 1) g z}
  have hmono : Monotone A := by
    intro m n hmn z hz
    have hz' : t < hlMaxR ((m : ℝ) + 1) g z := hz
    refine lt_of_lt_of_le hz' ?_
    refine iSup₂_le fun r hr => ?_
    have hr' : r ∈ Set.Ioc (0 : ℝ) ((n : ℝ) + 1) :=
      ⟨hr.1, hr.2.trans (by have : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn; linarith)⟩
    exact le_iSup₂_of_le r hr' le_rfl
  have hunion : {z : ℂ | t < hlMax g z} = ⋃ n : ℕ, A n := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, A, hlMax, hlMaxR]
    constructor
    · intro hz
      obtain ⟨r, hrt⟩ := lt_iSup_iff.mp hz
      obtain ⟨hr0, hrt'⟩ := lt_iSup_iff.mp hrt
      obtain ⟨n, hn⟩ := exists_nat_gt r
      refine ⟨n, lt_of_lt_of_le hrt' ?_⟩
      exact le_iSup₂_of_le r ⟨hr0, by linarith⟩ le_rfl
    · rintro ⟨n, hz⟩
      obtain ⟨r, hrt⟩ := lt_iSup_iff.mp hz
      obtain ⟨hr_mem, hrt'⟩ := lt_iSup_iff.mp hrt
      exact lt_of_lt_of_le hrt' (le_iSup₂_of_le r hr_mem.1 le_rfl)
  rw [hunion, hmono.measure_iUnion, ENNReal.mul_iSup]
  exact iSup_le fun n => weak_type_one_hlMaxR ((n : ℝ) + 1) g ht0 ht_top

private lemma hlMax_rpow_le {p : ℝ} (hp : 1 < p) (g : ℂ → ℝ≥0∞) (hg : AEMeasurable g volume)
    (z : ℂ) : (hlMax g z) ^ p ≤ hlMax (fun w => (g w) ^ p) z := by
  have hp0 : 0 < p := by linarith
  have hpq : p.HolderConjugate (p / (p - 1)) := Real.holderConjugate_iff.mpr
    ⟨hp, by field_simp [show p - 1 ≠ 0 by linarith]; ring⟩
  have hball_le : ∀ r : ℝ, 0 < r →
      ((volume (Metric.ball z r))⁻¹ * ∫⁻ w in Metric.ball z r, g w) ^ p ≤
        (volume (Metric.ball z r))⁻¹ * ∫⁻ w in Metric.ball z r, (g w) ^ p := by
    intro r hr
    have hvol_pos : 0 < volume (Metric.ball z r) := by
      rw [Complex.volume_ball]
      exact ENNReal.mul_pos (pow_ne_zero 2 (ENNReal.ofReal_pos.mpr hr).ne')
        (ENNReal.coe_ne_zero.mpr NNReal.pi_ne_zero)
    have hvol_top : volume (Metric.ball z r) ≠ ⊤ := by
      rw [Complex.volume_ball]
      exact ENNReal.mul_ne_top (by finiteness) (by simp)
    let μB : Measure ℂ := (volume (Metric.ball z r))⁻¹ • volume.restrict (Metric.ball z r)
    have hμB_univ : μB Set.univ = 1 := by
      simp only [μB, smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
      exact ENNReal.inv_mul_cancel hvol_pos.ne' hvol_top
    have hg_meas : AEMeasurable g μB :=
      (hg.restrict).smul_measure _
    have hhol := ENNReal.lintegral_mul_le_Lp_mul_Lq μB hpq hg_meas
      (aemeasurable_const (b := (1 : ℝ≥0∞)))
    have h1 : (∫⁻ w, g w * 1 ∂μB) =
        (volume (Metric.ball z r))⁻¹ * ∫⁻ w in Metric.ball z r, g w := by
      simp [μB]
    have h2 : (∫⁻ w, (1 : ℝ≥0∞) ^ (p / (p - 1)) ∂μB) ^ (1 / (p / (p - 1))) = 1 := by
      simp [hμB_univ]
    have h3 : (∫⁻ w, g w ^ p ∂μB) =
        (volume (Metric.ball z r))⁻¹ * ∫⁻ w in Metric.ball z r, g w ^ p := by
      simp [μB]
    simp only [Pi.mul_apply] at hhol
    rw [h1, h2, h3, mul_one] at hhol
    calc
      ((volume (Metric.ball z r))⁻¹ * ∫⁻ w in Metric.ball z r, g w) ^ p
          ≤ (((volume (Metric.ball z r))⁻¹ * ∫⁻ w in Metric.ball z r, g w ^ p) ^ (1 / p)) ^ p :=
            ENNReal.rpow_le_rpow hhol hp0.le
      _ = (volume (Metric.ball z r))⁻¹ * ∫⁻ w in Metric.ball z r, g w ^ p := by
            rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
  have hle_sup : hlMax g z ≤ (hlMax (fun w => g w ^ p) z) ^ (1 / p) := by
    refine iSup₂_le fun r hr => ?_
    have h1 : ((volume (Metric.ball z r))⁻¹ * ∫⁻ w in Metric.ball z r, g w) ^ p ≤
        hlMax (fun w => g w ^ p) z :=
      (hball_le r hr).trans (le_iSup₂_of_le r hr le_rfl)
    calc
      (volume (Metric.ball z r))⁻¹ * ∫⁻ w in Metric.ball z r, g w
          = (((volume (Metric.ball z r))⁻¹ * ∫⁻ w in Metric.ball z r, g w) ^ p) ^ (1 / p) := by
            rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
      _ ≤ (hlMax (fun w => g w ^ p) z) ^ (1 / p) := ENNReal.rpow_le_rpow h1 (by positivity)
  calc
    (hlMax g z) ^ p ≤ ((hlMax (fun w => g w ^ p) z) ^ (1 / p)) ^ p :=
          ENNReal.rpow_le_rpow hle_sup hp0.le
    _ = hlMax (fun w => g w ^ p) z := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]

private lemma weak_type_p_hlMax {p : ℝ} (hp : 1 < p) (g : ℂ → ℝ≥0∞)
    (hg : AEMeasurable g volume) {t : ℝ≥0∞} (ht0 : 0 < t) (ht_top : t ≠ ⊤) :
    t ^ p * volume {z : ℂ | t < hlMax g z} ≤ 25 * ∫⁻ w : ℂ, g w ^ p := by
  have hp0 : 0 < p := by linarith
  have htp0 : 0 < t ^ p := ENNReal.rpow_pos ht0 ht_top
  have htp_top : t ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp0.le ht_top
  have hsub : {z : ℂ | t < hlMax g z} ⊆ {z : ℂ | t ^ p < hlMax (fun w => g w ^ p) z} := by
    intro z hz
    have hlt : t ^ p < (hlMax g z) ^ p := ENNReal.rpow_lt_rpow hz hp0
    exact lt_of_lt_of_le hlt (hlMax_rpow_le hp g hg z)
  exact (mul_le_mul' le_rfl (measure_mono hsub)).trans
    (weak_type_one_hlMax (fun w => g w ^ p) htp0 htp_top)

/-! ### Integrability of truncated Beurling integrals on `L^p` and Cotlar's inequality -/

private lemma lintegral_inv_sq_rpow_outside_lt_top {q ε : ℝ} (hq : 1 < q) (hε : 0 < ε) (z : ℂ) :
    (∫⁻ w in {w : ℂ | ε < ‖w - z‖}, ‖(z - w) ^ 2‖ₑ⁻¹ ^ q) < ∞ := by
  have hq0 : 0 < q := by linarith
  have hmp : MeasurePreserving (fun u : ℂ => u + z) volume volume :=
    measurePreserving_add_right volume z
  have hpre : (fun u : ℂ => u + z) ⁻¹' {w : ℂ | ε < ‖w - z‖} = {u : ℂ | ε < ‖u‖} := by
    ext u; simp
  have htr : (∫⁻ w in {w : ℂ | ε < ‖w - z‖}, ‖(z - w) ^ 2‖ₑ⁻¹ ^ q) =
      ∫⁻ u in {u : ℂ | ε < ‖u‖}, ‖u ^ 2‖ₑ⁻¹ ^ q := by
    have hcomp := hmp.setLIntegral_comp_preimage_emb (measurableEmbedding_addRight z)
      (fun w : ℂ => ‖(z - w) ^ 2‖ₑ⁻¹ ^ q) {w : ℂ | ε < ‖w - z‖}
    rw [hpre] at hcomp
    rw [← hcomp]
    refine setLIntegral_congr_fun (isOpen_lt continuous_const continuous_norm).measurableSet
      fun u _ => ?_
    have hsub : z - (u + z) = -u := by ring
    rw [hsub, neg_sq]
  rw [htr]
  let G : ℂ → ℝ≥0∞ := Set.indicator {u : ℂ | ε < ‖u‖} (fun u => ‖u ^ 2‖ₑ⁻¹ ^ q)
  rw [← lintegral_indicator (isOpen_lt continuous_const continuous_norm).measurableSet,
    ← Complex.lintegral_comp_polarCoord_symm G, polarCoord_target]
  simp_rw [smul_eq_mul]
  have hpol :
      (∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal p.1 * G (Complex.polarCoord.symm p)) =
      ∫⁻ p in Set.Ioi ε ×ˢ Set.Ioo (-Real.pi) Real.pi, ENNReal.ofReal (p.1 ^ (1 - 2 * q)) := by
    rw [← lintegral_indicator (measurableSet_Ioi.prod measurableSet_Ioo),
      ← lintegral_indicator (measurableSet_Ioi.prod measurableSet_Ioo)]
    congr 1; funext ⟨r, φ⟩
    by_cases hmem : (r, φ) ∈ Set.Ioi ε ×ˢ Set.Ioo (-Real.pi) Real.pi
    · have hmem0 : (r, φ) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi :=
        ⟨hε.trans hmem.1, hmem.2⟩
      simp only [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem0]
      have hrpos : 0 < r := hε.trans hmem.1
      have hsymm : Complex.polarCoord.symm (r, φ) =
          (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) := by
        rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I, Complex.ofReal_cos,
          Complex.ofReal_sin]
      have hnorm : ‖Complex.polarCoord.symm (r, φ)‖ = r := by
        rw [hsymm, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrpos,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      have hmemG : Complex.polarCoord.symm (r, φ) ∈ {u : ℂ | ε < ‖u‖} := by
        change ε < ‖Complex.polarCoord.symm (r, φ)‖
        rw [hnorm]; exact hmem.1
      simp only [G, Set.indicator_of_mem hmemG]
      have henorm : ‖Complex.polarCoord.symm (r, φ) ^ 2‖ₑ = ENNReal.ofReal (r ^ 2) := by
        rw [← ofReal_norm, norm_pow, hnorm]
      rw [henorm, ← ENNReal.ofReal_inv_of_pos (sq_pos_of_pos hrpos),
        ENNReal.ofReal_rpow_of_pos (inv_pos.mpr (sq_pos_of_pos hrpos)),
        ← ENNReal.ofReal_mul hrpos.le]
      congr 1
      calc
        r * ((r ^ 2)⁻¹) ^ q = r ^ (1 : ℝ) * (r ^ (-2 : ℝ)) ^ q := by
              rw [Real.rpow_one, Real.rpow_neg hrpos.le, Real.rpow_two]
        _ = r ^ (1 : ℝ) * r ^ ((-2 : ℝ) * q) := by rw [← Real.rpow_mul hrpos.le]
        _ = r ^ (1 + (-2 : ℝ) * q) := (Real.rpow_add hrpos _ _).symm
        _ = r ^ (1 - 2 * q) := by congr 1; ring
    · simp only [Set.indicator_of_notMem hmem]
      by_cases hmem0 : (r, φ) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi
      · simp only [Set.indicator_of_mem hmem0]
        have hrpos : 0 < r := hmem0.1
        have hsymm : Complex.polarCoord.symm (r, φ) =
            (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) := by
          rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I, Complex.ofReal_cos,
            Complex.ofReal_sin]
        have hnorm : ‖Complex.polarCoord.symm (r, φ)‖ = r := by
          rw [hsymm, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrpos,
            Complex.norm_exp_ofReal_mul_I, mul_one]
        have hnotG : Complex.polarCoord.symm (r, φ) ∉ {u : ℂ | ε < ‖u‖} := by
          intro h
          apply hmem
          exact ⟨hnorm ▸ h, hmem0.2⟩
        simp only [G, Set.indicator_of_notMem hnotG, mul_zero]
      · simp [Set.indicator_of_notMem hmem0]
  rw [hpol, Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod]
  · simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_neg_eq_add]
    rw [lintegral_mul_const _ (Measurable.ennreal_ofReal (by fun_prop))]
    refine ENNReal.mul_lt_top ?_ (by finiteness)
    have hint : IntegrableOn (fun r : ℝ => r ^ (1 - 2 * q)) (Set.Ioi ε) volume :=
      integrableOn_Ioi_rpow_of_lt (by linarith) hε
    have hfin := hint.hasFiniteIntegral
    have heq : (∫⁻ r in Set.Ioi ε, ENNReal.ofReal (r ^ (1 - 2 * q))) =
        ∫⁻ r in Set.Ioi ε, ‖r ^ (1 - 2 * q)‖ₑ := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (hε.trans hr).le _)]
    rw [heq]
    exact hfin
  · exact (Measurable.ennreal_ofReal ((measurable_fst.pow_const _))).aemeasurable

private lemma integrableOn_beurlingKernel_of_memLp {p ε : ℝ} (hp : 1 < p) (hε : 0 < ε)
    {g : ℂ → ℂ} (hg : MemLp g (ENNReal.ofReal p) volume) (z : ℂ) :
    IntegrableOn (fun w : ℂ => g w / (z - w) ^ 2) {w : ℂ | ε < ‖w - z‖} volume := by
  have hp0 : 0 < p := by linarith
  have hpq : p.HolderConjugate (p / (p - 1)) := Real.holderConjugate_iff.mpr
    ⟨hp, by field_simp [show p - 1 ≠ 0 by linarith]; ring⟩
  have hmeas_out : MeasurableSet {w : ℂ | ε < ‖w - z‖} :=
    (isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const)))
      |>.measurableSet
  refine ⟨(hg.aestronglyMeasurable.mul
    (((continuous_const.sub continuous_id).pow 2).measurable.inv.aestronglyMeasurable)).congr
      (Filter.Eventually.of_forall fun w => (div_eq_mul_inv _ _).symm) |>.restrict, ?_⟩
  unfold HasFiniteIntegral
  have hnorm_eq : (∫⁻ w in {w : ℂ | ε < ‖w - z‖}, ‖g w / (z - w) ^ 2‖ₑ) =
      ∫⁻ w in {w : ℂ | ε < ‖w - z‖}, ‖g w‖ₑ * ‖(z - w) ^ 2‖ₑ⁻¹ := by
    refine setLIntegral_congr_fun hmeas_out fun w hw => ?_
    have hne : (z - w) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr (by
      intro h; subst h; simp at hw; linarith))
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, norm_div,
      div_eq_mul_inv, ENNReal.ofReal_mul (norm_nonneg _),
      ENNReal.ofReal_inv_of_pos (norm_pos_iff.mpr hne)]
  rw [hnorm_eq]
  have hhol := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict {w : ℂ | ε < ‖w - z‖}) hpq
    hg.aestronglyMeasurable.eNorm.restrict
    (((continuous_const (y := z)).sub continuous_id).pow 2).measurable.eNorm.inv.aemeasurable
  refine lt_of_le_of_lt hhol (ENNReal.mul_lt_top ?_ ?_)
  · refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
    refine (lt_of_le_of_lt (setLIntegral_le_lintegral _ _) ?_).ne
    have hlt := hg.eLpNorm_lt_top
    have hp_ne0 : ENNReal.ofReal p ≠ 0 := by simp [hp0]
    rw [eLpNorm_eq_eLpNorm' hp_ne0 ENNReal.ofReal_ne_top hg.aestronglyMeasurable, eLpNorm',
      ENNReal.toReal_ofReal hp0.le] at hlt
    have hpow := ENNReal.rpow_lt_top_of_nonneg hp0.le hlt.ne
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at hpow
  · exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
      (lintegral_inv_sq_rpow_outside_lt_top hpq.symm.lt hε z).ne

private lemma beurlingTrunc_sub_of_memLp {p ε : ℝ} (hp : 1 < p) (hε : 0 < ε) {f g : ℂ → ℂ}
    (hf : MemLp f (ENNReal.ofReal p) volume) (hg : MemLp g (ENNReal.ofReal p) volume) (z : ℂ) :
    beurlingTrunc ε (f - g) z = beurlingTrunc ε f z - beurlingTrunc ε g z := by
  unfold beurlingTrunc
  have hsplit : (fun w : ℂ => (f - g) w / (z - w) ^ 2) =
      fun w => f w / (z - w) ^ 2 - g w / (z - w) ^ 2 := by
    funext w; simp [sub_div]
  rw [hsplit, integral_sub (integrableOn_beurlingKernel_of_memLp hp hε hf z)
    (integrableOn_beurlingKernel_of_memLp hp hε hg z), mul_sub]

/- Outside-ball identity for `beurlingLp`: for `g₂ = g · 1_{‖ζ - z‖ > ε}`, `beurlingLp g₂` agrees
a.e. on `ball z (ε / 2)` with the direct integral against `-(1 / π) (w - ζ)⁻²`. -/
private lemma beurlingLp_ae_eq_integral_outside {p ε : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] (hε : 0 < ε) {g : ℂ → ℂ}
    (hg : MemLp g (ENNReal.ofReal p) volume) (z : ℂ) :
    let g₂ : ℂ → ℂ := Set.indicator {ζ : ℂ | ε < ‖ζ - z‖} g
    have hg₂ : MemLp g₂ (ENNReal.ofReal p) volume :=
      hg.indicator (isOpen_lt continuous_const
        (continuous_norm.comp (continuous_id.sub continuous_const))).measurableSet.nullMeasurableSet
    ∀ᵐ w ∂(volume.restrict (Metric.ball z (ε / 2))),
      (beurlingLp hp (hg₂.toLp g₂) : ℂ → ℂ) w =
        -(1 / (Real.pi : ℂ)) * ∫ ζ in {ζ : ℂ | ε < ‖ζ - z‖}, g ζ / (w - ζ) ^ 2 := by
  intro g₂ hg₂
  have hp0 : 0 < p := by linarith
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le
  have hpq : p.HolderConjugate (p / (p - 1)) := Real.holderConjugate_iff.mpr
    ⟨hp, by field_simp [show p - 1 ≠ 0 by linarith]; ring⟩
  -- Smooth cutoff `η = 1 - b` vanishing on `closedBall z (3ε/4)` and `1` outside `ball z ε`
  let b : ContDiffBump z := ⟨3 * ε / 4, ε, by positivity, by linarith⟩
  let η : ℂ → ℝ := fun ζ => 1 - b ζ
  have hη_smooth : ContDiff ℝ (⊤ : ℕ∞) η := contDiff_const.sub b.contDiff
  have hη_le1 : ∀ ζ, |η ζ| ≤ 1 := fun ζ => by
    rw [abs_le]; constructor <;> linarith [b.nonneg (x := ζ), b.le_one (x := ζ)]
  have hη_zero : ∀ ζ ∈ Metric.closedBall z (3 * ε / 4), η ζ = 0 := fun ζ hζ => by
    simp [η, b.one_of_mem_closedBall hζ]
  have hη_one : ∀ ζ, ε < ‖ζ - z‖ → η ζ = 1 := fun ζ hζ => by
    have hd : b.rOut ≤ dist ζ z := by rw [dist_eq_norm]; exact hζ.le
    simp [η, b.zero_of_le_dist hd]
  -- Smooth compactly supported `φ_n = η • ψ_n → g₂` in `L^p`, vanishing on `closedBall z (3ε/4)`
  have happrox : ∀ n : ℕ, ∃ φ : ℂ → ℂ,
      HasCompactSupport φ ∧ ContDiff ℝ (⊤ : ℕ∞) φ ∧
      (∀ ζ ∈ Metric.closedBall z (3 * ε / 4), φ ζ = 0) ∧
      eLpNorm (g₂ - φ) (ENNReal.ofReal p) volume ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
    intro n
    obtain ⟨ψ, hψ_supp, hψ_smooth, hψ_dist⟩ :=
      hg₂.exist_eLpNorm_sub_le ENNReal.ofReal_ne_top hp1 (ε := 1 / ((n : ℝ) + 1)) (by positivity)
    let φ : ℂ → ℂ := fun ζ => (η ζ : ℂ) * ψ ζ
    refine ⟨φ, hψ_supp.mul_left, (Complex.ofRealCLM.contDiff.comp hη_smooth).mul hψ_smooth,
      fun ζ hζ => by simp [φ, hη_zero ζ hζ], ?_⟩
    have hdiff : ∀ ζ : ℂ, ‖(g₂ - φ) ζ‖ ≤ ‖(g₂ - ψ) ζ‖ := by
      intro ζ
      by_cases hζ : ε < ‖ζ - z‖
      · simp [φ, hη_one ζ hζ]
      · have hg20 : g₂ ζ = 0 := Set.indicator_of_notMem hζ g
        simp only [Pi.sub_apply, hg20, zero_sub, norm_neg, φ, norm_mul, Complex.norm_real,
          Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (hη_le1 ζ)
    have hmeas : AEStronglyMeasurable (g₂ - φ) volume :=
      hg₂.aestronglyMeasurable.sub
        ((Complex.ofRealCLM.contDiff.comp hη_smooth).continuous.mul
          hψ_smooth.continuous).aestronglyMeasurable
    exact (eLpNorm_mono_ae hmeas (Filter.Eventually.of_forall hdiff)).trans hψ_dist
  choose φ hφ_supp hφ_smooth hφ_zero hφ_dist using happrox
  have hφ_mem : ∀ n, MemLp (φ n) (ENNReal.ofReal p) volume :=
    fun n => (hφ_smooth n).continuous.memLp_of_hasCompactSupport (hφ_supp n)
  -- `B_p(φ_n) → B_p(g₂)` in `L^p`, hence along a subsequence `ns` a.e.
  have hB_tendsto : Tendsto
      (fun n => eLpNorm
        ((fun w => (beurlingLp hp ((hφ_mem n).toLp (φ n)) : ℂ → ℂ) w) -
          (beurlingLp hp (hg₂.toLp g₂) : ℂ → ℂ))
        (ENNReal.ofReal p) volume)
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ => ENNReal.ofReal (4 * (pstar p - 1)) *
        ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        rw [← ENNReal.ofReal_zero]
        exact (ENNReal.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (4 * (pstar p - 1))) h1
        (Or.inr ENNReal.ofReal_ne_top)
      rwa [mul_zero] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => zero_le) ?_
    intro n
    dsimp only
    have hae :
        ((fun w => (beurlingLp hp ((hφ_mem n).toLp (φ n)) : ℂ → ℂ) w) -
          (beurlingLp hp (hg₂.toLp g₂) : ℂ → ℂ)) =ᵐ[volume]
        -(beurlingLp hp (hg₂.toLp g₂ - (hφ_mem n).toLp (φ n)) : ℂ → ℂ) := by
      filter_upwards [Lp.coeFn_sub (beurlingLp hp (hg₂.toLp g₂))
        (beurlingLp hp ((hφ_mem n).toLp (φ n)))] with w hsub
      simp only [Pi.sub_apply, Pi.neg_apply, map_sub] at hsub ⊢
      rw [hsub]
      ring
    rw [eLpNorm_congr_ae hae, eLpNorm_neg]
    refine (eLpNorm_beurlingLp_le hp _).trans ?_
    have hae2 : ((hg₂.toLp g₂ - (hφ_mem n).toLp (φ n) : Lp ℂ (ENNReal.ofReal p) volume) : ℂ → ℂ)
        =ᵐ[volume] g₂ - φ n := by
      filter_upwards [Lp.coeFn_sub (hg₂.toLp g₂) ((hφ_mem n).toLp (φ n)),
        hg₂.coeFn_toLp, (hφ_mem n).coeFn_toLp] with w h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3, Pi.sub_apply]
    rw [eLpNorm_congr_ae hae2]
    exact mul_le_mul' le_rfl (hφ_dist n)
  have hmeas_tendsto : TendstoInMeasure volume
      (fun n w => (beurlingLp hp ((hφ_mem n).toLp (φ n)) : ℂ → ℂ) w) atTop
      (beurlingLp hp (hg₂.toLp g₂) : ℂ → ℂ) :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := ENNReal.ofReal p) (by simp [hp0]) hB_tendsto
  obtain ⟨ns, hns_mono, hns_ae⟩ := hmeas_tendsto.exists_seq_tendsto_ae
  -- For `w ∈ ball z (ε / 2)`, `beurlingTransform (φ n) w` equals the outside integral and converges
  have hpt : ∀ w ∈ Metric.ball z (ε / 2),
      Tendsto (fun n => beurlingTransform (φ n) w) atTop
        (𝓝 (-(1 / (Real.pi : ℂ)) * ∫ ζ in {ζ : ℂ | ε < ‖ζ - z‖}, g ζ / (w - ζ) ^ 2)) := by
    intro w hw
    have hw_dist : ‖w - z‖ < ε / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    have hphi_val : ∀ n, beurlingTransform (φ n) w =
        -(1 / (Real.pi : ℂ)) * ∫ ζ in {ζ : ℂ | ε / 4 < ‖ζ - w‖}, φ n ζ / (w - ζ) ^ 2 := by
      intro n
      have hconst : ∀ δ ∈ Set.Ioo (0 : ℝ) (ε / 4),
          beurlingTrunc δ (φ n) w =
            -(1 / (Real.pi : ℂ)) * ∫ ζ in {ζ : ℂ | ε / 4 < ‖ζ - w‖}, φ n ζ / (w - ζ) ^ 2 := by
        intro δ hδ
        unfold beurlingTrunc
        congr 1
        have hmeas1 : MeasurableSet {ζ : ℂ | δ < ‖ζ - w‖} :=
          (isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const)))
            |>.measurableSet
        have hmeas2 : MeasurableSet {ζ : ℂ | ε / 4 < ‖ζ - w‖} :=
          (isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const)))
            |>.measurableSet
        rw [← integral_indicator hmeas1, ← integral_indicator hmeas2]
        congr 1; funext ζ
        by_cases h2 : ε / 4 < ‖ζ - w‖
        · have h1 : δ < ‖ζ - w‖ := hδ.2.trans h2
          simp [Set.indicator, h1, h2]
        · have h2m : ζ ∉ {ζ : ℂ | ε / 4 < ‖ζ - w‖} := h2
          rw [Set.indicator_of_notMem h2m]
          have hmem_cb : ζ ∈ Metric.closedBall z (3 * ε / 4) := by
            rw [Metric.mem_closedBall, dist_eq_norm]
            have hle : ‖ζ - w‖ ≤ ε / 4 := not_lt.mp h2
            calc
              ‖ζ - z‖ = ‖(ζ - w) + (w - z)‖ := by ring_nf
              _ ≤ ‖ζ - w‖ + ‖w - z‖ := norm_add_le _ _
              _ ≤ ε / 4 + ε / 2 := by linarith
              _ = 3 * ε / 4 := by ring
          by_cases h1 : δ < ‖ζ - w‖
          · simp [Set.indicator, h1, hφ_zero n ζ hmem_cb]
          · simp [Set.indicator, h1]
      have hlim : Tendsto (fun δ => beurlingTrunc δ (φ n) w) (𝓝[Set.Ioi 0] 0)
          (𝓝 (-(1 / (Real.pi : ℂ)) * ∫ ζ in {ζ : ℂ | ε / 4 < ‖ζ - w‖}, φ n ζ / (w - ζ) ^ 2)) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < ε / 4)] with δ hδ
        exact (hconst δ hδ).symm
      exact hlim.limUnder_eq
    have hg2_val : (∫ ζ in {ζ : ℂ | ε < ‖ζ - z‖}, g ζ / (w - ζ) ^ 2) =
        ∫ ζ in {ζ : ℂ | ε / 4 < ‖ζ - w‖}, g₂ ζ / (w - ζ) ^ 2 := by
      have hmeas1 : MeasurableSet {ζ : ℂ | ε < ‖ζ - z‖} :=
        (isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const)))
          |>.measurableSet
      have hmeas2 : MeasurableSet {ζ : ℂ | ε / 4 < ‖ζ - w‖} :=
        (isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const)))
          |>.measurableSet
      rw [← integral_indicator hmeas1, ← integral_indicator hmeas2]
      congr 1; funext ζ
      by_cases h1 : ε < ‖ζ - z‖
      · have h2 : ε / 4 < ‖ζ - w‖ := by
          have htri : ‖ζ - z‖ ≤ ‖ζ - w‖ + ‖w - z‖ := by
            calc ‖ζ - z‖ = ‖(ζ - w) + (w - z)‖ := by ring_nf
              _ ≤ ‖ζ - w‖ + ‖w - z‖ := norm_add_le _ _
          linarith
        simp [g₂, Set.indicator, h1, h2]
      · simp [g₂, Set.indicator, h1]
    simp_rw [hphi_val, hg2_val]
    refine Tendsto.const_mul _ ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hK_lt : (∫⁻ ζ in {ζ : ℂ | ε / 4 < ‖ζ - w‖}, ‖(w - ζ) ^ 2‖ₑ⁻¹ ^ (p / (p - 1))) < ∞ :=
      lintegral_inv_sq_rpow_outside_lt_top hpq.symm.lt (by positivity) w
    let Cq : ℝ := ((∫⁻ ζ in {ζ : ℂ | ε / 4 < ‖ζ - w‖},
        ‖(w - ζ) ^ 2‖ₑ⁻¹ ^ (p / (p - 1))) ^ (1 / (p / (p - 1)))).toReal
    refine squeeze_zero (g := fun n : ℕ => 1 / ((n : ℝ) + 1) * Cq)
      (fun _ => norm_nonneg _) (fun n => ?_) ?_
    · have hsub_eq :
          (∫ ζ in {ζ : ℂ | ε / 4 < ‖ζ - w‖}, φ n ζ / (w - ζ) ^ 2) -
          (∫ ζ in {ζ : ℂ | ε / 4 < ‖ζ - w‖}, g₂ ζ / (w - ζ) ^ 2) =
          -(∫ ζ in {ζ : ℂ | ε / 4 < ‖ζ - w‖}, (g₂ - φ n) ζ / (w - ζ) ^ 2) := by
        rw [← integral_sub (integrableOn_beurlingKernel_of_memLp hp (by positivity) (hφ_mem n) w)
          (integrableOn_beurlingKernel_of_memLp hp (by positivity) hg₂ w), ← integral_neg]
        congr 1; funext ζ; simp [sub_div]
      rw [hsub_eq, norm_neg]
      have hmeas_out : MeasurableSet {ζ : ℂ | ε / 4 < ‖ζ - w‖} :=
        (isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const)))
          |>.measurableSet
      have hle_lint : ENNReal.ofReal ‖∫ ζ in {ζ : ℂ | ε / 4 < ‖ζ - w‖},
          (g₂ - φ n) ζ / (w - ζ) ^ 2‖ ≤
          ENNReal.ofReal (1 / ((n : ℝ) + 1)) *
            (∫⁻ ζ in {ζ : ℂ | ε / 4 < ‖ζ - w‖},
              ‖(w - ζ) ^ 2‖ₑ⁻¹ ^ (p / (p - 1))) ^ (1 / (p / (p - 1))) := by
        have h1 : ENNReal.ofReal ‖∫ ζ in {ζ : ℂ | ε / 4 < ‖ζ - w‖},
            (g₂ - φ n) ζ / (w - ζ) ^ 2‖ ≤
            ∫⁻ ζ in {ζ : ℂ | ε / 4 < ‖ζ - w‖}, ‖(g₂ - φ n) ζ / (w - ζ) ^ 2‖ₑ := by
          rw [ofReal_norm]
          exact eNorm_integral_le_lintegral_eNorm _
        have h2 : (∫⁻ ζ in {ζ : ℂ | ε / 4 < ‖ζ - w‖}, ‖(g₂ - φ n) ζ / (w - ζ) ^ 2‖ₑ) =
            ∫⁻ ζ in {ζ : ℂ | ε / 4 < ‖ζ - w‖}, ‖(g₂ - φ n) ζ‖ₑ * ‖(w - ζ) ^ 2‖ₑ⁻¹ := by
          refine setLIntegral_congr_fun hmeas_out fun ζ hζ => ?_
          have hne : (w - ζ) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr (by
            intro h; subst h; simp at hζ; linarith))
          rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, norm_div,
            div_eq_mul_inv, ENNReal.ofReal_mul (norm_nonneg _),
            ENNReal.ofReal_inv_of_pos (norm_pos_iff.mpr hne)]
        have hhol := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict {ζ : ℂ | ε / 4 < ‖ζ - w‖})
          hpq (hg₂.sub (hφ_mem n)).aestronglyMeasurable.eNorm.restrict
          (((continuous_const (y := w)).sub continuous_id).pow 2).measurable.eNorm.inv.aemeasurable
        have hLp_le : (∫⁻ ζ in {ζ : ℂ | ε / 4 < ‖ζ - w‖}, ‖(g₂ - φ n) ζ‖ₑ ^ p) ^ (1 / p) ≤
            ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
          refine le_trans ?_ (hφ_dist n)
          rw [eLpNorm_eq_eLpNorm' (by simp [hp0]) ENNReal.ofReal_ne_top
            (hg₂.sub (hφ_mem n)).aestronglyMeasurable, eLpNorm', ENNReal.toReal_ofReal hp0.le]
          exact ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _) (by positivity)
        exact h1.trans (h2 ▸ hhol.trans (mul_le_mul' hLp_le le_rfl))
      have hne_rhs : (ENNReal.ofReal (1 / ((n : ℝ) + 1)) *
          (∫⁻ ζ in {ζ : ℂ | ε / 4 < ‖ζ - w‖},
            ‖(w - ζ) ^ 2‖ₑ⁻¹ ^ (p / (p - 1))) ^ (1 / (p / (p - 1)))) ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.rpow_lt_top_of_nonneg (by positivity) hK_lt.ne).ne
      have hto := ENNReal.toReal_mono hne_rhs hle_lint
      rw [ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity)] at hto
      exact hto
    · simpa using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const Cq
  -- Combine a.e. subsequence convergence with pointwise convergence on `ball z (ε / 2)`
  have hae_smooth : ∀ᵐ w ∂volume, ∀ n : ℕ,
      (beurlingLp hp ((hφ_mem n).toLp (φ n)) : ℂ → ℂ) w = beurlingTransform (φ n) w :=
    ae_all_iff.mpr fun n => beurlingLp_smooth_ae_eq hp (hφ_supp n) (hφ_smooth n)
  filter_upwards [ae_restrict_of_ae hns_ae, ae_restrict_of_ae hae_smooth,
    ae_restrict_mem Metric.isOpen_ball.measurableSet] with w hw_lim hw_sm hw_ball
  have h1 : Tendsto (fun k => beurlingTransform (φ (ns k)) w) atTop
      (𝓝 ((beurlingLp hp (hg₂.toLp g₂) : ℂ → ℂ) w)) := by
    refine hw_lim.congr fun k => hw_sm (ns k)
  have h2 : Tendsto (fun k => beurlingTransform (φ (ns k)) w) atTop
      (𝓝 (-(1 / (Real.pi : ℂ)) * ∫ ζ in {ζ : ℂ | ε < ‖ζ - z‖}, g ζ / (w - ζ) ^ 2)) :=
    (hpt w hw_ball).comp hns_mono.tendsto_atTop
  exact tendsto_nhds_unique h1 h2

/- Kernel-difference estimate for Cotlar's inequality via dyadic annuli. -/
private lemma beurlingKernel_diff_bound {p ε : ℝ} (hp : 1 < p) (hε : 0 < ε)
    {g : ℂ → ℂ} (hg : MemLp g (ENNReal.ofReal p) volume) {z w : ℂ}
    (hw : w ∈ Metric.ball z (ε / 2)) :
    ‖beurlingTrunc ε g z -
      (-(1 / (Real.pi : ℂ)) * ∫ ζ in {ζ : ℂ | ε < ‖ζ - z‖}, g ζ / (w - ζ) ^ 2)‖ₑ ≤
    160 * hlMax (fun ζ => ‖g ζ‖ₑ) z := by
  have hw_dist : ‖w - z‖ < ε / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
  have hmeas_out : MeasurableSet {ζ : ℂ | ε < ‖ζ - z‖} :=
    (isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const)))
      |>.measurableSet
  have hint_z := integrableOn_beurlingKernel_of_memLp hp hε hg z
  have hint_w : IntegrableOn (fun ζ : ℂ => g ζ / (w - ζ) ^ 2) {ζ : ℂ | ε < ‖ζ - z‖} volume := by
    refine (integrableOn_beurlingKernel_of_memLp hp (by positivity : (0 : ℝ) < ε / 2) hg w).mono_set
      fun ζ hζ => ?_
    change ε / 2 < ‖ζ - w‖
    have hζ' : ε < ‖ζ - z‖ := hζ
    have htri : ‖ζ - z‖ ≤ ‖ζ - w‖ + ‖w - z‖ := by
      calc ‖ζ - z‖ = ‖(ζ - w) + (w - z)‖ := by ring_nf
        _ ≤ ‖ζ - w‖ + ‖w - z‖ := norm_add_le _ _
    linarith
  have hdiff_eq :
      beurlingTrunc ε g z -
        (-(1 / (Real.pi : ℂ)) * ∫ ζ in {ζ : ℂ | ε < ‖ζ - z‖}, g ζ / (w - ζ) ^ 2) =
      -(1 / (Real.pi : ℂ)) * ∫ ζ in {ζ : ℂ | ε < ‖ζ - z‖},
        g ζ * (1 / (z - ζ) ^ 2 - 1 / (w - ζ) ^ 2) := by
    unfold beurlingTrunc
    rw [← mul_sub, ← integral_sub hint_z hint_w]
    congr 1
    refine setIntegral_congr_fun hmeas_out fun ζ _ => ?_
    ring
  rw [hdiff_eq]
  have hker_pt : ∀ ζ : ℂ, ε < ‖ζ - z‖ →
      ‖1 / (z - ζ) ^ 2 - 1 / (w - ζ) ^ 2‖ ≤ 5 * ε / ‖ζ - z‖ ^ 3 := by
    intro ζ hζ
    have hζ_pos : 0 < ‖ζ - z‖ := hε.trans hζ
    have hζw_ge : ‖ζ - z‖ / 2 ≤ ‖ζ - w‖ := by
      have htri : ‖ζ - z‖ ≤ ‖ζ - w‖ + ‖w - z‖ := by
        calc ‖ζ - z‖ = ‖(ζ - w) + (w - z)‖ := by ring_nf
          _ ≤ ‖ζ - w‖ + ‖w - z‖ := norm_add_le _ _
      linarith
    have hζw_pos : 0 < ‖ζ - w‖ := by linarith
    have hζw_le : ‖ζ - w‖ ≤ 3 / 2 * ‖ζ - z‖ := by
      have htri : ‖ζ - w‖ ≤ ‖ζ - z‖ + ‖w - z‖ := by
        calc ‖ζ - w‖ = ‖(ζ - z) - (w - z)‖ := by ring_nf
          _ ≤ ‖ζ - z‖ + ‖w - z‖ := norm_sub_le _ _
      linarith
    have hne1 : z - ζ ≠ 0 := by rw [sub_ne_zero]; intro h; subst h; simp at hζ_pos
    have hne2 : w - ζ ≠ 0 := by rw [sub_ne_zero]; intro h; subst h; simp at hζw_pos
    have halg : 1 / (z - ζ) ^ 2 - 1 / (w - ζ) ^ 2 =
        (w - z) * ((w - ζ) + (z - ζ)) / ((z - ζ) ^ 2 * (w - ζ) ^ 2) := by
      field_simp [hne1, hne2]; ring
    rw [halg, norm_div, norm_mul, norm_mul, norm_pow, norm_pow, norm_sub_rev z ζ, norm_sub_rev w ζ]
    have hsum_le : ‖w - ζ + (z - ζ)‖ ≤ 5 / 2 * ‖ζ - z‖ := by
      calc
        ‖(w - ζ) + (z - ζ)‖ ≤ ‖w - ζ‖ + ‖z - ζ‖ := norm_add_le _ _
        _ = ‖ζ - w‖ + ‖ζ - z‖ := by rw [norm_sub_rev w ζ, norm_sub_rev z ζ]
        _ ≤ 3 / 2 * ‖ζ - z‖ + ‖ζ - z‖ := by linarith
        _ = 5 / 2 * ‖ζ - z‖ := by ring
    have hden_ge : ‖ζ - z‖ ^ 4 / 4 ≤ ‖ζ - z‖ ^ 2 * ‖ζ - w‖ ^ 2 := by
      have hsq : ‖ζ - z‖ ^ 2 / 4 ≤ ‖ζ - w‖ ^ 2 := by nlinarith
      nlinarith [sq_nonneg ‖ζ - z‖]
    calc
      ‖w - z‖ * ‖w - ζ + (z - ζ)‖ / (‖ζ - z‖ ^ 2 * ‖ζ - w‖ ^ 2)
          ≤ (ε / 2) * (5 / 2 * ‖ζ - z‖) / (‖ζ - z‖ ^ 4 / 4) := by
            gcongr
      _ = 5 * ε / ‖ζ - z‖ ^ 3 := by
            field_simp [hζ_pos.ne']
            ring
  -- Bound the norm by dyadic annuli `2^k ε < ‖ζ - z‖ ≤ 2^{k+1} ε`
  have hpi_inv : ‖-(1 / (Real.pi : ℂ))‖ₑ = (ENNReal.ofReal Real.pi)⁻¹ := by
    rw [← ofReal_norm, norm_neg, norm_div, norm_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, one_div, ENNReal.ofReal_inv_of_pos Real.pi_pos]
  let ann : ℕ → Set ℂ := fun k =>
    {ζ : ℂ | (2 : ℝ) ^ k * ε < ‖ζ - z‖ ∧ ‖ζ - z‖ ≤ (2 : ℝ) ^ (k + 1) * ε}
  have hann_sub : {ζ : ℂ | ε < ‖ζ - z‖} ⊆ ⋃ k : ℕ, ann k := by
    intro ζ hζ
    have hex : ∃ k : ℕ, ‖ζ - z‖ / ε ≤ (2 : ℝ) ^ (k + 1) := by
      obtain ⟨k, hk⟩ := exists_nat_gt (‖ζ - z‖ / ε)
      refine ⟨k, hk.le.trans ?_⟩
      have hpow : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
      have hpow2 : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 1) := by
        rw [pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) < 2) k]
      linarith
    classical
    let k₀ := Nat.find hex
    have hk₀ : ‖ζ - z‖ / ε ≤ (2 : ℝ) ^ (k₀ + 1) := Nat.find_spec hex
    refine Set.mem_iUnion.mpr ⟨k₀, ?_, (div_le_iff₀ hε).mp hk₀⟩
    cases hk0 : k₀ with
    | zero => simpa using hζ
    | succ m =>
      have hnot : ¬ (‖ζ - z‖ / ε ≤ (2 : ℝ) ^ (m + 1)) :=
        Nat.find_min hex (by omega : m < k₀)
      push Not at hnot
      exact (lt_div_iff₀ hε).mp hnot
  have hterm_k : ∀ k : ℕ,
      (∫⁻ ζ in ann k, ‖g ζ‖ₑ * ENNReal.ofReal (5 * ε / ‖ζ - z‖ ^ 3)) ≤
      ENNReal.ofReal Real.pi * (80 * (2⁻¹ : ℝ≥0∞) ^ k) * hlMax (fun ζ => ‖g ζ‖ₑ) z := by
    intro k
    have hsub_ball : ann k ⊆ Metric.ball z ((2 : ℝ) ^ (k + 2) * ε) := by
      intro ζ hζ
      rw [Metric.mem_ball, dist_eq_norm]
      have h1 : (2 : ℝ) ^ (k + 1) * ε < (2 : ℝ) ^ (k + 2) * ε := by
        rw [pow_succ _ (k + 1)]
        linarith [mul_pos (pow_pos (by norm_num : (0 : ℝ) < 2) (k + 1)) hε]
      exact hζ.2.trans_lt h1
    have hpt_le : ∀ ζ ∈ ann k,
        ENNReal.ofReal (5 * ε / ‖ζ - z‖ ^ 3) ≤
          ENNReal.ofReal (5 / ((2 : ℝ) ^ (3 * k) * ε ^ 2)) := by
      intro ζ hζ
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : (2 : ℝ) ^ k * ε < ‖ζ - z‖ := hζ.1
      have hpos : 0 < (2 : ℝ) ^ k * ε := by positivity
      have hcube : ((2 : ℝ) ^ k * ε) ^ 3 ≤ ‖ζ - z‖ ^ 3 := pow_le_pow_left₀ hpos.le h1.le 3
      calc
        5 * ε / ‖ζ - z‖ ^ 3 ≤ 5 * ε / ((2 : ℝ) ^ k * ε) ^ 3 := by gcongr
        _ = 5 / ((2 : ℝ) ^ (3 * k) * ε ^ 2) := by
              rw [mul_pow, ← pow_mul, mul_comm k 3]
              field_simp [hε.ne', (pow_pos (by norm_num : (0 : ℝ) < 2) (3 * k)).ne']
    have hvol_ball : volume (Metric.ball z ((2 : ℝ) ^ (k + 2) * ε)) =
        ENNReal.ofReal (((2 : ℝ) ^ (k + 2) * ε) ^ 2 * Real.pi) := by
      rw [Complex.volume_ball, ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (by positivity),
        ← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
    have havg : (∫⁻ ζ in Metric.ball z ((2 : ℝ) ^ (k + 2) * ε), ‖g ζ‖ₑ) ≤
        volume (Metric.ball z ((2 : ℝ) ^ (k + 2) * ε)) * hlMax (fun ζ => ‖g ζ‖ₑ) z := by
      have hvol_pos : 0 < volume (Metric.ball z ((2 : ℝ) ^ (k + 2) * ε)) := by
        rw [hvol_ball]; exact ENNReal.ofReal_pos.mpr (by positivity)
      have hvol_top : volume (Metric.ball z ((2 : ℝ) ^ (k + 2) * ε)) ≠ ⊤ := by
        rw [hvol_ball]; exact ENNReal.ofReal_ne_top
      have hle : (volume (Metric.ball z ((2 : ℝ) ^ (k + 2) * ε)))⁻¹ *
          (∫⁻ ζ in Metric.ball z ((2 : ℝ) ^ (k + 2) * ε), ‖g ζ‖ₑ) ≤ hlMax (fun ζ => ‖g ζ‖ₑ) z :=
        le_iSup₂_of_le ((2 : ℝ) ^ (k + 2) * ε) (Set.mem_Ioi.mpr (by positivity)) le_rfl
      have hmul := mul_le_mul' (le_refl (volume (Metric.ball z ((2 : ℝ) ^ (k + 2) * ε)))) hle
      rwa [← mul_assoc, ENNReal.mul_inv_cancel hvol_pos.ne' hvol_top, one_mul] at hmul
    have hcoeff_eq :
        ENNReal.ofReal (5 / ((2 : ℝ) ^ (3 * k) * ε ^ 2)) *
          ENNReal.ofReal (((2 : ℝ) ^ (k + 2) * ε) ^ 2 * Real.pi) =
        ENNReal.ofReal Real.pi * (80 * (2⁻¹ : ℝ≥0∞) ^ k) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      have hreal : (5 / ((2 : ℝ) ^ (3 * k) * ε ^ 2)) * (((2 : ℝ) ^ (k + 2) * ε) ^ 2 * Real.pi) =
          Real.pi * (80 * (2⁻¹ : ℝ) ^ k) := by
        have hpow : ((2 : ℝ) ^ (k + 2)) ^ 2 = 16 * (2 : ℝ) ^ (2 * k) := by
          rw [pow_add, mul_pow, ← pow_mul, mul_comm k 2]; norm_num; ring
        have h3k : (2 : ℝ) ^ (3 * k) = (2 : ℝ) ^ (2 * k) * (2 : ℝ) ^ k := by
          rw [← pow_add]; congr 1; omega
        rw [mul_pow, hpow, h3k, inv_pow]
        field_simp [hε.ne', (pow_pos (by norm_num : (0 : ℝ) < 2) k).ne',
          (pow_pos (by norm_num : (0 : ℝ) < 2) (2 * k)).ne']
        ring
      rw [hreal, ENNReal.ofReal_mul Real.pi_pos.le, ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num)]
      norm_num
    calc
      (∫⁻ ζ in ann k, ‖g ζ‖ₑ * ENNReal.ofReal (5 * ε / ‖ζ - z‖ ^ 3))
          ≤ ∫⁻ ζ in ann k, ‖g ζ‖ₑ * ENNReal.ofReal (5 / ((2 : ℝ) ^ (3 * k) * ε ^ 2)) := by
            refine setLIntegral_mono_ae' ?_ (Filter.Eventually.of_forall fun ζ hζ => ?_)
            · exact ((isOpen_lt continuous_const
                (continuous_norm.comp (continuous_id.sub continuous_const))).measurableSet).inter
                ((isClosed_le (continuous_norm.comp (continuous_id.sub continuous_const))
                  continuous_const).measurableSet)
            · exact mul_le_mul' le_rfl (hpt_le ζ hζ)
      _ = ENNReal.ofReal (5 / ((2 : ℝ) ^ (3 * k) * ε ^ 2)) * ∫⁻ ζ in ann k, ‖g ζ‖ₑ := by
            rw [lintegral_mul_const', mul_comm]
            exact ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (5 / ((2 : ℝ) ^ (3 * k) * ε ^ 2)) *
            ∫⁻ ζ in Metric.ball z ((2 : ℝ) ^ (k + 2) * ε), ‖g ζ‖ₑ :=
            mul_le_mul' le_rfl (lintegral_mono_set hsub_ball)
      _ ≤ ENNReal.ofReal (5 / ((2 : ℝ) ^ (3 * k) * ε ^ 2)) *
            (volume (Metric.ball z ((2 : ℝ) ^ (k + 2) * ε)) * hlMax (fun ζ => ‖g ζ‖ₑ) z) :=
            mul_le_mul' le_rfl havg
      _ = (ENNReal.ofReal (5 / ((2 : ℝ) ^ (3 * k) * ε ^ 2)) *
            ENNReal.ofReal (((2 : ℝ) ^ (k + 2) * ε) ^ 2 * Real.pi)) *
            hlMax (fun ζ => ‖g ζ‖ₑ) z := by
            rw [hvol_ball, mul_assoc]
      _ = ENNReal.ofReal Real.pi * (80 * (2⁻¹ : ℝ≥0∞) ^ k) * hlMax (fun ζ => ‖g ζ‖ₑ) z := by
            rw [hcoeff_eq]
  have hgeom_two : (∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k) = 2 := by
    rw [ENNReal.tsum_geometric]
    norm_num
  have hlint_total :
      (∫⁻ ζ in {ζ : ℂ | ε < ‖ζ - z‖}, ‖g ζ * (1 / (z - ζ) ^ 2 - 1 / (w - ζ) ^ 2)‖ₑ) ≤
      ENNReal.ofReal Real.pi * 160 * hlMax (fun ζ => ‖g ζ‖ₑ) z := by
    calc
      (∫⁻ ζ in {ζ : ℂ | ε < ‖ζ - z‖}, ‖g ζ * (1 / (z - ζ) ^ 2 - 1 / (w - ζ) ^ 2)‖ₑ)
          ≤ ∫⁻ ζ in {ζ : ℂ | ε < ‖ζ - z‖}, ‖g ζ‖ₑ * ENNReal.ofReal (5 * ε / ‖ζ - z‖ ^ 3) := by
            refine setLIntegral_mono_ae' hmeas_out (Filter.Eventually.of_forall fun ζ hζ => ?_)
            rw [eNorm_mul]
            refine mul_le_mul' le_rfl ?_
            rw [← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal (hker_pt ζ hζ)
      _ ≤ ∫⁻ ζ in (⋃ k : ℕ, ann k), ‖g ζ‖ₑ * ENNReal.ofReal (5 * ε / ‖ζ - z‖ ^ 3) :=
            lintegral_mono_set hann_sub
      _ ≤ ∑' k : ℕ, ∫⁻ ζ in ann k, ‖g ζ‖ₑ * ENNReal.ofReal (5 * ε / ‖ζ - z‖ ^ 3) :=
            lintegral_iUnion_le _ _
      _ ≤ ∑' k : ℕ, ENNReal.ofReal Real.pi * (80 * (2⁻¹ : ℝ≥0∞) ^ k) * hlMax (fun ζ => ‖g ζ‖ₑ) z :=
            tsum_le_tsum hterm_k
      _ = ENNReal.ofReal Real.pi * 80 * (∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k) *
            hlMax (fun ζ => ‖g ζ‖ₑ) z := by
            have hrew : (fun k : ℕ => ENNReal.ofReal Real.pi * (80 * (2⁻¹ : ℝ≥0∞) ^ k) *
                hlMax (fun ζ => ‖g ζ‖ₑ) z) =
              fun k => (ENNReal.ofReal Real.pi * 80) *
                ((2⁻¹ : ℝ≥0∞) ^ k * hlMax (fun ζ => ‖g ζ‖ₑ) z) := by
              funext k; ring
            rw [hrew, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
            ring
      _ = ENNReal.ofReal Real.pi * 160 * hlMax (fun ζ => ‖g ζ‖ₑ) z := by
            rw [hgeom_two]; ring
  calc
    ‖-(1 / (Real.pi : ℂ)) * ∫ ζ in {ζ : ℂ | ε < ‖ζ - z‖},
        g ζ * (1 / (z - ζ) ^ 2 - 1 / (w - ζ) ^ 2)‖ₑ
        = (ENNReal.ofReal Real.pi)⁻¹ *
            ‖∫ ζ in {ζ : ℂ | ε < ‖ζ - z‖}, g ζ * (1 / (z - ζ) ^ 2 - 1 / (w - ζ) ^ 2)‖ₑ := by
          rw [eNorm_mul, hpi_inv]
    _ ≤ (ENNReal.ofReal Real.pi)⁻¹ *
          ∫⁻ ζ in {ζ : ℂ | ε < ‖ζ - z‖}, ‖g ζ * (1 / (z - ζ) ^ 2 - 1 / (w - ζ) ^ 2)‖ₑ :=
          mul_le_mul' le_rfl (eNorm_integral_le_lintegral_eNorm _)
    _ ≤ (ENNReal.ofReal Real.pi)⁻¹ * (ENNReal.ofReal Real.pi * 160 * hlMax (fun ζ => ‖g ζ‖ₑ) z) :=
          mul_le_mul' le_rfl hlint_total
    _ = 160 * hlMax (fun ζ => ‖g ζ‖ₑ) z := by
          rw [mul_assoc, ← mul_assoc (ENNReal.ofReal Real.pi)⁻¹,
            ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr Real.pi_pos).ne' ENNReal.ofReal_ne_top,
            one_mul]

/- Maximal truncated Beurling–Ahlfors operator. -/
private def beurlingMax (g : ℂ → ℂ) (z : ℂ) : ℝ≥0∞ :=
  ⨆ ε ∈ Set.Ioi (0 : ℝ), ‖beurlingTrunc ε g z‖ₑ

/- Cotlar-type pointwise bound on `beurlingMax g` for every `g ∈ L^p(ℂ)`. -/
private lemma cotlar_pointwise_bound {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    {g : ℂ → ℂ} (hg : MemLp g (ENNReal.ofReal p) volume) (z : ℂ) :
    beurlingMax g z ≤
      160 * hlMax (fun ζ => ‖g ζ‖ₑ) z +
      hlMax (fun w => ‖(beurlingLp hp (hg.toLp g) : ℂ → ℂ) w‖ₑ) z +
      ENNReal.ofReal (16 * (4 * (pstar p - 1))) *
        (hlMax (fun ζ => ‖g ζ‖ₑ ^ p) z) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hpq : p.HolderConjugate (p / (p - 1)) := Real.holderConjugate_iff.mpr
    ⟨hp, by field_simp [show p - 1 ≠ 0 by linarith]; ring⟩
  let Tg : ℂ → ℂ := (beurlingLp hp (hg.toLp g) : ℂ → ℂ)
  refine iSup₂_le fun ε (hε : 0 < ε) => ?_
  let s1 : Set ℂ := {ζ : ℂ | ‖ζ - z‖ ≤ ε}
  let s2 : Set ℂ := {ζ : ℂ | ε < ‖ζ - z‖}
  have hs1 : MeasurableSet s1 :=
    (isClosed_le (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const)
      |>.measurableSet
  have hs2 : MeasurableSet s2 :=
    (isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const)))
      |>.measurableSet
  let g1 : ℂ → ℂ := Set.indicator s1 g
  let g2 : ℂ → ℂ := Set.indicator s2 g
  have hg1 : MemLp g1 (ENNReal.ofReal p) volume := hg.indicator hs1.nullMeasurableSet
  have hg2 : MemLp g2 (ENNReal.ofReal p) volume := hg.indicator hs2.nullMeasurableSet
  let Tg1 : ℂ → ℂ := (beurlingLp hp (hg1.toLp g1) : ℂ → ℂ)
  let Tg2 : ℂ → ℂ := (beurlingLp hp (hg2.toLp g2) : ℂ → ℂ)
  have hsplit_Lp : hg.toLp g = hg1.toLp g1 + hg2.toLp g2 := by
    apply Lp.ext
    filter_upwards [hg.coeFn_toLp, Lp.coeFn_add (hg1.toLp g1) (hg2.toLp g2),
      hg1.coeFn_toLp, hg2.coeFn_toLp] with ζ h0 hadd h1 h2
    rw [h0, hadd, Pi.add_apply, h1, h2]
    by_cases hle : ‖ζ - z‖ ≤ ε
    · have hnot : ¬ ε < ‖ζ - z‖ := not_lt.mpr hle
      simp [g1, g2, s1, s2, hle, hnot]
    · have hlt : ε < ‖ζ - z‖ := lt_of_not_ge hle
      simp [g1, g2, s1, s2, hle, hlt]
  have hTg_split : Tg2 =ᵐ[volume] fun w => Tg w - Tg1 w := by
    have hmap : beurlingLp hp (hg.toLp g) =
        beurlingLp hp (hg1.toLp g1) + beurlingLp hp (hg2.toLp g2) := by
      rw [hsplit_Lp, map_add]
    filter_upwards [Lp.coeFn_add (beurlingLp hp (hg1.toLp g1)) (beurlingLp hp (hg2.toLp g2))]
      with w hadd
    have h1 : Tg w = Tg1 w + Tg2 w := by
      change (beurlingLp hp (hg.toLp g) : ℂ → ℂ) w = _
      rw [hmap]
      exact hadd
    rw [h1]; ring
  have hout := beurlingLp_ae_eq_integral_outside hp hε hg z
  have hpt_ae : ∀ᵐ w ∂(volume.restrict (Metric.ball z (ε / 2))),
      ‖beurlingTrunc ε g z‖ₑ ≤ 160 * hlMax (fun ζ => ‖g ζ‖ₑ) z + ‖Tg w‖ₑ + ‖Tg1 w‖ₑ := by
    filter_upwards [hout, ae_restrict_of_ae hTg_split,
      ae_restrict_mem Metric.isOpen_ball.measurableSet] with w hw_out hw_sp hw_ball
    have hker := beurlingKernel_diff_bound hp hε hg hw_ball
    have htri1 : ‖beurlingTrunc ε g z‖ₑ ≤
        ‖beurlingTrunc ε g z -
          (-(1 / (Real.pi : ℂ)) * ∫ ζ in {ζ : ℂ | ε < ‖ζ - z‖}, g ζ / (w - ζ) ^ 2)‖ₑ +
        ‖-(1 / (Real.pi : ℂ)) * ∫ ζ in {ζ : ℂ | ε < ‖ζ - z‖}, g ζ / (w - ζ) ^ 2‖ₑ := by
      have := eNorm_add_le
        (beurlingTrunc ε g z -
          (-(1 / (Real.pi : ℂ)) * ∫ ζ in {ζ : ℂ | ε < ‖ζ - z‖}, g ζ / (w - ζ) ^ 2))
        (-(1 / (Real.pi : ℂ)) * ∫ ζ in {ζ : ℂ | ε < ‖ζ - z‖}, g ζ / (w - ζ) ^ 2)
      simpa using this
    have htri2 : ‖Tg2 w‖ₑ ≤ ‖Tg w‖ₑ + ‖Tg1 w‖ₑ := by
      rw [hw_sp]
      exact eNorm_sub_le
    calc
      ‖beurlingTrunc ε g z‖ₑ
          ≤ ‖beurlingTrunc ε g z -
              (-(1 / (Real.pi : ℂ)) * ∫ ζ in {ζ : ℂ | ε < ‖ζ - z‖}, g ζ / (w - ζ) ^ 2)‖ₑ +
            ‖-(1 / (Real.pi : ℂ)) * ∫ ζ in {ζ : ℂ | ε < ‖ζ - z‖}, g ζ / (w - ζ) ^ 2‖ₑ := htri1
      _ = ‖beurlingTrunc ε g z -
              (-(1 / (Real.pi : ℂ)) * ∫ ζ in {ζ : ℂ | ε < ‖ζ - z‖}, g ζ / (w - ζ) ^ 2)‖ₑ +
            ‖Tg2 w‖ₑ := by rw [← hw_out]
      _ ≤ 160 * hlMax (fun ζ => ‖g ζ‖ₑ) z + ‖Tg2 w‖ₑ := add_le_add hker le_rfl
      _ ≤ 160 * hlMax (fun ζ => ‖g ζ‖ₑ) z + (‖Tg w‖ₑ + ‖Tg1 w‖ₑ) :=
            add_le_add le_rfl htri2
      _ = 160 * hlMax (fun ζ => ‖g ζ‖ₑ) z + ‖Tg w‖ₑ + ‖Tg1 w‖ₑ := by ring
  -- Average over `ball z (ε / 2)`
  let B := Metric.ball z (ε / 2)
  have hB_pos : 0 < volume B := by
    rw [Complex.volume_ball]
    exact ENNReal.mul_pos (pow_ne_zero 2 (ENNReal.ofReal_pos.mpr (by positivity)).ne')
      (ENNReal.coe_ne_zero.mpr NNReal.pi_ne_zero)
  have hB_top : volume B ≠ ⊤ := by
    rw [Complex.volume_ball]
    exact ENNReal.mul_ne_top (by finiteness) (by simp)
  have hint_avg :
      ‖beurlingTrunc ε g z‖ₑ ≤
      160 * hlMax (fun ζ => ‖g ζ‖ₑ) z +
      (volume B)⁻¹ * (∫⁻ w in B, ‖Tg w‖ₑ) +
      (volume B)⁻¹ * (∫⁻ w in B, ‖Tg1 w‖ₑ) := by
    have h1 := lintegral_mono_ae hpt_ae
    rw [lintegral_const, Measure.restrict_apply_univ] at h1
    have h2 : (∫⁻ w in B, (160 * hlMax (fun ζ => ‖g ζ‖ₑ) z + ‖Tg w‖ₑ + ‖Tg1 w‖ₑ)) =
        (160 * hlMax (fun ζ => ‖g ζ‖ₑ) z) * volume B +
        (∫⁻ w in B, ‖Tg w‖ₑ) + (∫⁻ w in B, ‖Tg1 w‖ₑ) := by
      have hm1 : AEMeasurable (fun w => ‖Tg w‖ₑ) (volume.restrict B) :=
        (Lp.memLp (beurlingLp hp (hg.toLp g))).aestronglyMeasurable.eNorm.restrict
      have hm2 : AEMeasurable (fun w => ‖Tg1 w‖ₑ) (volume.restrict B) :=
        (Lp.memLp (beurlingLp hp (hg1.toLp g1))).aestronglyMeasurable.eNorm.restrict
      rw [lintegral_add_right' _ hm2, lintegral_add_right' _ hm1, lintegral_const,
        Measure.restrict_apply_univ]
    rw [h2] at h1
    have hmul := mul_le_mul' (le_refl (volume B)⁻¹) h1
    rw [mul_comm ‖beurlingTrunc ε g z‖ₑ, ← mul_assoc,
      ENNReal.inv_mul_cancel hB_pos.ne' hB_top, one_mul, mul_add, mul_add] at hmul
    have hterm1 : (volume B)⁻¹ * (160 * hlMax (fun ζ => ‖g ζ‖ₑ) z * volume B) =
        160 * hlMax (fun ζ => ‖g ζ‖ₑ) z := by
      rw [mul_comm (160 * hlMax (fun ζ => ‖g ζ‖ₑ) z), ← mul_assoc,
        ENNReal.inv_mul_cancel hB_pos.ne' hB_top, one_mul]
    rwa [hterm1] at hmul
  -- Bound `(volume B)⁻¹ * ∫_B ‖Tg‖ₑ` by `hlMax ‖Tg‖ₑ z`
  have hterm2 : (volume B)⁻¹ * (∫⁻ w in B, ‖Tg w‖ₑ) ≤ hlMax (fun w => ‖Tg w‖ₑ) z :=
    le_iSup₂_of_le (ε / 2) (Set.mem_Ioi.mpr (by positivity)) le_rfl
  -- Bound `(volume B)⁻¹ * ∫_B ‖Tg1‖ₑ` via Hölder + `‖Tg1‖_p ≤ 4(p* - 1) ‖g1‖_p`
  have hterm3 : (volume B)⁻¹ * (∫⁻ w in B, ‖Tg1 w‖ₑ) ≤
      ENNReal.ofReal (16 * (4 * (pstar p - 1))) * (hlMax (fun ζ => ‖g ζ‖ₑ ^ p) z) ^ (1 / p) := by
    let μB : Measure ℂ := (volume B)⁻¹ • volume.restrict B
    have hμB_univ : μB Set.univ = 1 := by
      simp only [μB, smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
      exact ENNReal.inv_mul_cancel hB_pos.ne' hB_top
    have hhol := ENNReal.lintegral_mul_le_Lp_mul_Lq μB hpq
      ((Lp.memLp (beurlingLp hp (hg1.toLp g1))).aestronglyMeasurable.eNorm.restrict.smul_measure _)
      (aemeasurable_const (b := (1 : ℝ≥0∞)))
    have hlhs_hol : (∫⁻ w, ‖Tg1 w‖ₑ * 1 ∂μB) = (volume B)⁻¹ * ∫⁻ w in B, ‖Tg1 w‖ₑ := by
      simp [μB]
    have hrhs_hol : (∫⁻ w, (1 : ℝ≥0∞) ^ (p / (p - 1)) ∂μB) ^ (1 / (p / (p - 1))) = 1 := by
      simp [hμB_univ]
    have hp_hol : (∫⁻ w, ‖Tg1 w‖ₑ ^ p ∂μB) = (volume B)⁻¹ * ∫⁻ w in B, ‖Tg1 w‖ₑ ^ p := by
      simp [μB]
    simp only [Pi.mul_apply] at hhol
    rw [hlhs_hol, hrhs_hol, hp_hol, mul_one] at hhol
    have hTg1_Lp : (∫⁻ w : ℂ, ‖Tg1 w‖ₑ ^ p) ^ (1 / p) ≤
        ENNReal.ofReal (4 * (pstar p - 1)) * (∫⁻ ζ in s1, ‖g ζ‖ₑ ^ p) ^ (1 / p) := by
      have hle := eLpNorm_beurlingLp_le hp (hg1.toLp g1)
      have hp_ne0 : ENNReal.ofReal p ≠ 0 := by simp [hp0]
      rw [eLpNorm_congr_ae hg1.coeFn_toLp,
        eLpNorm_eq_eLpNorm' hp_ne0 ENNReal.ofReal_ne_top (Lp.memLp _).aestronglyMeasurable,
        eLpNorm_eq_eLpNorm' hp_ne0 ENNReal.ofReal_ne_top hg1.aestronglyMeasurable,
        eLpNorm', eLpNorm', ENNReal.toReal_ofReal hp0.le] at hle
      have hset : (∫⁻ ζ : ℂ, ‖g1 ζ‖ₑ ^ p) = ∫⁻ ζ in s1, ‖g ζ‖ₑ ^ p := by
        rw [← lintegral_indicator hs1]
        congr 1; funext ζ
        by_cases hζ : ζ ∈ s1
        · simp [g1, Set.indicator_of_mem hζ]
        · simp [g1, Set.indicator_of_notMem hζ, ENNReal.zero_rpow_of_pos hp0]
      rwa [hset] at hle
    have hs1_sub : s1 ⊆ Metric.ball z (2 * ε) := by
      intro ζ hζ
      rw [Metric.mem_ball, dist_eq_norm]
      have : ‖ζ - z‖ ≤ ε := hζ
      linarith
    have hvol_ratio : (volume B)⁻¹ * volume (Metric.ball z (2 * ε)) = 16 := by
      have h1 : volume (Metric.ball z (2 * ε)) = 16 * volume B := by
        rw [Complex.volume_ball, Complex.volume_ball]
        have h2 : 2 * ε = 4 * (ε / 2) := by ring
        rw [h2, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), mul_pow]
        have h16 : (ENNReal.ofReal 4) ^ 2 = 16 := by norm_num
        rw [h16, mul_assoc]
      rw [h1, mul_comm 16, ← mul_assoc, ENNReal.inv_mul_cancel hB_pos.ne' hB_top, one_mul]
    have hvol2_pos : 0 < volume (Metric.ball z (2 * ε)) := by
      rw [Complex.volume_ball]
      exact ENNReal.mul_pos (pow_ne_zero 2 (ENNReal.ofReal_pos.mpr (by positivity)).ne')
        (ENNReal.coe_ne_zero.mpr NNReal.pi_ne_zero)
    have hvol2_top : volume (Metric.ball z (2 * ε)) ≠ ⊤ := by
      rw [Complex.volume_ball]
      exact ENNReal.mul_ne_top (by finiteness) (by simp)
    have h16_le : (16 : ℝ≥0∞) ^ (1 / p) ≤ ENNReal.ofReal 16 := by
      have h16 : (16 : ℝ≥0∞) = ENNReal.ofReal 16 := by norm_num
      rw [h16, ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 16)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hle1 : (1 / p : ℝ) ≤ 1 := by rw [div_le_one hp0]; exact hp.le
      exact Real.rpow_le_self_of_one_le (by norm_num) hle1
    calc
      (volume B)⁻¹ * (∫⁻ w in B, ‖Tg1 w‖ₑ)
          ≤ ((volume B)⁻¹ * ∫⁻ w in B, ‖Tg1 w‖ₑ ^ p) ^ (1 / p) := hhol
      _ ≤ ((volume B)⁻¹ * ∫⁻ w : ℂ, ‖Tg1 w‖ₑ ^ p) ^ (1 / p) :=
            ENNReal.rpow_le_rpow (mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _))
              (by positivity)
      _ = ((volume B)⁻¹) ^ (1 / p) * (∫⁻ w : ℂ, ‖Tg1 w‖ₑ ^ p) ^ (1 / p) :=
            ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
      _ ≤ ((volume B)⁻¹) ^ (1 / p) *
            (ENNReal.ofReal (4 * (pstar p - 1)) * (∫⁻ ζ in s1, ‖g ζ‖ₑ ^ p) ^ (1 / p)) :=
            mul_le_mul' le_rfl hTg1_Lp
      _ = ENNReal.ofReal (4 * (pstar p - 1)) *
            ((volume B)⁻¹ * ∫⁻ ζ in s1, ‖g ζ‖ₑ ^ p) ^ (1 / p) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]; ring
      _ ≤ ENNReal.ofReal (4 * (pstar p - 1)) *
            ((volume B)⁻¹ * ∫⁻ ζ in Metric.ball z (2 * ε), ‖g ζ‖ₑ ^ p) ^ (1 / p) :=
            mul_le_mul' le_rfl
              (ENNReal.rpow_le_rpow (mul_le_mul' le_rfl (lintegral_mono_set hs1_sub))
                (by positivity))
      _ = ENNReal.ofReal (4 * (pstar p - 1)) *
            (16 * ((volume (Metric.ball z (2 * ε)))⁻¹ *
              ∫⁻ ζ in Metric.ball z (2 * ε), ‖g ζ‖ₑ ^ p)) ^ (1 / p) := by
            congr 2
            rw [← hvol_ratio, mul_assoc, ← mul_assoc (volume (Metric.ball z (2 * ε))),
              ENNReal.mul_inv_cancel hvol2_pos.ne' hvol2_top, one_mul]
      _ = ENNReal.ofReal (4 * (pstar p - 1)) * (16 : ℝ≥0∞) ^ (1 / p) *
            ((volume (Metric.ball z (2 * ε)))⁻¹ *
              ∫⁻ ζ in Metric.ball z (2 * ε), ‖g ζ‖ₑ ^ p) ^ (1 / p) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), mul_assoc]
      _ ≤ ENNReal.ofReal (4 * (pstar p - 1)) * ENNReal.ofReal 16 *
            (hlMax (fun ζ => ‖g ζ‖ₑ ^ p) z) ^ (1 / p) := by
            refine mul_le_mul' (mul_le_mul' le_rfl h16_le) ?_
            exact ENNReal.rpow_le_rpow
              (le_iSup₂_of_le (2 * ε) (Set.mem_Ioi.mpr (by positivity)) le_rfl)
              (by positivity)
      _ = ENNReal.ofReal (16 * (4 * (pstar p - 1))) *
            (hlMax (fun ζ => ‖g ζ‖ₑ ^ p) z) ^ (1 / p) := by
            rw [← ENNReal.ofReal_mul (by linarith [one_le_pstar_sub_one hp]),
              mul_comm (4 * (pstar p - 1)) 16]
  exact hint_avg.trans (add_le_add (add_le_add le_rfl hterm2) hterm3)

/- Weak-type `(p, p)` inequality for the maximal truncated Beurling–Ahlfors operator. -/
private lemma weak_type_p_beurlingMax {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)] :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ {g : ℂ → ℂ}, MemLp g (ENNReal.ofReal p) volume →
      ∀ {t : ℝ≥0∞}, 0 < t → t ≠ ⊤ →
        volume {z : ℂ | t < beurlingMax g z} ≤ K * (t ^ p)⁻¹ * ∫⁻ w : ℂ, ‖g w‖ₑ ^ p := by
  have hp0 : 0 < p := by linarith
  let C := 4 * (pstar p - 1)
  have hC0 : 0 < C := by linarith [one_le_pstar_sub_one hp]
  refine ⟨25 * (3 * 160 : ℝ≥0∞) ^ p + 25 * (3 : ℝ≥0∞) ^ p * (ENNReal.ofReal C) ^ p +
      25 * (3 * ENNReal.ofReal (16 * C)) ^ p, ?_, ?_⟩
  · have h1 : (3 * 160 : ℝ≥0∞) ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp0.le (by finiteness)
    have h2 : (3 : ℝ≥0∞) ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp0.le (by finiteness)
    have h3 : (ENNReal.ofReal C) ^ p ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top
    have h4 : (3 * ENNReal.ofReal (16 * C)) ^ p ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg hp0.le (by finiteness)
    finiteness
  · intro g hg t ht0 ht_top
    let Tg : ℂ → ℂ := (beurlingLp hp (hg.toLp g) : ℂ → ℂ)
    let t1 : ℝ≥0∞ := t / (3 * 160)
    let t2 : ℝ≥0∞ := t / 3
    let t3 : ℝ≥0∞ := t / (3 * ENNReal.ofReal (16 * C))
    have ht1_pos : 0 < t1 := ENNReal.div_pos ht0.ne' (by finiteness)
    have ht1_top : t1 ≠ ⊤ := ENNReal.div_ne_top ht_top (by norm_num)
    have ht2_pos : 0 < t2 := ENNReal.div_pos ht0.ne' (by finiteness)
    have ht2_top : t2 ≠ ⊤ := ENNReal.div_ne_top ht_top (by norm_num)
    have ht3_pos : 0 < t3 := ENNReal.div_pos ht0.ne' (by finiteness)
    have ht3_top : t3 ≠ ⊤ := ENNReal.div_ne_top ht_top
      (mul_ne_zero (by norm_num) (ENNReal.ofReal_pos.mpr (by positivity)).ne')
    have hsub : {z : ℂ | t < beurlingMax g z} ⊆
        {z : ℂ | t1 < hlMax (fun ζ => ‖g ζ‖ₑ) z} ∪
        ({z : ℂ | t2 < hlMax (fun w => ‖Tg w‖ₑ) z} ∪
         {z : ℂ | t3 ^ p < hlMax (fun ζ => ‖g ζ‖ₑ ^ p) z}) := by
      intro z hz
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hnot
      obtain ⟨h1, h2, h3⟩ := hnot
      have hcot := cotlar_pointwise_bound hp hg z
      have h1' : 160 * hlMax (fun ζ => ‖g ζ‖ₑ) z ≤ t / 3 := by
        calc
          160 * hlMax (fun ζ => ‖g ζ‖ₑ) z ≤ 160 * (t / (3 * 160)) := mul_le_mul' le_rfl h1
          _ = t / 3 := by
                rw [ENNReal.div_eq_inv_mul,
                  ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
                  mul_comm (3⁻¹ : ℝ≥0∞), ← mul_assoc, ← mul_assoc,
                  ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul,
                  ← ENNReal.div_eq_inv_mul]
      have h3' :
          ENNReal.ofReal (16 * C) * (hlMax (fun ζ => ‖g ζ‖ₑ ^ p) z) ^ (1 / p) ≤ t / 3 := by
        have hr : (hlMax (fun ζ => ‖g ζ‖ₑ ^ p) z) ^ (1 / p) ≤ t3 := by
          calc
            (hlMax (fun ζ => ‖g ζ‖ₑ ^ p) z) ^ (1 / p) ≤ (t3 ^ p) ^ (1 / p) :=
                  ENNReal.rpow_le_rpow h3 (by positivity)
            _ = t3 := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
        calc
          ENNReal.ofReal (16 * C) * (hlMax (fun ζ => ‖g ζ‖ₑ ^ p) z) ^ (1 / p)
              ≤ ENNReal.ofReal (16 * C) * (t / (3 * ENNReal.ofReal (16 * C))) :=
                mul_le_mul' le_rfl hr
          _ = t / 3 := by
                have hne0 : ENNReal.ofReal (16 * C) ≠ 0 :=
                  (ENNReal.ofReal_pos.mpr (by positivity)).ne'
                rw [ENNReal.div_eq_inv_mul,
                  ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
                  mul_comm (3⁻¹ : ℝ≥0∞), ← mul_assoc, ← mul_assoc,
                  ENNReal.mul_inv_cancel hne0 ENNReal.ofReal_ne_top, one_mul,
                  ← ENNReal.div_eq_inv_mul]
      have hsum : t / 3 + t / 3 + t / 3 = t := by
        simp only [div_eq_mul_inv, ← add_mul]
        have h3t : t + t + t = 3 * t := by ring
        rw [h3t, mul_assoc, mul_comm t, ← mul_assoc,
          ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
      have hle : beurlingMax g z ≤ t :=
        hcot.trans ((add_le_add (add_le_add h1' h2) h3').trans hsum.le)
      exact not_lt_of_ge hle hz
    -- Apply weak-type bounds to each of the 3 pieces
    have hb1 : volume {z : ℂ | t1 < hlMax (fun ζ => ‖g ζ‖ₑ) z} ≤
        (25 * (3 * 160 : ℝ≥0∞) ^ p) * (t ^ p)⁻¹ * ∫⁻ w : ℂ, ‖g w‖ₑ ^ p := by
      have hw := weak_type_p_hlMax hp (fun ζ => ‖g ζ‖ₑ) hg.aestronglyMeasurable.eNorm
        ht1_pos ht1_top
      have ht1p_pos : 0 < t1 ^ p := ENNReal.rpow_pos ht1_pos ht1_top
      have ht1p_top : t1 ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp0.le ht1_top
      have hmul := mul_le_mul' (le_refl (t1 ^ p)⁻¹) hw
      rw [← mul_assoc, ENNReal.inv_mul_cancel ht1p_pos.ne' ht1p_top, one_mul] at hmul
      refine hmul.trans_eq ?_
      have ht1p : (t1 ^ p)⁻¹ = (3 * 160 : ℝ≥0∞) ^ p * (t ^ p)⁻¹ := by
        dsimp only [t1]
        rw [ENNReal.div_rpow_of_nonneg _ _ hp0.le, div_eq_mul_inv,
          ENNReal.mul_inv (Or.inl (ENNReal.rpow_pos ht0 ht_top).ne')
            (Or.inl (ENNReal.rpow_ne_top_of_nonneg hp0.le ht_top)),
          inv_inv, mul_comm]
      rw [ht1p]; ring
    have hb2 : volume {z : ℂ | t2 < hlMax (fun w => ‖Tg w‖ₑ) z} ≤
        (25 * (3 : ℝ≥0∞) ^ p * (ENNReal.ofReal C) ^ p) * (t ^ p)⁻¹ * ∫⁻ w : ℂ, ‖g w‖ₑ ^ p := by
      have hw := weak_type_p_hlMax hp (fun w => ‖Tg w‖ₑ)
        (Lp.memLp (beurlingLp hp (hg.toLp g))).aestronglyMeasurable.eNorm ht2_pos ht2_top
      have ht2p_pos : 0 < t2 ^ p := ENNReal.rpow_pos ht2_pos ht2_top
      have ht2p_top : t2 ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp0.le ht2_top
      have hmul := mul_le_mul' (le_refl (t2 ^ p)⁻¹) hw
      rw [← mul_assoc, ENNReal.inv_mul_cancel ht2p_pos.ne' ht2p_top, one_mul] at hmul
      have hTg_int : (∫⁻ w : ℂ, ‖Tg w‖ₑ ^ p) ≤ (ENNReal.ofReal C) ^ p * ∫⁻ w : ℂ, ‖g w‖ₑ ^ p := by
        have hle := eLpNorm_beurlingLp_le hp (hg.toLp g)
        have hp_ne0 : ENNReal.ofReal p ≠ 0 := by simp [hp0]
        rw [eLpNorm_congr_ae hg.coeFn_toLp,
          eLpNorm_eq_eLpNorm' hp_ne0 ENNReal.ofReal_ne_top (Lp.memLp _).aestronglyMeasurable,
          eLpNorm_eq_eLpNorm' hp_ne0 ENNReal.ofReal_ne_top hg.aestronglyMeasurable,
          eLpNorm', eLpNorm', ENNReal.toReal_ofReal hp0.le] at hle
        have hpow := ENNReal.rpow_le_rpow hle hp0.le
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
          ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul,
          one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at hpow
        exact hpow
      have ht2p : (t2 ^ p)⁻¹ = (3 : ℝ≥0∞) ^ p * (t ^ p)⁻¹ := by
        dsimp only [t2]
        rw [ENNReal.div_rpow_of_nonneg _ _ hp0.le, div_eq_mul_inv,
          ENNReal.mul_inv (Or.inl (ENNReal.rpow_pos ht0 ht_top).ne')
            (Or.inl (ENNReal.rpow_ne_top_of_nonneg hp0.le ht_top)),
          inv_inv, mul_comm]
      calc
        volume {z : ℂ | t2 < hlMax (fun w => ‖Tg w‖ₑ) z}
            ≤ (t2 ^ p)⁻¹ * (25 * ∫⁻ w : ℂ, ‖Tg w‖ₑ ^ p) := hmul
        _ ≤ (t2 ^ p)⁻¹ * (25 * ((ENNReal.ofReal C) ^ p * ∫⁻ w : ℂ, ‖g w‖ₑ ^ p)) :=
              mul_le_mul' le_rfl (mul_le_mul' le_rfl hTg_int)
        _ = (25 * (3 : ℝ≥0∞) ^ p * (ENNReal.ofReal C) ^ p) * (t ^ p)⁻¹ *
              ∫⁻ w : ℂ, ‖g w‖ₑ ^ p := by
              rw [ht2p]; ring
    have hb3 : volume {z : ℂ | t3 ^ p < hlMax (fun ζ => ‖g ζ‖ₑ ^ p) z} ≤
        (25 * (3 * ENNReal.ofReal (16 * C)) ^ p) * (t ^ p)⁻¹ * ∫⁻ w : ℂ, ‖g w‖ₑ ^ p := by
      have ht3p_pos : 0 < t3 ^ p := ENNReal.rpow_pos ht3_pos ht3_top
      have ht3p_top : t3 ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp0.le ht3_top
      have hw := weak_type_one_hlMax (fun ζ => ‖g ζ‖ₑ ^ p) ht3p_pos ht3p_top
      have hmul := mul_le_mul' (le_refl (t3 ^ p)⁻¹) hw
      rw [← mul_assoc, ENNReal.inv_mul_cancel ht3p_pos.ne' ht3p_top, one_mul] at hmul
      refine hmul.trans_eq ?_
      have ht3p : (t3 ^ p)⁻¹ = (3 * ENNReal.ofReal (16 * C)) ^ p * (t ^ p)⁻¹ := by
        dsimp only [t3]
        rw [ENNReal.div_rpow_of_nonneg _ _ hp0.le, div_eq_mul_inv,
          ENNReal.mul_inv (Or.inl (ENNReal.rpow_pos ht0 ht_top).ne')
            (Or.inl (ENNReal.rpow_ne_top_of_nonneg hp0.le ht_top)),
          inv_inv, mul_comm]
      rw [ht3p]; ring
    calc
      volume {z : ℂ | t < beurlingMax g z}
          ≤ volume ({z : ℂ | t1 < hlMax (fun ζ => ‖g ζ‖ₑ) z} ∪
              ({z : ℂ | t2 < hlMax (fun w => ‖Tg w‖ₑ) z} ∪
               {z : ℂ | t3 ^ p < hlMax (fun ζ => ‖g ζ‖ₑ ^ p) z})) := measure_mono hsub
      _ ≤ volume {z : ℂ | t1 < hlMax (fun ζ => ‖g ζ‖ₑ) z} +
            (volume {z : ℂ | t2 < hlMax (fun w => ‖Tg w‖ₑ) z} +
             volume {z : ℂ | t3 ^ p < hlMax (fun ζ => ‖g ζ‖ₑ ^ p) z}) :=
            (measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))
      _ ≤ (25 * (3 * 160 : ℝ≥0∞) ^ p) * (t ^ p)⁻¹ * (∫⁻ w : ℂ, ‖g w‖ₑ ^ p) +
            ((25 * (3 : ℝ≥0∞) ^ p * (ENNReal.ofReal C) ^ p) * (t ^ p)⁻¹ *
                (∫⁻ w : ℂ, ‖g w‖ₑ ^ p) +
             (25 * (3 * ENNReal.ofReal (16 * C)) ^ p) * (t ^ p)⁻¹ *
                (∫⁻ w : ℂ, ‖g w‖ₑ ^ p)) :=
            add_le_add hb1 (add_le_add hb2 hb3)
      _ = _ := by ring

/- Almost everywhere convergence of the truncated Beurling–Ahlfors integrals for `f ∈ L^p(ℂ)`. -/
private lemma ae_tendsto_beurlingTrunc {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    {f : ℂ → ℂ} (hf : MemLp f (ENNReal.ofReal p) volume) :
    ∀ᵐ z ∂volume, Tendsto (fun ε : ℝ => beurlingTrunc ε f z) (𝓝[Set.Ioi 0] 0)
      (𝓝 ((beurlingLp hp (hf.toLp f) : ℂ → ℂ) z)) := by
  have hp0 : 0 < p := by linarith
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le
  let Tf : ℂ → ℂ := (beurlingLp hp (hf.toLp f) : ℂ → ℂ)
  obtain ⟨K, hK_ne, hweak_all⟩ := weak_type_p_beurlingMax hp
  -- For each `δ > 0`, the oscillation set `{z | ∀ r > 0, ∃ ε ∈ (0, r), δ < ‖B_ε f - Tf‖}` is null
  have hbad_zero : ∀ δ : ℝ, 0 < δ →
      volume {z : ℂ | ∀ r : ℝ, 0 < r → ∃ ε ∈ Set.Ioo (0 : ℝ) r,
        ENNReal.ofReal δ < ‖beurlingTrunc ε f z - Tf z‖ₑ} = 0 := by
    intro δ hδ
    let Bad := {z : ℂ | ∀ r : ℝ, 0 < r → ∃ ε ∈ Set.Ioo (0 : ℝ) r,
      ENNReal.ofReal δ < ‖beurlingTrunc ε f z - Tf z‖ₑ}
    have ht_pos : 0 < ENNReal.ofReal (δ / 4) := ENNReal.ofReal_pos.mpr (by positivity)
    let K0 : ℝ≥0∞ :=
      (K + (ENNReal.ofReal (4 * (pstar p - 1))) ^ p) * ((ENNReal.ofReal (δ / 4)) ^ p)⁻¹
    have hK0_ne : K0 ≠ ⊤ := by
      have h1 : (ENNReal.ofReal (4 * (pstar p - 1))) ^ p ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top
      have h2 : ((ENNReal.ofReal (δ / 4)) ^ p)⁻¹ ≠ ⊤ :=
        ENNReal.inv_ne_top.mpr (ENNReal.rpow_pos ht_pos ENNReal.ofReal_ne_top).ne'
      finiteness
    have hbound_eta : ∀ η : ℝ, 0 < η → volume Bad ≤ K0 * ENNReal.ofReal (η ^ p) := by
      intro η hη
      obtain ⟨φ, hφ_supp, hφ_smooth, hφ_dist⟩ :=
        hf.exist_eLpNorm_sub_le ENNReal.ofReal_ne_top hp1 hη
      have hφ_mem : MemLp φ (ENNReal.ofReal p) volume :=
        hφ_smooth.continuous.memLp_of_hasCompactSupport hφ_supp
      let g : ℂ → ℂ := f - φ
      have hg : MemLp g (ENNReal.ofReal p) volume := hf.sub hφ_mem
      let Tg : ℂ → ℂ := (beurlingLp hp (hg.toLp g) : ℂ → ℂ)
      let Tφ : ℂ → ℂ := (beurlingLp hp (hφ_mem.toLp φ) : ℂ → ℂ)
      let φ_sch : SchwartzMap ℂ ℂ := hφ_supp.toSchwartzMap hφ_smooth
      have hφ_int : Integrable φ := φ_sch.integrable (μ := volume)
      have hfφ_int : Integrable (𝓕 φ) := by
        let s : SchwartzMap ℂ ℂ := 𝓕 φ_sch
        have h := s.integrable (μ := volume)
        have heq : (⇑s : ℂ → ℂ) = 𝓕 φ := rfl
        rwa [heq] at h
      have hsplit_ae : ∀ᵐ z ∂volume,
          Tφ z = beurlingTransform φ z ∧ Tf z - Tφ z = Tg z := by
        have h1 := beurlingLp_smooth_ae_eq hp hφ_supp hφ_smooth
        have h2 : hf.toLp f - hφ_mem.toLp φ = hg.toLp g := by
          apply Lp.ext
          filter_upwards [Lp.coeFn_sub (hf.toLp f) (hφ_mem.toLp φ), hf.coeFn_toLp,
            hφ_mem.coeFn_toLp, hg.coeFn_toLp] with z hsub hf1 hφ1 hg1
          rw [hsub, Pi.sub_apply, hf1, hφ1, hg1]; rfl
        have h3 : beurlingLp hp (hf.toLp f) - beurlingLp hp (hφ_mem.toLp φ) =
            beurlingLp hp (hg.toLp g) := by
          rw [← map_sub, h2]
        filter_upwards [h1, Lp.coeFn_sub (beurlingLp hp (hf.toLp f))
          (beurlingLp hp (hφ_mem.toLp φ))] with z hz1 hz2
        refine ⟨hz1, ?_⟩
        change (beurlingLp hp (hf.toLp f) : ℂ → ℂ) z - (beurlingLp hp (hφ_mem.toLp φ) : ℂ → ℂ) z =
          (beurlingLp hp (hg.toLp g) : ℂ → ℂ) z
        rw [← h3]
        exact hz2.symm
      let Nnull : Set ℂ := {z : ℂ | ¬ (Tφ z = beurlingTransform φ z ∧ Tf z - Tφ z = Tg z)}
      have hN_zero : volume Nnull = 0 := ae_iff.mp hsplit_ae
      have hsub : Bad ⊆ Nnull ∪
          ({z : ℂ | ENNReal.ofReal (δ / 4) < beurlingMax g z} ∪
           {z : ℂ | ENNReal.ofReal (δ / 4) < ‖Tg z‖ₑ}) := by
        intro z hz
        by_cases hN : z ∈ Nnull
        · exact Or.inl hN
        · right
          simp only [Nnull, Set.mem_ofPred_eq, not_not] at hN
          obtain ⟨hTφ_eq, hTsub⟩ := hN
          have hlim_φ : Tendsto (fun ε : ℝ => beurlingTrunc ε φ z) (𝓝[Set.Ioi 0] 0)
              (𝓝 (Tφ z)) := by
            rw [hTφ_eq, beurlingTransform_eq_fourierInv_of_fourier_integrable
              hφ_smooth.continuous hφ_int hfφ_int z]
            exact tendsto_beurlingTrunc_of_fourier_integrable hφ_smooth.continuous hφ_int hfφ_int z
          have hev := Metric.tendsto_nhds.mp hlim_φ (δ / 2) (by positivity)
          rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
          obtain ⟨r, hr_pos, hr_spec⟩ := hev
          obtain ⟨ε, hε_mem, hε_gt⟩ := hz r hr_pos
          have hφ_small : ‖beurlingTrunc ε φ z - Tφ z‖ < δ / 2 := by
            have hdist : dist ε 0 < r := by
              rw [Real.dist_eq, sub_zero, abs_of_pos hε_mem.1]; exact hε_mem.2
            simpa [dist_eq_norm] using hr_spec hdist hε_mem.1
          have hφ_enorm : ‖beurlingTrunc ε φ z - Tφ z‖ₑ ≤ ENNReal.ofReal (δ / 2) := by
            rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hφ_small.le
          have hsplit_val : beurlingTrunc ε f z - Tf z =
              beurlingTrunc ε g z - Tg z + (beurlingTrunc ε φ z - Tφ z) := by
            have htr := beurlingTrunc_sub_of_memLp hp hε_mem.1 hf hφ_mem z
            change beurlingTrunc ε g z = beurlingTrunc ε f z - beurlingTrunc ε φ z at htr
            rw [htr, ← hTsub]
            ring
          by_contra hnot
          simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hnot
          have hle_g : ‖beurlingTrunc ε g z‖ₑ ≤ ENNReal.ofReal (δ / 4) :=
            (le_iSup₂_of_le ε (Set.mem_Ioi.mpr hε_mem.1) le_rfl).trans hnot.1
          have hle_tot : ‖beurlingTrunc ε f z - Tf z‖ₑ ≤ ENNReal.ofReal δ := by
            rw [hsplit_val]
            calc
              ‖beurlingTrunc ε g z - Tg z + (beurlingTrunc ε φ z - Tφ z)‖ₑ
                  ≤ ‖beurlingTrunc ε g z - Tg z‖ₑ + ‖beurlingTrunc ε φ z - Tφ z‖ₑ :=
                    eNorm_add_le _ _
              _ ≤ (‖beurlingTrunc ε g z‖ₑ + ‖Tg z‖ₑ) + ‖beurlingTrunc ε φ z - Tφ z‖ₑ :=
                    add_le_add eNorm_sub_le le_rfl
              _ ≤ (ENNReal.ofReal (δ / 4) + ENNReal.ofReal (δ / 4)) + ENNReal.ofReal (δ / 2) :=
                    add_le_add (add_le_add hle_g hnot.2) hφ_enorm
              _ = ENNReal.ofReal δ := by
                    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
                      ← ENNReal.ofReal_add (by positivity) (by positivity)]
                    congr 1; ring
          exact not_lt_of_ge hle_tot hε_gt
      have hweak := hweak_all hg ht_pos ENNReal.ofReal_ne_top
      have hmarkov : volume {z : ℂ | ENNReal.ofReal (δ / 4) < ‖Tg z‖ₑ} ≤
          ((ENNReal.ofReal (δ / 4)) ^ p)⁻¹ * (ENNReal.ofReal (4 * (pstar p - 1))) ^ p *
            ∫⁻ w : ℂ, ‖g w‖ₑ ^ p := by
        have ht_p_pos : 0 < (ENNReal.ofReal (δ / 4)) ^ p :=
          ENNReal.rpow_pos ht_pos ENNReal.ofReal_ne_top
        have ht_p_top : (ENNReal.ofReal (δ / 4)) ^ p ≠ ⊤ :=
          ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top
        have hm := mul_meas_ge_le_lintegral₀
          ((Lp.memLp (beurlingLp hp (hg.toLp g))).aestronglyMeasurable.eNorm.pow_const p)
          ((ENNReal.ofReal (δ / 4)) ^ p)
        have hsub_m : {z : ℂ | ENNReal.ofReal (δ / 4) < ‖Tg z‖ₑ} ⊆
            {z : ℂ | (ENNReal.ofReal (δ / 4)) ^ p ≤ ‖Tg z‖ₑ ^ p} := fun z hz =>
          ENNReal.rpow_le_rpow (le_of_lt hz) hp0.le
        have hTg_int : (∫⁻ w : ℂ, ‖Tg w‖ₑ ^ p) ≤
            (ENNReal.ofReal (4 * (pstar p - 1))) ^ p * ∫⁻ w : ℂ, ‖g w‖ₑ ^ p := by
          have hle := eLpNorm_beurlingLp_le hp (hg.toLp g)
          have hp_ne0 : ENNReal.ofReal p ≠ 0 := by simp [hp0]
          rw [eLpNorm_congr_ae hg.coeFn_toLp,
            eLpNorm_eq_eLpNorm' hp_ne0 ENNReal.ofReal_ne_top (Lp.memLp _).aestronglyMeasurable,
            eLpNorm_eq_eLpNorm' hp_ne0 ENNReal.ofReal_ne_top hg.aestronglyMeasurable,
            eLpNorm', eLpNorm', ENNReal.toReal_ofReal hp0.le] at hle
          have hpow := ENNReal.rpow_le_rpow hle hp0.le
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
            ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul,
            one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at hpow
          exact hpow
        have h1 : (ENNReal.ofReal (δ / 4)) ^ p *
            volume {z : ℂ | ENNReal.ofReal (δ / 4) < ‖Tg z‖ₑ} ≤
            (ENNReal.ofReal (4 * (pstar p - 1))) ^ p * ∫⁻ w : ℂ, ‖g w‖ₑ ^ p :=
          ((mul_le_mul' le_rfl (measure_mono hsub_m)).trans hm).trans hTg_int
        have h2 := mul_le_mul' (le_refl ((ENNReal.ofReal (δ / 4)) ^ p)⁻¹) h1
        rw [← mul_assoc, ENNReal.inv_mul_cancel ht_p_pos.ne' ht_p_top, one_mul, ← mul_assoc] at h2
        exact h2
      have hg_int_le : (∫⁻ w : ℂ, ‖g w‖ₑ ^ p) ≤ ENNReal.ofReal (η ^ p) := by
        have hp_ne0 : ENNReal.ofReal p ≠ 0 := by simp [hp0]
        rw [eLpNorm_eq_eLpNorm' hp_ne0 ENNReal.ofReal_ne_top hg.aestronglyMeasurable,
          eLpNorm', ENNReal.toReal_ofReal hp0.le] at hφ_dist
        have hpow := ENNReal.rpow_le_rpow hφ_dist hp0.le
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
          ENNReal.ofReal_rpow_of_pos hη] at hpow
        exact hpow
      calc
        volume Bad ≤ volume (Nnull ∪ ({z : ℂ | ENNReal.ofReal (δ / 4) < beurlingMax g z} ∪
            {z : ℂ | ENNReal.ofReal (δ / 4) < ‖Tg z‖ₑ})) := measure_mono hsub
        _ ≤ volume Nnull + (volume {z : ℂ | ENNReal.ofReal (δ / 4) < beurlingMax g z} +
            volume {z : ℂ | ENNReal.ofReal (δ / 4) < ‖Tg z‖ₑ}) :=
            (measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))
        _ = volume {z : ℂ | ENNReal.ofReal (δ / 4) < beurlingMax g z} +
            volume {z : ℂ | ENNReal.ofReal (δ / 4) < ‖Tg z‖ₑ} := by rw [hN_zero, zero_add]
        _ ≤ K * ((ENNReal.ofReal (δ / 4)) ^ p)⁻¹ * (∫⁻ w : ℂ, ‖g w‖ₑ ^ p) +
            ((ENNReal.ofReal (δ / 4)) ^ p)⁻¹ * (ENNReal.ofReal (4 * (pstar p - 1))) ^ p *
              (∫⁻ w : ℂ, ‖g w‖ₑ ^ p) := add_le_add hweak hmarkov
        _ = K0 * (∫⁻ w : ℂ, ‖g w‖ₑ ^ p) := by dsimp only [K0]; ring
        _ ≤ K0 * ENNReal.ofReal (η ^ p) := mul_le_mul' le_rfl hg_int_le
    by_contra hne
    by_cases hK0_zero : K0 = 0
    · have h0 := hbound_eta 1 one_pos
      rw [hK0_zero, zero_mul] at h0
      exact hne (le_antisymm h0 zero_le)
    · let c : ℝ := K0.toReal
      have hc_pos : 0 < c := ENNReal.toReal_pos hK0_zero hK0_ne
      have hK0_eq : ENNReal.ofReal c = K0 := ENNReal.ofReal_toReal hK0_ne
      obtain ⟨a, ha_pos, ha_lt⟩ : ∃ a : ℝ, 0 < a ∧ ENNReal.ofReal a < volume Bad := by
        by_cases htop : volume Bad = ⊤
        · exact ⟨1, one_pos, by rw [htop]; exact ENNReal.ofReal_lt_top⟩
        · have hv_pos : 0 < (volume Bad).toReal := ENNReal.toReal_pos hne htop
          refine ⟨(volume Bad).toReal / 2, by linarith, ?_⟩
          conv_rhs => rw [← ENNReal.ofReal_toReal htop]
          exact (ENNReal.ofReal_lt_ofReal_iff hv_pos).mpr (by linarith)
      let η : ℝ := (a / c) ^ (1 / p)
      have hη_pos : 0 < η := Real.rpow_pos_of_pos (div_pos ha_pos hc_pos) _
      have hηp : η ^ p = a / c := by
        dsimp only [η]
        rw [← Real.rpow_mul (div_pos ha_pos hc_pos).le, one_div_mul_cancel hp0.ne', Real.rpow_one]
      have hle := hbound_eta η hη_pos
      rw [hηp, ← hK0_eq, ← ENNReal.ofReal_mul hc_pos.le,
        mul_div_cancel₀ _ hc_pos.ne'] at hle
      exact not_lt_of_ge hle ha_lt
  -- Combine countably many thresholds `δ_m = 1 / (m + 1)`
  rw [ae_iff]
  have hsub_union :
      {z : ℂ | ¬ Tendsto (fun ε : ℝ => beurlingTrunc ε f z) (𝓝[Set.Ioi 0] 0) (𝓝 (Tf z))} ⊆
      ⋃ m : ℕ, {z : ℂ | ∀ r : ℝ, 0 < r → ∃ ε ∈ Set.Ioo (0 : ℝ) r,
        ENNReal.ofReal (1 / ((m : ℝ) + 1)) < ‖beurlingTrunc ε f z - Tf z‖ₑ} := by
    intro z hz
    simp only [Set.mem_ofPred_eq] at hz
    rw [Metric.tendsto_nhds] at hz
    push Not at hz
    obtain ⟨δ, hδ_pos, hnot⟩ := hz
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ)
    have hm1 : 0 < (m : ℝ) + 1 := by positivity
    have hδ_lt : 1 / ((m : ℝ) + 1) < δ := by
      rw [div_lt_iff₀ hm1]
      have h1 : 1 < (m : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hm
      nlinarith
    refine Set.mem_iUnion.mpr ⟨m, ?_⟩
    intro r hr
    by_contra hall
    push Not at hall
    apply hnot
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨r, hr, fun ε hε_dist hε_pos => ?_⟩
    have hε_pos' : 0 < ε := hε_pos
    have hε_lt : ε < r := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos'] at hε_dist
      exact hε_dist
    have hle := hall ε ⟨hε_pos', hε_lt⟩
    rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
    simp only [not_le, dist_eq_norm]
    exact lt_of_le_of_lt hle hδ_lt
  exact measure_mono_null hsub_union (measure_iUnion_null fun m => hbad_zero _ (by positivity))

/-- **Bañuelos–Wang $4(p^* - 1)$ bound for the Beurling–Ahlfors transform.** For every real
$p > 1$, let $p^* = \max(p, p/(p - 1))$ and let $B$ be the Beurling–Ahlfors principal-value
transform on $\mathbb{C}$. Then $4(p^* - 1)$ is an admissible $L^p$ bound constant for $B$:
$\|Bf\|_{L^p} \le 4(p^* - 1)\,\|f\|_{L^p}$ in $[0, \infty]$ for every almost everywhere
strongly measurable $f : \mathbb{C} \to \mathbb{C}$.

Source: [Bañuelos and Wang (1995), Theorem 1, p. 577][banuelos1995martingales] (via the
sharp martingale transform inequality of
[Burkholder (1984), Theorem 1.1][burkholder1984martingale]). -/
theorem isBound_four_mul_pstar_sub_one {p : ℝ} (hp : 1 < p) :
    IsBound p (4 * (pstar p - 1)) := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨hp1⟩
  have hC0 : 0 < 4 * (pstar p - 1) := by linarith [one_le_pstar_sub_one hp]
  intro f _hf_meas
  by_cases htop : eLpNorm f (ENNReal.ofReal p) volume = ⊤
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC0).ne']
    exact le_top
  · have hf : MemLp f (ENNReal.ofReal p) volume := lt_top_iff_ne_top.mpr htop
    have hae_eq : beurlingTransform f =ᵐ[volume] (beurlingLp hp (hf.toLp f) : ℂ → ℂ) := by
      filter_upwards [ae_tendsto_beurlingTrunc hp hf] with z hz
      exact hz.limUnder_eq
    rw [eLpNorm_congr_ae hae_eq]
    calc
      eLpNorm (beurlingLp hp (hf.toLp f) : ℂ → ℂ) (ENNReal.ofReal p) volume
          ≤ ENNReal.ofReal (4 * (pstar p - 1)) *
              eLpNorm (hf.toLp f : ℂ → ℂ) (ENNReal.ofReal p) volume :=
            eLpNorm_beurlingLp_le hp (hf.toLp f)
      _ = ENNReal.ofReal (4 * (pstar p - 1)) * eLpNorm f (ENNReal.ofReal p) volume := by
            rw [eLpNorm_congr_ae hf.coeFn_toLp]

/- **Bañuelos–Wang upper bound on `beurlingNorm p`.** For every `p > 1`,
`‖B‖_p ≤ 4 (p* - 1)`. -/
theorem beurlingNorm_le_four_mul_pstar_sub_one {p : ℝ} (hp : 1 < p) :
    beurlingNorm p ≤ 4 * (pstar p - 1) :=
  beurlingNorm_le_of_isBound (by linarith [one_le_pstar_sub_one hp])
    (isBound_four_mul_pstar_sub_one hp)

/-! ### Generic constant: a `C_c^∞` bound is an admissible `L^p` bound

The `L^p` extension and almost-everywhere convergence above do not depend on the constant
`4 (p* - 1)`; they only use that some bound exists. The theorem below records this, so a sharper
bound on smooth compactly supported functions (e.g. the Bañuelos–Janakiraman bound) transfers to
`IsBound` with the same constant. -/

private lemma norm_beurlingOnSmoothLM_le_of_smooth_bound {p C : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] (hC : 0 ≤ C)
    (hsm : ∀ f : ℂ → ℂ, HasCompactSupport f → ContDiff ℝ (⊤ : ℕ∞) f →
      eLpNorm (beurlingTransform f) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume)
    (x : smoothSubmodule p) :
    ‖beurlingOnSmoothLM hp x‖ ≤ C * ‖x‖ := by
  let rx := Classical.choose x.2
  have hrx_ae : (x.1 : ℂ → ℂ) =ᵐ[volume] rx := (Classical.choose_spec x.2).1
  have hrx_supp : HasCompactSupport rx := (Classical.choose_spec x.2).2.1
  have hrx_sm : ContDiff ℝ (⊤ : ℕ∞) rx := (Classical.choose_spec x.2).2.2
  have hle := hsm rx hrx_supp hrx_sm
  have hmemB := memLp_beurlingTransform_of_smooth hp hrx_supp hrx_sm
  have hmemR : MemLp rx (ENNReal.ofReal p) volume :=
    hrx_sm.continuous.memLp_of_hasCompactSupport hrx_supp
  rw [Lp.norm_def, show ‖x‖ = (eLpNorm rx (ENNReal.ofReal p) volume).toReal from by
    change ‖x.1‖ = _
    rw [Lp.norm_def, eLpNorm_congr_ae hrx_ae]]
  have htoLp_eq : eLpNorm ((beurlingOnSmoothLM hp x : Lp ℂ (ENNReal.ofReal p) volume) : ℂ → ℂ)
      (ENNReal.ofReal p) volume = eLpNorm (beurlingTransform rx) (ENNReal.ofReal p) volume :=
    eLpNorm_congr_ae hmemB.coeFn_toLp
  rw [htoLp_eq]
  have htoReal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hmemR.eLpNorm_ne_top) hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] at htoReal

private lemma opNorm_beurlingLp_le_of_smooth_bound {p C : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] (hC : 0 ≤ C)
    (hsm : ∀ f : ℂ → ℂ, HasCompactSupport f → ContDiff ℝ (⊤ : ℕ∞) f →
      eLpNorm (beurlingTransform f) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume) :
    ‖beurlingLp hp‖ ≤ C := by
  have h1 : ‖beurlingOnSmoothCLM hp‖ ≤ C :=
    ContinuousLinearMap.opNorm_le_bound (beurlingOnSmoothCLM hp) hC fun x => by
      simpa only [beurlingOnSmoothCLM, LinearMap.mkContinuous_apply] using
        norm_beurlingOnSmoothLM_le_of_smooth_bound hp hC hsm x
  have h2 : ‖beurlingLp hp‖ ≤ ((1 : NNReal) : ℝ) * ‖beurlingOnSmoothCLM hp‖ :=
    ContinuousLinearMap.opNorm_extend_le (N := (1 : NNReal)) (beurlingOnSmoothCLM hp)
      (denseRange_smoothSubmodule_subtypeL (p := p)) (fun x => by simp)
  simpa using h2.trans (by simpa using h1)

/-- **Density transfer for $L^p$ bounds of the Beurling–Ahlfors transform.** Let $p > 1$ and
$C > 0$ be real numbers. If the Beurling–Ahlfors principal-value transform $B$ satisfies
$\|Bf\|_{L^p} \le C\,\|f\|_{L^p}$ in $[0, \infty]$ for every smooth compactly supported
$f : \mathbb{C} \to \mathbb{C}$, then $C$ is an admissible $L^p$ bound constant for $B$ on all
almost everywhere strongly measurable functions $f : \mathbb{C} \to \mathbb{C}$.

Source: derived here (Calderón–Zygmund density extension via Cotlar's inequality and
almost-everywhere convergence of the principal-value truncations on $L^p$). -/
theorem isBound_of_smooth_bound {p C : ℝ} (hp : 1 < p) (hC : 0 < C)
    (hsm : ∀ f : ℂ → ℂ, HasCompactSupport f → ContDiff ℝ (⊤ : ℕ∞) f →
      eLpNorm (beurlingTransform f) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume) :
    IsBound p C := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨hp1⟩
  intro f _hf_meas
  by_cases htop : eLpNorm f (ENNReal.ofReal p) volume = ⊤
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC).ne']
    exact le_top
  · have hf : MemLp f (ENNReal.ofReal p) volume := lt_top_iff_ne_top.mpr htop
    have hae_eq : beurlingTransform f =ᵐ[volume] (beurlingLp hp (hf.toLp f) : ℂ → ℂ) := by
      filter_upwards [ae_tendsto_beurlingTrunc hp hf] with z hz
      exact hz.limUnder_eq
    rw [eLpNorm_congr_ae hae_eq]
    have hnorm : ‖beurlingLp hp (hf.toLp f)‖ ≤ C * ‖hf.toLp f‖ :=
      (ContinuousLinearMap.le_opNorm (beurlingLp hp) _).trans
        (mul_le_mul_of_nonneg_right (opNorm_beurlingLp_le_of_smooth_bound hp hC.le hsm)
          (norm_nonneg _))
    rw [Lp.norm_def, Lp.norm_def] at hnorm
    have hne1 : eLpNorm (beurlingLp hp (hf.toLp f) : ℂ → ℂ) (ENNReal.ofReal p) volume ≠ ⊤ :=
      (Lp.memLp _).eLpNorm_ne_top
    have hne2 : eLpNorm (hf.toLp f : ℂ → ℂ) (ENNReal.ofReal p) volume ≠ ⊤ :=
      (Lp.memLp _).eLpNorm_ne_top
    rw [← eLpNorm_congr_ae hf.coeFn_toLp, ← ENNReal.ofReal_toReal hne1,
      ← ENNReal.ofReal_toReal hne2, ← ENNReal.ofReal_mul hC.le]
    exact ENNReal.ofReal_le_ofReal hnorm

/-! ### Public Fourier-side interface

The Fourier formula for `B`, the Plancherel-type pairing identity and continuity of `Bf` on
`C_c^∞` are used by the conformal-martingale (Bañuelos–Janakiraman) route in
`MathlibExt.Analysis.BeurlingAhlforsConformalBound`. They are restated here, in public form,
from the private lemmas above. -/

/- **Fourier formula for the Beurling–Ahlfors transform.** For `f` continuous and integrable
with integrable Fourier transform, `Bf = 𝓕⁻¹((conj ξ / ξ) · 𝓕f)` pointwise. -/
theorem beurlingTransform_eq_fourierInv_conj_div {f : ℂ → ℂ}
    (hf_cont : Continuous f) (hf_int : Integrable f) (hff_int : Integrable (𝓕 f)) (z : ℂ) :
    beurlingTransform f z = 𝓕⁻ (fun ξ => conj ξ / ξ * 𝓕 f ξ) z :=
  beurlingTransform_eq_fourierInv_of_fourier_integrable hf_cont hf_int hff_int z

/- **Pairing identity for the Beurling–Ahlfors transform.** For `f` continuous and integrable
with integrable Fourier transform and `g` integrable,
`∫ Bf · conj g = ∫ (conj ξ / ξ) · 𝓕f ξ · conj (𝓕g ξ) dξ`. -/
theorem integral_beurlingTransform_mul_conj {f g : ℂ → ℂ}
    (hf_cont : Continuous f) (hf_int : Integrable f) (hff_int : Integrable (𝓕 f))
    (hg_int : Integrable g) :
    (∫ z : ℂ, beurlingTransform f z * conj (g z)) =
      ∫ ξ : ℂ, conj ξ / ξ * 𝓕 f ξ * conj (𝓕 g ξ) := by
  have h := integral_fourierInv_mul_conj measurable_beurlingMult norm_beurlingMult_le hff_int hg_int
  simp only [beurlingMult] at h
  rw [← h]
  congr 1
  funext z
  rw [beurlingTransform_eq_fourierInv_conj_div hf_cont hf_int hff_int]

/- `Bf` is continuous for `f ∈ C_c^∞`. -/
theorem continuous_beurlingTransform_of_smooth {f : ℂ → ℂ}
    (hf_supp : HasCompactSupport f) (hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f) :
    Continuous (beurlingTransform f) :=
  beurlingTransform_continuous_of_smooth hf_supp hf_smooth

/-! ### Almost-everywhere linearity of `B` on `L^p`

`B f` agrees almost everywhere with the bounded extension `beurlingLp` on every `f ∈ L^p`
(`ae_tendsto_beurlingTrunc`), so `B` is almost everywhere additive and homogeneous there. Used by
the Riesz–Thorin interpolation in `MathlibExt.Analysis.BeurlingAhlforsInterpolation`. -/

private lemma fact_one_le_ofReal {p : ℝ} (hp : 1 < p) : Fact (1 ≤ ENNReal.ofReal p) :=
  ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le⟩

private lemma beurlingTransform_ae_eq_beurlingLp {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] {f : ℂ → ℂ} (hf : MemLp f (ENNReal.ofReal p) volume) :
    beurlingTransform f =ᵐ[volume] (beurlingLp hp (hf.toLp f) : ℂ → ℂ) := by
  filter_upwards [ae_tendsto_beurlingTrunc hp hf] with z hz
  exact hz.limUnder_eq

/- **`B` is almost everywhere additive on `L^p`** (`p > 1`). -/
theorem beurlingTransform_add_ae {p : ℝ} (hp : 1 < p) {f g : ℂ → ℂ}
    (hf : MemLp f (ENNReal.ofReal p) volume) (hg : MemLp g (ENNReal.ofReal p) volume) :
    beurlingTransform (f + g) =ᵐ[volume] beurlingTransform f + beurlingTransform g := by
  have := fact_one_le_ofReal hp
  have h1 := beurlingTransform_ae_eq_beurlingLp hp (hf.add hg)
  rw [MemLp.toLp_add hf hg, map_add] at h1
  filter_upwards [h1, beurlingTransform_ae_eq_beurlingLp hp hf,
    beurlingTransform_ae_eq_beurlingLp hp hg,
    Lp.coeFn_add (beurlingLp hp (hf.toLp f)) (beurlingLp hp (hg.toLp g))] with z h1 h2 h3 h4
  rw [h1, h4, Pi.add_apply, Pi.add_apply, h2, h3]

/- **`B` is almost everywhere homogeneous on `L^p`** (`p > 1`). -/
theorem beurlingTransform_smul_ae {p : ℝ} (hp : 1 < p) {f : ℂ → ℂ}
    (hf : MemLp f (ENNReal.ofReal p) volume) (c : ℂ) :
    beurlingTransform (c • f) =ᵐ[volume] c • beurlingTransform f := by
  have := fact_one_le_ofReal hp
  have h1 := beurlingTransform_ae_eq_beurlingLp hp (hf.const_smul c)
  rw [MemLp.toLp_const_smul c hf, map_smul] at h1
  filter_upwards [h1, beurlingTransform_ae_eq_beurlingLp hp hf,
    Lp.coeFn_smul c (beurlingLp hp (hf.toLp f))] with z h1 h2 h3
  rw [h1, h3, Pi.smul_apply, Pi.smul_apply, h2]

end MathlibExt.Analysis.BeurlingAhlforsMartingaleBound
