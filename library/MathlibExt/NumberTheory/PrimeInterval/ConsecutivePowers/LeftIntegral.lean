/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimeInterval.ConsecutivePowers.ExplicitFormula
import MathlibExt.NumberTheory.PrimeInterval.ConsecutivePowers.LeftLine
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The left line of the smoothed explicit formula

For `x > 1`, `δ > 0` and `k ≥ 1`, the function `t ↦ -ζ'/ζ(s) Φ(s)` at `s = -3/2 + i t`, with
`Φ = smoothKernel x δ k`, is integrable (`integrable_smoothIntegrand_left`), and its integral
divided by `2π` has norm at most `100 δ ^ k (1 + log (3 + 2 / δ)) / x` (`norm_leftIntegral_le`).
-/

@[expose] public section

namespace MetaMathlibExt

open Real MeasureTheory Set

/- The rescaled ordinate is one throughout the central interval `|t| ≤ 2 / δ` and
linear on each tail. The transform provides two powers of decay, of which we use
half a power to absorb the growth of the logarithmic derivative. -/
private noncomputable def ordinateScale (δ t : ℝ) := max 1 (δ / 2 * |t|)

private lemma ordinateScale_one_le (δ t : ℝ) : 1 ≤ ordinateScale δ t := le_max_left _ _

private lemma integral_max_one_rpow :
    (∫ u in Ioi (0 : ℝ), max 1 u ^ (-(3 / 2) : ℝ)) = 3 := by
  let f (u : ℝ) := max 1 u ^ (-(3 / 2) : ℝ)
  have hlow (u : ℝ) (hu : u ∈ Ioc (0 : ℝ) 1) : f u = 1 := by
    unfold f
    rw [max_eq_left hu.2, Real.one_rpow]
  have hhigh (u : ℝ) (hu : u ∈ Ioi (1 : ℝ)) : f u = u ^ (-(3 / 2) : ℝ) := by
    unfold f
    rw [max_eq_right (le_of_lt hu)]
  have hi : IntegrableOn f (Ioc 0 1) := by
    exact (integrableOn_const (by simp : volume (Ioc (0 : ℝ) 1) ≠ ⊤)).congr_fun
      (fun u hu => (hlow u hu).symm) measurableSet_Ioc
  have hj : IntegrableOn f (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) zero_lt_one).congr_fun
      (fun u hu => (hhigh u hu).symm) measurableSet_Ioi
  change (∫ u in Ioi (0 : ℝ), f u) = 3
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1),
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hi hj,
    setIntegral_congr_fun measurableSet_Ioc hlow, setIntegral_congr_fun measurableSet_Ioi hhigh,
    setIntegral_const, Real.volume_real_Ioc_of_le zero_le_one, smul_eq_mul,
    integral_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) zero_lt_one]
  norm_num

private lemma integral_ordinateScale {δ : ℝ} (hδ : 0 < δ) :
    (∫ t : ℝ, ordinateScale δ t ^ (-(3 / 2) : ℝ)) = 12 / δ := by
  unfold ordinateScale
  rw [integral_comp_abs (f := fun u : ℝ => max 1 (δ / 2 * u) ^ (-(3 / 2) : ℝ)),
    integral_comp_mul_left_Ioi (fun u : ℝ => max 1 u ^ (-(3 / 2) : ℝ)) 0
      (by positivity : 0 < δ / 2), mul_zero, integral_max_one_rpow, smul_eq_mul]
  field_simp
  norm_num

private lemma integrable_ordinateScale {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun t : ℝ => ordinateScale δ t ^ (-(3 / 2) : ℝ)) := by
  by_contra h
  have he := integral_ordinateScale hδ
  rw [integral_undef h] at he
  exact (by positivity : 0 < 12 / δ).ne he

private lemma log_le_ordinateScale {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    log (|t| + 2) + 12 ≤ 14 * (1 + log (3 + 2 / δ)) * √(ordinateScale δ t) := by
  let r := ordinateScale δ t
  have hr : 1 ≤ r := ordinateScale_one_le _ _
  have hr0 : 0 < r := by linarith
  have ht : |t| ≤ 2 / δ * r := by
    have h : δ / 2 * |t| ≤ r := le_max_right _ _
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
    linarith
  have hlog : log (|t| + 2) ≤ log (3 + 2 / δ) + log r := by
    rw [← log_mul (by positivity) hr0.ne']
    apply log_le_log (by positivity)
    linarith
  have hB : 0 ≤ log (3 + 2 / δ) := log_nonneg (by linarith [div_pos (by norm_num : (0 : ℝ) < 2) hδ])
  have hsr : 1 ≤ √r := Real.one_le_sqrt.mpr hr
  have hrt := log_le_sub_one_of_pos (Real.sqrt_pos.mpr hr0)
  rw [log_sqrt hr0.le] at hrt
  change _ ≤ 14 * (1 + log (3 + 2 / δ)) * √r
  linarith only [hlog, hB, hsr, hrt, mul_le_mul_of_nonneg_left hsr hB]

private lemma norm_transform_left_le {δ : ℝ} (hδ : 0 < δ) {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    ‖splineTransform δ k (-3 / 2 + t * Complex.I)‖ ≤ δ ^ (k + 1) / ordinateScale δ t ^ 2 := by
  let s : ℂ := -3 / 2 + t * Complex.I
  have hs : s.re = -3 / 2 := by simp [s]
  have hs0 : s ≠ 0 := by intro h; rw [h, Complex.zero_re] at hs; norm_num at hs
  have hneg : s.re * δ ≤ 0 := by rw [hs]; linarith
  have hr := ordinateScale_one_le δ t
  have hr0 : 0 < ordinateScale δ t := by linarith
  have hmain : ‖splineTransform δ k s‖ ≤ (δ / ordinateScale δ t) ^ (k + 1) := by
    rcases le_or_gt (δ / 2 * |t|) 1 with h | h
    · rw [ordinateScale, max_eq_left h, div_one]
      simpa only [max_eq_left hneg, exp_zero, mul_one] using norm_splineTransform_le hδ.le k s
    · have ht : 0 < |t| := by
        by_contra! ht
        linarith [mul_nonpos_of_nonneg_of_nonpos hδ.le ht]
      have ht' : |t| ≤ ‖s‖ := by simpa [s] using Complex.abs_im_le_norm s
      have hratio : δ / ordinateScale δ t = 2 / |t| := by
        rw [ordinateScale, max_eq_right h.le]
        field_simp
      rw [hratio]
      refine (norm_splineTransform_le_div hδ k hs0).trans ?_
      apply pow_le_pow_left₀ (by positivity)
      refine (div_le_div_of_nonneg_left (by positivity) ht ht').trans ?_
      exact div_le_div_of_nonneg_right (by linarith [exp_le_one_iff.mpr hneg]) ht.le
  rw [div_pow] at hmain
  exact hmain.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ hr (by omega)))

private lemma left_integrand_majorant {x δ : ℝ} (hx : 1 < x) (hδ : 0 < δ)
    {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    ‖smoothIntegrand x δ k (-3 / 2 + t * Complex.I)‖ ≤
      (14 * δ ^ (k + 1) * (1 + log (3 + 2 / δ)) / x) * ordinateScale δ t ^ (-(3 / 2) : ℝ) := by
  let s : ℂ := -3 / 2 + t * Complex.I
  have hx0 : 0 < x := by linarith
  have hs : s.re = -3 / 2 := by simp [s]
  have hpow : ‖(x : ℂ) ^ s‖ ≤ 1 / x := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0, hs, one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num)
  have hl := (logDeriv_riemannZeta_neg_three_halves_le t).2.trans (log_le_ordinateScale hδ t)
  have hr := ordinateScale_one_le δ t
  have hr0 : 0 < ordinateScale δ t := by linarith
  have hlog : 0 ≤ log (3 + 2 / δ) :=
    log_nonneg (by linarith [div_pos (by norm_num : (0 : ℝ) < 2) hδ])
  change ‖smoothIntegrand x δ k s‖ ≤ _
  rw [smoothIntegrand, smoothKernel, norm_mul, norm_neg, norm_mul]
  refine (mul_le_mul hl (mul_le_mul hpow (norm_transform_left_le hδ hk t)
    (norm_nonneg _) (by positivity)) (by positivity) (by positivity)).trans ?_
  rw [show (-(3 / 2) : ℝ) = 1 / 2 - 2 by ring, Real.rpow_sub hr0, Real.rpow_two,
    ← Real.sqrt_eq_rpow]
  exact le_of_eq (by ring)

/-- For `x > 1`, `δ > 0` and `k ≥ 1`, the smoothed logarithmic derivative is integrable
on the line of real part `-3 / 2`, parametrized by the imaginary part. -/
theorem integrable_smoothIntegrand_left {x δ : ℝ} (hx : 1 < x) (hδ : 0 < δ) {k : ℕ} (hk : 1 ≤ k) :
    Integrable (fun t : ℝ => smoothIntegrand x δ k (-3 / 2 + t * Complex.I)) := by
  have hcont : Continuous (fun t : ℝ => smoothIntegrand x δ k (-3 / 2 + t * Complex.I)) := by
    let s (t : ℝ) : ℂ := -3 / 2 + t * Complex.I
    have hs : Continuous s := continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast (by linarith : x ≠ 0)
    have hker : Continuous (fun t : ℝ => smoothKernel x δ k (s t)) := by
      unfold smoothKernel splineTransform
      exact (hs.const_cpow (.inl hx0)).mul
        ((continuous_const.mul (PerronKernel.E1_continuous.comp (hs.mul continuous_const))).pow _)
    apply continuous_iff_continuousAt.mpr
    intro t
    have hs1 : s t ≠ 1 := by
      intro h
      have hr : (s t).re = -3 / 2 := by simp [s]
      rw [h, Complex.one_re] at hr
      norm_num at hr
    have hz := analyticOn_riemannZeta (s t) hs1
    have hne : riemannZeta (s t) ≠ 0 := (logDeriv_riemannZeta_neg_three_halves_le t).1
    exact (((hz.deriv.continuousAt.comp hs.continuousAt).div
      (hz.continuousAt.comp hs.continuousAt) hne).neg).mul hker.continuousAt
  exact ((integrable_ordinateScale hδ).const_mul
    (14 * δ ^ (k + 1) * (1 + log (3 + 2 / δ)) / x)).mono'
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall (left_integrand_majorant hx hδ hk))

/-- For `x > 1`, `δ > 0` and `k ≥ 1`, the norm of the integral of `smoothIntegrand x δ k`
along `s = -3/2 + it` with respect to `dt`, divided by `2π`, is at most
`100 δ ^ k (1 + log (3 + 2 / δ)) / x`. -/
theorem norm_leftIntegral_le {x δ : ℝ} (hx : 1 < x) (hδ : 0 < δ) {k : ℕ} (hk : 1 ≤ k) :
    ‖(1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, smoothIntegrand x δ k (-3 / 2 + t * Complex.I)‖ ≤
      100 * δ ^ k * (1 + Real.log (3 + 2 / δ)) / x := by
  have hx0 : 0 < x := by linarith
  have hlog : 0 ≤ log (3 + 2 / δ) := by
    exact log_nonneg (by linarith [div_pos (by norm_num : (0 : ℝ) < 2) hδ])
  let C := 14 * δ ^ (k + 1) * (1 + log (3 + 2 / δ)) / x
  have hi := (integrable_ordinateScale hδ).const_mul C
  have hbound := norm_integral_le_of_norm_le hi
    (Filter.Eventually.of_forall (left_integrand_majorant hx hδ hk))
  rw [integral_const_mul, integral_ordinateScale hδ] at hbound
  have hπ : ‖(1 / (2 * Real.pi : ℂ))‖ ≤ 1 / 2 := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_two, Complex.norm_real,
      Real.norm_of_nonneg pi_pos.le]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [pi_gt_three])
  rw [norm_mul]
  refine (mul_le_mul hπ hbound (norm_nonneg _) (by norm_num)).trans ?_
  unfold C
  rw [pow_succ]
  calc
    _ = 84 * δ ^ k * (1 + log (3 + 2 / δ)) / x := by field_simp; ring
    _ ≤ _ := by gcongr; norm_num

end MetaMathlibExt
