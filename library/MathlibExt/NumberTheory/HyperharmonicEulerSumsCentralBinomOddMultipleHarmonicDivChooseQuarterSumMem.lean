/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.HyperharmonicEulerSums
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import MathlibExt.NumberTheory.HyperharmonicEulerSumsChooseCentralBinomOddMultipleHarmonicThreeQuarterSumMem
import MathlibExt.NumberTheory.HyperharmonicEulerSumsHyperharmonicEulerSumEqIteratedDerivBeta
import MathlibExt.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Reciprocal-binomial weighted odd harmonic sums at one quarter

We recover the Taylor coefficients of three normalized Gamma functions from the two axes
and the first transverse derivative of the beta function at `(3/4, 1/2)`. The Gamma recurrence
then gives the coefficients at `1/4`. This uses the three-quarter theorem without evaluating
any polygamma values. A telescoping identity supplies the rational boundary term when the
power in the denominator drops to zero.

The beta integral normalization follows the substitution in
`HyperharmonicEulerSumsChooseCentralBinomOddMultipleHarmonicThreeQuarterSumMem`, here made
in the complex integral. The Taylor product and differential equation arguments adapt the
arguments in `HyperharmonicEulerSumsCentralBinomOddMultipleHarmonicDivChooseHalfSumMem`.
-/

namespace MetaMathlibExt

namespace QuarterBinomial

open Complex Finset Filter
open scoped Topology

noncomputable section

local notation "𝓑" => eulerSumBetaPeriodAlgebra

private def period : ℂ := ((2 * ∫ t in (0 : ℝ)..1, (Real.sqrt (1 - t ^ 4))⁻¹ : ℝ) : ℂ)

-- In the second variable use the parameter of the hyperharmonic numbers.
private def kernel (a r : ℂ) := Gamma a * Gamma (1 - r) * (Gamma (a + 1 - r))⁻¹

private lemma kernel_half (a : ℂ) :
    kernel a (1 / 2) = Gamma a * Gamma (1 / 2) / Gamma (a + 1 / 2) := by
  rw [kernel, add_sub_assoc, show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num, ← div_eq_mul_inv]

private lemma kernel_ne_zero {a : ℂ} (ha : 0 < a.re) : kernel a (1 / 2) ≠ 0 := by
  rw [kernel_half]
  have hs : 0 < (a + 1 / 2).re := by
    simpa using add_pos ha (show (0 : ℝ) < 1 / 2 by norm_num)
  exact div_ne_zero (mul_ne_zero (Gamma_ne_zero_of_re_pos ha)
    (Gamma_ne_zero_of_re_pos (by norm_num))) (Gamma_ne_zero_of_re_pos hs)

-- Substitute u = t⁴ directly in the complex beta integral.
private lemma kernel_quarter : kernel (1 / 4) (1 / 2) = 2 * period := by
  rw [kernel_half, ← betaIntegral_eq_Gamma_mul_div _ _ (by norm_num) (by norm_num),
    betaIntegral, period, ofReal_mul, ofReal_ofNat, ← mul_assoc, ← intervalIntegral.integral_ofReal,
    ← intervalIntegral.integral_const_mul]
  have sub := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
    (a := 0) (b := 1) (f := fun t : ℝ => t ^ 4) (f' := fun t => 4 * t ^ 3)
    (g := fun u : ℝ => (u : ℂ) ^ ((1 : ℂ) / 4 - 1) * (1 - (u : ℂ)) ^ ((1 : ℂ) / 2 - 1))
    (continuousOn_id.pow 4) (fun x _ => by simpa using hasDerivAt_pow 4 x)
    (fun x hx => by
      have hx0 : (0 : ℝ) < x := by simpa using hx.1
      positivity)
  simp only [zero_pow (by decide : 4 ≠ 0), one_pow] at sub
  rw [← sub]
  apply intervalIntegral.integral_congr_ae
  filter_upwards with t ht
  rw [Set.uIoc_of_le zero_le_one] at ht
  have ht' : 0 ≤ 1 - t ^ 4 := sub_nonneg.mpr (pow_le_one₀ ht.1.le ht.2)
  have hpow : ((↑(t ^ 4) : ℂ) ^ ((1 : ℂ) / 4 - 1)) = (t : ℂ)⁻¹ ^ 3 := by
    have h : (t ^ 4) ^ ((1 : ℝ) / 4 - 1) = t⁻¹ ^ 3 := by
      rw [← Real.rpow_natCast_mul ht.1.le, show (4 : ℕ) * ((1 : ℝ) / 4 - 1) =
          -(↑(3 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht.1.le, Real.rpow_natCast, inv_pow]
    simpa [ofReal_cpow (pow_nonneg ht.1.le 4)] using congrArg Complex.ofReal h
  have hsqrt : (1 - (↑(t ^ 4) : ℂ)) ^ ((1 : ℂ) / 2 - 1) = ↑(Real.sqrt (1 - t ^ 4))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ht', ofReal_cpow ht', ofReal_sub, ofReal_one]
    congr 1
    push_cast
    ring
  simp only [Function.comp_apply, real_smul, hpow, hsqrt]
  rw [ofReal_mul, ofReal_pow, ofReal_ofNat]
  have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.1.ne'
  field_simp
  ring

private lemma kernel_three_quarters :
    kernel (3 / 4) (1 / 2) = 2 * ((Real.pi : ℂ) / period) := by
  have h := kernel_quarter
  have hπ : Gamma (1 / 2) * Gamma (1 / 2) = (Real.pi : ℂ) := by
    rw [← sq, Gamma_one_half_eq, ← cpow_mul_nat]
    norm_num
  rw [show period = kernel (1 / 4) (1 / 2) / 2 by rw [h]; ring, kernel_half, kernel_half,
    show (3 / 4 : ℂ) + 1 / 2 = 1 / 4 + 1 by norm_num,
    show (1 / 4 : ℂ) + 1 / 2 = 3 / 4 by norm_num, Gamma_add_one _ (by norm_num), ← hπ]
  have h₁ := Gamma_ne_zero_of_re_pos (s := 1 / 4) (by norm_num)
  have h₂ := Gamma_ne_zero_of_re_pos (s := 1 / 2) (by norm_num)
  have h₃ := Gamma_ne_zero_of_re_pos (s := 3 / 4) (by norm_num)
  field_simp
  ring

private def ratio (a x y : ℂ) := kernel (a + x) (1 / 2 - y) * (kernel a (1 / 2))⁻¹

private lemma avoid_poles {a : ℂ} (ha : 0 < a.re) (n : ℕ) : a ≠ -(n : ℂ) := by
  rintro rfl
  simp only [neg_re, natCast_re] at ha
  linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma mixed_eq {a : ℂ} (ha : 0 < a.re) (k j : ℕ) :
    iteratedDeriv j (fun x => iteratedDeriv k (ratio a x) 0) 0 =
      (-1) ^ k * (-1) ^ j * (j.factorial * k.factorial : ℂ) *
        (hyperharmonicEulerSum k (1 / 2) (j + 1) a / kernel a (1 / 2)) := by
  have h := hyperharmonicEulerSum_eq_iteratedDeriv_beta k j (1 / 2) a
    (by norm_num; linarith [Nat.cast_nonneg (α := ℝ) j])
    (by
      intro n hn
      have he := congrArg Complex.re hn
      norm_num at he
      linarith [Nat.cast_nonneg (α := ℝ) n]) (avoid_poles ha)
  have eq (x : ℂ) : iteratedDeriv k (ratio a x) 0 =
      (-1) ^ k * iteratedDeriv k (kernel (a + x)) (1 / 2) * (kernel a (1 / 2))⁻¹ := by
    unfold ratio
    rw [iteratedDeriv_mul_const_field, iteratedDeriv_comp_const_sub k (kernel (a + x))]
    simp only [sub_zero, smul_eq_mul]
  simp_rw [eq]
  rw [iteratedDeriv_mul_const_field, iteratedDeriv_const_mul_field,
    iteratedDeriv_comp_const_add j (fun b => iteratedDeriv k (kernel b) (1 / 2))]
  simp only [add_zero]
  have he : iteratedDeriv j (fun b => iteratedDeriv k (kernel b) (1 / 2)) a =
      (-1) ^ j * ((j.factorial * k.factorial : ℂ) * hyperharmonicEulerSum k (1 / 2) (j + 1) a) := by
    rw [h, ← mul_assoc, ← mul_pow]
    simp only [neg_mul_neg, one_mul, one_pow]
    rfl
  rw [he]
  ring

private lemma rat_coeff (q : ℚ) : (q : ℂ) ∈ 𝓑 := eulerSumBetaPeriodAlgebra.algebraMap_mem q

private lemma mixed_three_quarters (k j : ℕ) :
    iteratedDeriv j (fun x => iteratedDeriv k (ratio (3 / 4) x) 0) 0 ∈ 𝓑 := by
  obtain ⟨x, hx, he⟩ := (choose_centralBinom_oddMultipleHarmonic_three_quarter_sum_mem
    k (j + 1) 0 (by omega)).2
  have hs : hyperharmonicEulerSum k (1 / 2) (j + 1) (3 / 4) =
      kernel (3 / 4) (1 / 2) * ((1 / 2 : ℂ) * x) := by
    rw [kernel_three_quarters, show ∀ t : ℂ, 2 * t * (1 / 2 * x) = t * x by intro t; ring]
    rw [ofReal_div] at he
    rw [period, ← he, hyperharmonicEulerSum_eq_tsum, ofReal_tsum]
    refine tsum_congr fun n => ?_
    simp only [generalizedHyperharmonic_half_eq, ← Int.natCast_succ, zpow_natCast,
      Nat.choose_zero_right, Nat.cast_one, one_mul]
    push_cast
    rw [div_mul_eq_mul_div, div_div]
  rw [mixed_eq (by norm_num), hs, mul_div_cancel_left₀ _ (kernel_ne_zero (by norm_num))]
  exact mul_mem (mul_mem (mul_mem (pow_mem (neg_mem (one_mem _)) _)
    (pow_mem (neg_mem (one_mem _)) _)) (mul_mem (natCast_mem _ _) (natCast_mem _ _)))
    (mul_mem (by simpa using rat_coeff (1 / 2)) hx)

-- Taylor arithmetic at zero. We only divide by functions with constant coefficient one.
private structure Taylor (f : ℂ → ℂ) : Prop where
  analytic : AnalyticAt ℂ f 0
  coeff : ∀ n : ℕ, iteratedDeriv n f 0 ∈ 𝓑

private lemma Taylor.mul {f g : ℂ → ℂ} (hf : Taylor f) (hg : Taylor g) :
    Taylor (fun x => f x * g x) := by
  refine ⟨hf.analytic.mul hg.analytic, fun n => ?_⟩
  rw [iteratedDeriv_fun_mul hf.analytic.contDiffAt hg.analytic.contDiffAt]
  exact Subalgebra.sum_mem _ fun i _ =>
    mul_mem (mul_mem (natCast_mem _ _) (hf.coeff i)) (hg.coeff _)

private lemma Taylor.cancel {f g : ℂ → ℂ} (hg : Taylor g) (h₀ : g 0 = 1)
    (hf : AnalyticAt ℂ f 0) (h : ∀ n : ℕ, iteratedDeriv n (fun x => f x * g x) 0 ∈ 𝓑) :
    Taylor f := by
  refine ⟨hf, fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hn := h n
    rw [iteratedDeriv_fun_mul hf.contDiffAt hg.analytic.contDiffAt, sum_range_succ,
      Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, iteratedDeriv_zero, h₀, mul_one] at hn
    exact (add_mem_cancel_left (Subalgebra.sum_mem _ fun i hi =>
      mul_mem (mul_mem (natCast_mem _ _) (ih i (mem_range.mp hi))) (hg.coeff _))).mp hn

private lemma Taylor.recip {f : ℂ → ℂ} (hf : Taylor f) (h₀ : f 0 = 1) :
    Taylor (fun z => (f z)⁻¹) := by
  have hn : f 0 ≠ 0 := by simp [h₀]
  refine hf.cancel h₀ (hf.analytic.inv hn) fun n => ?_
  have he : (fun z => (f z)⁻¹ * f z) =ᶠ[𝓝 0] fun _ => (1 : ℂ) := by
    filter_upwards [hf.analytic.continuousAt.eventually_ne hn] with z hz
    exact inv_mul_cancel₀ hz
  rw [he.iteratedDeriv_eq, iteratedDeriv_const]
  split <;> simp

private lemma Taylor.solve {f g : ℂ → ℂ} (hg : Taylor g) (hf : AnalyticAt ℂ f 0)
    (h₀ : f 0 = 1) (hd : deriv f =ᶠ[𝓝 0] fun x => f x * g x) : Taylor f := by
  refine ⟨hf, fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [h₀]
    | succ n =>
      rw [iteratedDeriv_succ', hd.iteratedDeriv_eq,
        iteratedDeriv_fun_mul hf.contDiffAt hg.analytic.contDiffAt]
      exact Subalgebra.sum_mem _ fun i hi =>
        mul_mem (mul_mem (natCast_mem _ _) (ih i (mem_range.mp hi))) (hg.coeff _)

-- The exponential factor cancels in a beta ratio. It makes the logarithmic derivative
-- of the middle factor vanish at the origin.
private def unitGamma (a x : ℂ) :=
  Gamma (a + x) * exp (-(digamma (1 / 2)) * x) / Gamma a

private lemma unit_zero {a : ℂ} (ha : 0 < a.re) : unitGamma a 0 = 1 := by
  simp [unitGamma, Gamma_ne_zero_of_re_pos ha]

private lemma unit_analytic {a : ℂ} (ha : 0 < a.re) : AnalyticAt ℂ (unitGamma a) 0 := by
  have hg : AnalyticAt ℂ (fun x => Gamma (a + x)) 0 :=
    (analyticAt_Gamma (a + 0) (avoid_poles (by simpa using ha))).comp
      (by fun_prop : AnalyticAt ℂ (fun x => a + x) 0)
  exact (hg.mul (by fun_prop : AnalyticAt ℂ (fun x => exp (-(digamma (1 / 2)) * x)) 0)).div
    analyticAt_const (Gamma_ne_zero_of_re_pos ha)

private lemma unit_deriv {a x : ℂ} (h : 0 < (a + x).re) :
    HasDerivAt (unitGamma a) (unitGamma a x * (digamma (a + x) - digamma (1 / 2))) x := by
  have hg := (differentiableAt_Gamma _ (avoid_poles h)).hasDerivAt
  have he := ((hasDerivAt_id' x).const_mul (-digamma (1 / 2))).cexp
  convert ((hg.comp x ((hasDerivAt_id' x).const_add a)).mul he).div_const (Gamma a) using 1
  · rfl
  simp only [unitGamma, Function.comp_apply, digamma_def, logDeriv_apply]
  have hn := Gamma_ne_zero_of_re_pos h
  field_simp
  ring

private lemma ratio_factor {a : ℂ} (ha : 0 < a.re) (x y : ℂ) :
    ratio a x y = unitGamma a x * (unitGamma (1 / 2) y * (unitGamma (a + 1 / 2) (x + y))⁻¹) := by
  have h₁ := Gamma_ne_zero_of_re_pos ha
  have h₂ := Gamma_ne_zero_of_re_pos (s := 1 / 2) (by norm_num)
  have h₃ := Gamma_ne_zero_of_re_pos (s := a + 1 / 2)
    (by rw [add_re]; exact add_pos ha (by norm_num))
  rw [ratio, kernel_half, kernel, show (1 : ℂ) - (1 / 2 - y) = 1 / 2 + y by ring,
    show a + x + 1 - (1 / 2 - y) = a + 1 / 2 + (x + y) by ring]
  unfold unitGamma
  rw [mul_add, exp_add]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  field_simp [exp_ne_zero]

private lemma quarter_pos : 0 < (1 / 4 : ℂ).re := by norm_num

private lemma half_pos : 0 < (1 / 2 : ℂ).re := by norm_num

private lemma three_pos : 0 < (3 / 4 : ℂ).re := by norm_num

private lemma five_pos : 0 < (5 / 4 : ℂ).re := by norm_num

private lemma ratio_three (x y : ℂ) :
    ratio (3 / 4) x y = unitGamma (3 / 4) x *
      (unitGamma (1 / 2) y * (unitGamma (5 / 4) (x + y))⁻¹) := by
  rw [ratio_factor three_pos, show (3 / 4 : ℂ) + 1 / 2 = 5 / 4 by norm_num]

private lemma horizontal : Taylor (fun x => ratio (3 / 4) x 0) := by
  refine ⟨?_, fun j => by simpa only [iteratedDeriv_zero] using mixed_three_quarters 0 j⟩
  simp only [ratio_three, unit_zero half_pos, one_mul, add_zero]
  exact (unit_analytic three_pos).mul ((unit_analytic five_pos).inv (by simp [unit_zero five_pos]))

private lemma vertical : Taylor (ratio (3 / 4) 0) := by
  refine ⟨?_, fun k => by simpa only [iteratedDeriv_zero] using mixed_three_quarters k 0⟩
  rw [show ratio (3 / 4) 0 = fun y => unitGamma (1 / 2) y * (unitGamma (5 / 4) y)⁻¹ by
    funext y; simp only [ratio_three, unit_zero three_pos, one_mul, zero_add]]
  exact (unit_analytic half_pos).mul ((unit_analytic five_pos).inv (by simp [unit_zero five_pos]))

-- The negative y-derivative at y = 0 is the horizontal slice times the
-- logarithmic derivative of the normalized Gamma factor at 5/4.
private def slope (x : ℂ) := digamma (5 / 4 + x) - digamma (1 / 2)

private lemma near_five : ∀ᶠ x : ℂ in 𝓝 0, 0 < (5 / 4 + x).re := by
  have h : Continuous (fun x : ℂ => (5 / 4 + x).re) := by fun_prop
  exact h.continuousAt.eventually (lt_mem_nhds (by simp))

private lemma transverse : (fun x => slope x * ratio (3 / 4) x 0) =ᶠ[𝓝 0]
    fun x => (-1 : ℂ) * iteratedDeriv 1 (ratio (3 / 4) x) 0 := by
  filter_upwards [near_five] with x hx
  have hn : unitGamma (5 / 4) x ≠ 0 :=
    div_ne_zero (mul_ne_zero (Gamma_ne_zero_of_re_pos hx) (exp_ne_zero _))
      (Gamma_ne_zero_of_re_pos five_pos)
  have hh : HasDerivAt (unitGamma (1 / 2)) 0 0 := by
    simpa only [add_zero, sub_self, mul_zero] using
      (unit_deriv (a := 1 / 2) (x := 0) (by simp))
  have hd : HasDerivAt (fun y => unitGamma (5 / 4) (x + y)) (unitGamma (5 / 4) x * slope x) 0 := by
    have h := unit_deriv (a := 5 / 4) (x := x + 0) (by simpa using hx)
    simpa only [Function.comp_def, add_zero, mul_one, slope] using
      h.comp 0 ((hasDerivAt_id' (0 : ℂ)).const_add x)
  have e := ((hh.mul (hd.inv (by simpa using hn))).const_mul (unitGamma (3 / 4) x)).deriv
  rw [iteratedDeriv_one, show ratio (3 / 4) x = _ from funext (ratio_three x)]
  simp only [Pi.mul_apply, Pi.inv_apply, unit_zero half_pos, add_zero] at e ⊢
  rw [e]
  field_simp
  ring

private lemma slope_taylor : Taylor slope := by
  have h : AnalyticAt ℂ (fun x => digamma (5 / 4 + x)) 0 :=
    (analyticAt_digamma _ (avoid_poles (a := 5 / 4 + 0) (by simp))).comp
      (by fun_prop : AnalyticAt ℂ (fun x : ℂ => 5 / 4 + x) 0)
  refine horizontal.cancel ?_ (h.sub analyticAt_const) fun n => ?_
  · simp only [ratio_three, unit_zero three_pos, unit_zero half_pos, add_zero,
      unit_zero five_pos, inv_one, mul_one]
  rw [transverse.iteratedDeriv_eq, iteratedDeriv_const_mul_field]
  exact mul_mem (neg_mem (one_mem _)) (mixed_three_quarters 1 n)

private lemma unit_five : Taylor (unitGamma (5 / 4)) := by
  refine slope_taylor.solve (unit_analytic five_pos) (unit_zero five_pos) ?_
  filter_upwards [near_five] with x hx
  exact (unit_deriv hx).deriv

private lemma Taylor.congr {f g : ℂ → ℂ} (hf : Taylor f) (he : f =ᶠ[𝓝 0] g) : Taylor g := by
  refine ⟨hf.analytic.congr he, fun n => ?_⟩
  rw [← he.iteratedDeriv_eq]
  exact hf.coeff n

private lemma unit_three : Taylor (unitGamma (3 / 4)) := by
  apply (horizontal.mul unit_five).congr
  filter_upwards [unit_five.analytic.continuousAt.eventually_ne
    (show unitGamma (5 / 4) 0 ≠ 0 by simp [unit_zero five_pos])]
    with x hx
  rw [ratio_three, unit_zero half_pos, add_zero, one_mul, mul_assoc, inv_mul_cancel₀ hx, mul_one]

private lemma unit_half : Taylor (unitGamma (1 / 2)) := by
  apply (vertical.mul unit_five).congr
  filter_upwards [unit_five.analytic.continuousAt.eventually_ne
    (show unitGamma (5 / 4) 0 ≠ 0 by simp [unit_zero five_pos])]
    with y hy
  rw [ratio_three, unit_zero three_pos, zero_add, one_mul, mul_assoc, inv_mul_cancel₀ hy, mul_one]

private lemma unit_quarter : Taylor (unitGamma (1 / 4)) := by
  have h : Taylor (fun x => 1 + 4 * x) := by
    refine ⟨by fun_prop, fun n => ?_⟩
    rw [iteratedDeriv_fun_add contDiffAt_const (by fun_prop), iteratedDeriv_const,
      iteratedDeriv_const_mul_field, iteratedDeriv_fun_id_zero]
    split_ifs <;> norm_num
  refine h.cancel (by norm_num) (unit_analytic quarter_pos) fun n => ?_
  have e : (fun x => unitGamma (1 / 4) x * (1 + 4 * x)) =ᶠ[𝓝 0] unitGamma (5 / 4) := by
    have hn : ∀ᶠ x : ℂ in 𝓝 0, 1 / 4 + x ≠ (0 : ℂ) :=
      (continuous_const.add continuous_id).continuousAt.eventually_ne (by norm_num)
    filter_upwards [hn] with x hx
    unfold unitGamma
    rw [show (5 / 4 : ℂ) + x = 1 / 4 + x + 1 by ring, Gamma_add_one _ hx,
      show (5 / 4 : ℂ) = 1 / 4 + 1 by norm_num, Gamma_add_one _ (by norm_num)]
    ring
  rw [e.iteratedDeriv_eq]
  exact unit_five.coeff n

-- If the factors have period coefficients, so do the mixed derivatives of
-- f(y) g(x+y). First use Leibniz in y, then differentiate each summand in x.
private lemma Taylor.translate_mul {f g : ℂ → ℂ} (hf : Taylor f) (hg : Taylor g) (k : ℕ) :
    Taylor (fun x => iteratedDeriv k (fun y => f y * g (x + y)) 0) := by
  let term (i : ℕ) (x : ℂ) := (k.choose i : ℂ) * iteratedDeriv i f 0 * iteratedDeriv (k - i) g x
  have ht (i : ℕ) : AnalyticAt ℂ (term i) 0 := by
    unfold term
    rw [iteratedDeriv_eq_iterate (f := g)]
    exact analyticAt_const.mul (hg.analytic.iterated_deriv _)
  have hs : Taylor (fun x => ∑ i ∈ range (k + 1), term i x) := by
    refine ⟨Finset.analyticAt_fun_sum _ fun i _ => ht i, fun n => ?_⟩
    rw [iteratedDeriv_fun_sum (f := term) fun i _ => (ht i).contDiffAt]
    refine Subalgebra.sum_mem _ fun i _ => ?_
    unfold term
    rw [iteratedDeriv_const_mul_field]
    have he : iteratedDeriv n (iteratedDeriv (k - i) g) = iteratedDeriv (n + (k - i)) g := by
      simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]
    rw [he]
    exact mul_mem (mul_mem (natCast_mem _ _) (hf.coeff i)) (hg.coeff _)
  apply hs.congr
  filter_upwards [hg.analytic.eventually_analyticAt] with x hx
  have h : AnalyticAt ℂ (fun y => g (x + y)) 0 := by
    have h' : AnalyticAt ℂ g (x + 0) := by simpa using hx
    exact h'.comp (by fun_prop : AnalyticAt ℂ (fun y => x + y) 0)
  rw [iteratedDeriv_fun_mul hf.analytic.contDiffAt h.contDiffAt]
  simp only [term, iteratedDeriv_comp_const_add, add_zero]

private lemma mixed_quarter (k : ℕ) :
    Taylor (fun x => iteratedDeriv k (ratio (1 / 4) x) 0) := by
  have h := unit_quarter.mul (unit_half.translate_mul
    (unit_three.recip (unit_zero three_pos)) k)
  apply h.congr
  filter_upwards with x
  rw [show ratio (1 / 4) x = _ from funext (ratio_factor quarter_pos x),
    show (1 / 4 : ℂ) + 1 / 2 = 3 / 4 by norm_num, iteratedDeriv_const_mul_field]

private lemma quarter_sum (k j : ℕ) :
    ∃ x ∈ 𝓑, hyperharmonicEulerSum k (1 / 2) (j + 1) (1 / 4) = period * x := by
  let c : ℚ := (-1) ^ k * (-1) ^ j * (j.factorial * k.factorial : ℚ)
  have hc : c ≠ 0 := by
    unfold c
    exact mul_ne_zero (mul_ne_zero (by simp) (by simp))
      (mul_ne_zero (Nat.cast_ne_zero.mpr j.factorial_ne_zero)
        (Nat.cast_ne_zero.mpr k.factorial_ne_zero))
  have hn : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  have h := (mixed_quarter k).coeff j
  rw [mixed_eq quarter_pos] at h
  refine ⟨_, mul_mem (rat_coeff (2 / c)) h, ?_⟩
  rw [show (-1 : ℂ) ^ k * (-1) ^ j * (j.factorial * k.factorial : ℂ) = c by
    unfold c; push_cast; rfl, ← show kernel (1 / 4) (1 / 2) / 2 = period by
      rw [kernel_quarter]; ring]
  push_cast
  field_simp
  rw [mul_div_cancel_right₀ _ (kernel_ne_zero quarter_pos)]

-- The same first-order binomial recurrence controls both boundaries of the
-- (weight, exponent) grid. Here `weight k m` has no quarter-shift denominator.
private def weight (k m n : ℕ) :=
  generalizedHyperharmonic n k (1 / 2) / ((n + m).choose m : ℂ)

private lemma weight_step (k m n : ℕ) :
    (n + (m + 1) : ℂ) * weight k (m + 1) n = (m + 1 : ℂ) * weight k m n := by
  have h := congrArg (Nat.cast : ℕ → ℂ) (Nat.add_one_mul_choose_eq (n + m) m)
  simp only [Nat.add_assoc, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h
  have hn (i : ℕ) : ((n + i).choose i : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_ne_zero (by omega))
  unfold weight
  field_simp [hn]
  linear_combination generalizedHyperharmonic n k (1 / 2) * h

private lemma weight_bound (k m n : ℕ) :
    ‖weight k m n‖ ≤ ‖generalizedHyperharmonic n k (1 / 2)‖ := by
  rw [weight, norm_div, norm_natCast]
  exact div_le_self (norm_nonneg _) (by exact_mod_cast Nat.choose_pos (by omega : m ≤ n + m))

private lemma weight_summable (k m : ℕ) : Summable (weight k (m + 1)) := by
  have hs := (hyperharmonicEulerSum_duality k 0 (1 / 2) (1 - (m + 1)) (by norm_num)
    (by simp; linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) k])).1
  simp only [sub_sub_cancel, Nat.cast_zero, zero_add, zpow_one] at hs
  have h := (summable_nat_add_iff k (f := fun n : ℕ =>
    generalizedHyperharmonic n k (1 / 2) / (n + (m + 1) : ℂ))).mp hs
  refine (h.mul_left (m + 1 : ℂ)).norm.of_norm_bounded fun n => ?_
  have hn : (n + (m + 1) : ℂ) ≠ 0 := by exact_mod_cast (by omega : n + (m + 1) ≠ 0)
  rw [← mul_div_cancel_left₀ (weight k (m + 1) n) hn, weight_step, norm_div, norm_mul,
    norm_mul, norm_div, ← mul_div_assoc]
  gcongr
  exact weight_bound k m n

private lemma telescope (k m n : ℕ) :
    (m + 1 / 2 : ℂ) * weight k (m + 1) n -
      (if k = 0 then 0 else weight (k - 1) (m + 1) n) =
      (m + 1 : ℂ) * (weight k m n - weight k m (n + 1)) := by
  have hc := congrArg (Nat.cast : ℕ → ℂ) (Nat.choose_succ_right_eq (n + (m + 1)) m)
  rw [show n + (m + 1) - m = n + 1 by omega, show n + (m + 1) = n + 1 + m by omega] at hc
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_one] at hc
  have hnext : (m + 1 : ℂ) * weight k m (n + 1) =
      (n + 1 : ℂ) * generalizedHyperharmonic (n + 1) k (1 / 2) /
        ((n + (m + 1)).choose (m + 1) : ℂ) := by
    have hn (i : ℕ) (hi : i ≤ n + 1 + m) : ((n + 1 + m).choose i : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_ne_zero hi)
    rw [weight, show n + (m + 1) = n + 1 + m by omega]
    field_simp [hn _ (by omega : m ≤ n + 1 + m), hn _ (by omega : m + 1 ≤ n + 1 + m)]
    linear_combination generalizedHyperharmonic (n + 1) k (1 / 2) * hc
  rw [mul_sub, ← weight_step, hnext, generalizedHyperharmonic_succ]
  unfold weight
  split <;> ring

private lemma weight_rational (k m : ℕ) : ∃ q : ℚ, HasSum (weight k (m + 1)) (q : ℂ) := by
  have step (k : ℕ) (q : ℚ) (hq : HasSum (fun n => if k = 0 then 0 else
      weight (k - 1) (m + 1) n) (q : ℂ)) : ∃ r : ℚ, HasSum (weight k (m + 1)) (r : ℂ) := by
    have hw := (weight_summable k m).hasSum
    have hs := ((hw.mul_left (m + 1 / 2 : ℂ)).sub hq).tendsto_sum_nat
    simp_rw [telescope, ← Finset.mul_sum, sum_range_sub'] at hs
    have hz : Tendsto (weight k m) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact squeeze_zero (fun _ => norm_nonneg _) (weight_bound k m)
        (tendsto_zero_iff_norm_tendsto_zero.mp
          (tendsto_generalizedHyperharmonic (1 / 2) k (by norm_num)))
    have he := tendsto_nhds_unique hs ((tendsto_const_nhds.sub hz).const_mul (m + 1 : ℂ))
    have hinit : weight k m 0 = ((if k = 0 then 1 else 0 : ℚ) : ℂ) := by
      by_cases hk : k = 0
      · simp [weight, hk, generalizedHyperharmonic_zero_zero]
      · simp [weight, hk, generalizedHyperharmonic_of_lt (show 0 < k by omega)]
    rw [sub_zero, hinit] at he
    refine ⟨((m + 1) * (if k = 0 then 1 else 0) + q) / (m + 1 / 2), ?_⟩
    have hm : (m + 1 / 2 : ℂ) ≠ 0 := fun h => avoid_poles half_pos m (eq_neg_of_add_eq_zero_right h)
    apply (weight_summable k m).hasSum_iff.mpr
    push_cast at he ⊢
    rw [eq_div_iff hm, mul_comm]
    exact sub_eq_iff_eq_add.mp he
  induction k with
  | zero => exact step 0 0 (by simp)
  | succ k ih =>
    obtain ⟨q, hq⟩ := ih
    exact step (k + 1) q (by simpa using hq)

private def term (k m p n : ℕ) := weight k m n / (n + 1 / 4 : ℂ) ^ p

private def Evaluated (k m p : ℕ) : Prop :=
  ∃ q : ℚ, ∃ x ∈ 𝓑, HasSum (term k m p) (q + period * x)

private lemma unweighted (k j : ℕ) : Evaluated k 0 (j + 1) := by
  obtain ⟨x, hx, he⟩ := quarter_sum k j
  have hs := (hyperharmonicEulerSum_duality k j (1 / 2) (3 / 4)
    (by norm_num; linarith [Nat.cast_nonneg (α := ℝ) j])
    (by norm_num; linarith [Nat.cast_nonneg (α := ℝ) k])).1
  rw [show (1 : ℂ) - 3 / 4 = 1 / 4 by norm_num] at hs
  have h := (summable_nat_add_iff k (f := fun n : ℕ => generalizedHyperharmonic n k (1 / 2) /
    (n + 1 / 4 : ℂ) ^ ((j : ℤ) + 1))).mp hs
  refine ⟨0, x, hx, ?_⟩
  rw [Rat.cast_zero, zero_add, ← he, hyperharmonicEulerSum_eq_tsum]
  refine h.hasSum.congr_fun fun n => ?_
  simp only [term, weight, Nat.choose_zero_right, Nat.cast_one, div_one,
    ← Int.natCast_succ, zpow_natCast]

-- Subtract the term one step below from the term one step to the left.
private lemma term_step (k m p n : ℕ) :
    term k (m + 1) (p + 1) n =
      ((m + 1 : ℂ) * term k m (p + 1) n - term k (m + 1) p n) / (m + 3 / 4 : ℂ) := by
  have hm : (m + 3 / 4 : ℂ) ≠ 0 := fun h =>
    avoid_poles three_pos m (eq_neg_of_add_eq_zero_right h)
  have hn : (n + 1 / 4 : ℂ) ≠ 0 := fun h =>
    avoid_poles quarter_pos n (eq_neg_of_add_eq_zero_right h)
  unfold term
  rw [eq_div_iff hm, div_mul_eq_mul_div, ← mul_div_assoc, ← weight_step,
    ← mul_div_mul_right (weight k (m + 1) n) ((n + 1 / 4 : ℂ) ^ p) hn,
    ← pow_succ, ← sub_div]
  congr 1
  ring

private lemma Evaluated.step {k m p : ℕ} (h₁ : Evaluated k m (p + 1))
    (h₂ : Evaluated k (m + 1) p) : Evaluated k (m + 1) (p + 1) := by
  obtain ⟨q, x, hx, hs⟩ := h₁
  obtain ⟨r, y, hy, ht⟩ := h₂
  refine ⟨((m + 1) * q - r) / (m + 3 / 4), ((m + 1 : ℂ) * x - y) * (m + 3 / 4 : ℂ)⁻¹,
    mul_mem (sub_mem (mul_mem (add_mem (natCast_mem _ _) (one_mem _)) hx) hy)
      (by simpa using rat_coeff (m + 3 / 4)⁻¹), ?_⟩
  have h := ((hs.mul_left (m + 1 : ℂ)).sub ht).div_const (m + 3 / 4 : ℂ)
  convert h.congr_fun (term_step k m p) using 1
  push_cast
  ring

private lemma weighted (k m j : ℕ) : Evaluated k m (j + 1) := by
  induction m generalizing j with
  | zero => exact unweighted k j
  | succ m ih =>
    induction j with
    | zero =>
      obtain ⟨q, hq⟩ := weight_rational k m
      apply (ih 0).step
      refine ⟨q, 0, zero_mem _, ?_⟩
      rw [mul_zero, add_zero]
      exact hq.congr_fun fun n => by simp [term]
    | succ j hj => exact (ih (j + 1)).step hj

end

end QuarterBinomial

open QuarterBinomial

/-- **Central binomial odd harmonic sums over $\binom{n+m}{m}$ at the shift $1/4$.** Let $O_n(k)$
denote the depth-$k$ odd harmonic number, let $\beta(s) = \sum_{n \ge 0} (-1)^n / (2n+1)^s$ be the
Dirichlet beta function, let
$B = \mathbb{Q}[\log 2, \pi, \zeta(3), \zeta(5), \ldots, \beta(2), \beta(4), \ldots] \subseteq
\mathbb{C}$, and let $\varpi = 2 \int_0^1 dt / \sqrt{1 - t^4}$ be the lemniscate constant. For
integers $k \ge 0$, $p \ge 1$ and $m \ge 1$, the series
$$\sum_{n \ge 0} \frac{\binom{2n}{n} O_n(k)}{4^n \binom{n+m}{m} (n + 1/4)^p}$$
converges, and its sum equals $q + \varpi x$ for some rational number $q$ and some $x \in B$.

The terms with $n < k$ vanish, since $O_n(k) = 0$ for $n < k$.

Source: Paul Thomas Young, *Parametric Euler Sums of Generalized Hyperharmonic Numbers*,
INTEGERS 26 (2026), Article A81, Corollary 10, third statement (`integers-2026-A81-cor-10`). -/
public theorem centralBinom_oddMultipleHarmonic_div_choose_quarter_sum_mem
    (k p m : ℕ) (hp : 0 < p) (hm : 0 < m) :
    Summable (fun n : ℕ => ((2 * n).choose n : ℝ) * oddMultipleHarmonic k n /
        (4 ^ n * ((n + m).choose m : ℝ) * ((n : ℝ) + 1 / 4) ^ p)) ∧
      ∃ q : ℚ, ∃ x ∈ eulerSumBetaPeriodAlgebra,
        ((∑' n : ℕ, ((2 * n).choose n : ℝ) * oddMultipleHarmonic k n /
          (4 ^ n * ((n + m).choose m : ℝ) * ((n : ℝ) + 1 / 4) ^ p) : ℝ) : ℂ) =
          q + (((2 * ∫ t in (0 : ℝ)..1, (Real.sqrt (1 - t ^ 4))⁻¹) : ℝ) : ℂ) * x
    := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨q, x, hx, hs⟩ := weighted k (l + 1) j
  let f (n : ℕ) := ((2 * n).choose n : ℝ) * oddMultipleHarmonic k n /
    (4 ^ n * ((n + (l + 1)).choose (l + 1) : ℝ) * ((n : ℝ) + 1 / 4) ^ (j + 1))
  have h : HasSum (fun n => (f n : ℂ)) (q + period * x) := by
    refine hs.congr_fun fun n => ?_
    unfold f term weight
    rw [generalizedHyperharmonic_half_eq]
    push_cast
    rw [div_mul_eq_mul_div, div_div, div_div, mul_assoc]
  refine ⟨Complex.summable_ofReal.mp h.summable, q, x, hx, ?_⟩
  rw [Complex.ofReal_tsum]
  exact h.tsum_eq

end MetaMathlibExt
