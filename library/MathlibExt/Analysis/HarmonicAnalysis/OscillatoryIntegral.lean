/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Integrals of `exp (i φ)` for a real phase `φ`

Bounds with explicit constants, derived here, for `∫ x in a..b, exp (φ x * I)`, where `φ : ℝ → ℝ`
has derivative `g` and `g` has a continuous derivative `g'`. In the last two, `g'` has derivative
`g''`, which is continuous in the last.

* `norm_integral_cexp_le_of_le_abs_deriv`: the bound `4 / d` if `0 < d ≤ |g|` and `0 ≤ g'` on
  `[a, b]`.
* `norm_integral_cexp_le_of_le_second_deriv`: the bound `10 / √μ` if `0 < μ ≤ g'` on `[a, b]`.
* `norm_integral_cexp_le_near_stationary`: the bound `√(2 * π) + 4 / ρ + 2 * s * ρ ^ 4` on
  `[x₀ - ρ, x₀ + ρ]` if `g x₀ = 0`, `1 ≤ g' x₀` and `|g''| ≤ s` there.
* `norm_integral_cexp_sub_boundary_le`: if `0 < d ≤ |g|`, `|g'| ≤ σ` and `|g''| ≤ s` on `[a, b]`,
  the integral differs from `exp (φ b * I) / (g b * I) - exp (φ a * I) / (g a * I)` by at most
  `2 * σ / d ^ 3 + (b - a) * (s / d ^ 3 + 3 * σ ^ 2 / d ^ 4)`.
-/

public section

namespace MathlibExt.Analysis.OscillatoryIntegral

open Complex MeasureTheory Set Filter
open scoped Topology Real Interval

private theorem continuous_cexp_phase {φ g : ℝ → ℝ} (hφ : ∀ x, HasDerivAt φ (g x) x) :
    Continuous fun x : ℝ => cexp (φ x * I) := by
  have : Continuous φ := continuous_iff_continuousAt.2 fun x => (hφ x).continuousAt
  fun_prop

private theorem ne_zero_of_le_abs {d y : ℝ} (hd : 0 < d) (h : d ≤ |y|) : y ≠ 0 :=
  abs_pos.1 (hd.trans_le h)

/-- The integral of the derivative of `h * exp ψ`. -/
private theorem integral_add_mul_cexp {ψ ψ' h h' : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hψ : ∀ x, HasDerivAt ψ (ψ' x) x) (hψ' : Continuous ψ')
    (hh : ∀ x ∈ Icc a b, HasDerivAt h (h' x) x) (hh' : ContinuousOn h' (Icc a b)) :
    (∫ x in a..b, h' x * cexp (ψ x)) + ∫ x in a..b, h x * ψ' x * cexp (ψ x) =
      h b * cexp (ψ b) - h a * cexp (ψ a) := by
  have hψc : Continuous fun x => cexp (ψ x) :=
    (continuous_iff_continuousAt.2 fun x => (hψ x).continuousAt).cexp
  have hhc : ContinuousOn h (Icc a b) := fun x hx => (hh x hx).continuousAt.continuousWithinAt
  rw [← uIcc_of_le hab] at hh hh' hhc
  have h1 : IntervalIntegrable (fun x => h' x * cexp (ψ x)) volume a b :=
    (hh'.mul hψc.continuousOn).intervalIntegrable
  have h2 : IntervalIntegrable (fun x => h x * ψ' x * cexp (ψ x)) volume a b :=
    ((hhc.mul hψ'.continuousOn).mul hψc.continuousOn).intervalIntegrable
  rw [← intervalIntegral.integral_add h1 h2]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => h x * cexp (ψ x))
    (fun x hx => ?_) (h1.add h2)
  refine ((hh x hx).mul (hψ x).cexp).congr_deriv ?_
  ring

/-- One integration by parts, for a phase without a stationary point. -/
private theorem integral_cexp_eq {φ g g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hφ : ∀ x, HasDerivAt φ (g x) x) (hg : ∀ x, HasDerivAt g (g' x) x) (hg' : Continuous g')
    (h0 : ∀ x ∈ Icc a b, g x ≠ 0) :
    ∫ x in a..b, cexp (φ x * I) = cexp (φ b * I) / (g b * I) - cexp (φ a * I) / (g a * I) -
      ∫ x in a..b, ((g' x / g x ^ 2 : ℝ) : ℂ) * I * cexp (φ x * I) := by
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun x => (hg x).continuousAt
  have h0' : ∀ x ∈ Icc a b, (g x : ℂ) ≠ 0 := fun x hx => by exact_mod_cast h0 x hx
  have h1 := integral_add_mul_cexp (h := fun x => ((g x)⁻¹ : ℝ) * -I)
    (h' := fun x => ((g' x / g x ^ 2 : ℝ) : ℂ) * I) hab (fun x => (hφ x).ofReal_comp.mul_const I)
    (by fun_prop) (fun x hx => by
      refine ((((hg x).fun_inv (h0 x hx)).ofReal_comp).mul_const (-I)).congr_deriv ?_
      push_cast
      ring)
    ((Complex.continuous_ofReal.comp_continuousOn (hg'.continuousOn.div (by fun_prop)
      fun x hx => pow_ne_zero 2 (h0 x hx))).mul continuousOn_const)
  have h2 : ∫ x in a..b, ((g x)⁻¹ : ℝ) * -I * (g x * I) * cexp (φ x * I) =
      ∫ x in a..b, cexp (φ x * I) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hab] at hx
    have := h0' x hx
    push_cast
    field_simp
    simp
  have h3 : ∀ x ∈ Icc a b, cexp (φ x * I) / (g x * I) = ((g x)⁻¹ : ℝ) * -I * cexp (φ x * I) :=
    fun x hx => by
      have := h0' x hx
      push_cast
      field_simp
      simp
  rw [h2] at h1
  rw [h3 b (right_mem_Icc.2 hab), h3 a (left_mem_Icc.2 hab), ← h1]
  ring

theorem norm_integral_cexp_le_of_le_abs_deriv {φ g g' : ℝ → ℝ} {a b d : ℝ} (hab : a ≤ b)
    (hd : 0 < d) (hφ : ∀ x, HasDerivAt φ (g x) x) (hg : ∀ x, HasDerivAt g (g' x) x)
    (hg' : Continuous g') (hpos : ∀ x ∈ Icc a b, 0 ≤ g' x) (hgd : ∀ x ∈ Icc a b, d ≤ |g x|) :
    ‖∫ x in a..b, cexp (φ x * I)‖ ≤ 4 / d := by
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun x => (hg x).continuousAt
  have h0 : ∀ x ∈ Icc a b, g x ≠ 0 := fun x hx => ne_zero_of_le_abs hd (hgd x hx)
  have ha := left_mem_Icc.2 hab
  have hb := right_mem_Icc.2 hab
  have hint : IntervalIntegrable (fun x => g' x / g x ^ 2) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hab]
    exact hg'.continuousOn.div (by fun_prop) fun x hx => pow_ne_zero _ (h0 x hx)
  have hreal : ∫ x in a..b, g' x / g x ^ 2 = -(g b)⁻¹ - -(g a)⁻¹ := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => -(g x)⁻¹)
      (fun x hx => ?_) hint
    rw [uIcc_of_le hab] at hx
    refine ((hg x).fun_inv (h0 x hx)).fun_neg.congr_deriv ?_
    ring
  have hrem : ‖∫ x in a..b, ((g' x / g x ^ 2 : ℝ) : ℂ) * I * cexp (φ x * I)‖ ≤
      ∫ x in a..b, g' x / g x ^ 2 := by
    refine intervalIntegral.norm_integral_le_of_norm_le hab (ae_of_all _ fun x hx => ?_) hint
    rw [norm_mul, norm_mul, norm_I, Complex.norm_exp_ofReal_mul_I, mul_one, mul_one,
      Complex.norm_real, Real.norm_of_nonneg]
    exact div_nonneg (hpos x (Ioc_subset_Icc_self hx)) (sq_nonneg _)
  have hbd : ∀ x ∈ Icc a b, ‖cexp (φ x * I) / (g x * I)‖ ≤ 1 / d := fun x hx => by
    rw [norm_div, Complex.norm_exp_ofReal_mul_I, norm_mul, norm_I, mul_one, Complex.norm_real]
    exact one_div_le_one_div_of_le hd (hgd x hx)
  have hinv : ∀ x ∈ Icc a b, |(g x)⁻¹| ≤ 1 / d := fun x hx => by
    rw [abs_inv, ← one_div]
    exact one_div_le_one_div_of_le hd (hgd x hx)
  have h1 := (abs_le.1 (hinv a ha)).2
  have h2 := (abs_le.1 (hinv b hb)).1
  rw [integral_cexp_eq hab hφ hg hg' h0]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) hrem).trans ?_)
  rw [hreal, show 4 / d = 1 / d + 1 / d + (1 / d + 1 / d) by ring]
  exact add_le_add (add_le_add (hbd b hb) (hbd a ha)) (by linarith)

theorem norm_integral_cexp_le_of_le_second_deriv {φ g g' : ℝ → ℝ} {a b μ : ℝ} (hab : a ≤ b)
    (hμ : 0 < μ) (hφ : ∀ x, HasDerivAt φ (g x) x) (hg : ∀ x, HasDerivAt g (g' x) x)
    (hg' : Continuous g') (hpos : ∀ x ∈ Icc a b, μ ≤ g' x) :
    ‖∫ x in a..b, cexp (φ x * I)‖ ≤ 10 / √μ := by
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun x => (hg x).continuousAt
  have hinc : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → μ * (y - x) ≤ g y - g x :=
    (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv hgc.continuousOn
      (fun z _ => (hg z).differentiableAt.differentiableWithinAt)
      fun z hz => by rw [(hg z).deriv]; exact hpos z (interior_subset hz)
  have ha := left_mem_Icc.2 hab
  have hb := right_mem_Icc.2 hab
  -- `c` is the zero of `g`, or the end of the interval nearest to it
  obtain ⟨c, hc, hcg⟩ : ∃ c ∈ Icc a b, ∀ x ∈ Icc a b, μ * |x - c| ≤ |g x| := by
    rcases le_total 0 (g a) with h | h
    · refine ⟨a, ha, fun x hx => ?_⟩
      rw [abs_of_nonneg (sub_nonneg.2 hx.1)]
      exact le_trans (by linarith [hinc a ha x hx hx.1]) (le_abs_self _)
    rcases le_total (g b) 0 with h' | h'
    · refine ⟨b, hb, fun x hx => ?_⟩
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hx.2)]
      exact le_trans (by linarith [hinc x hx b hb hx.2]) (neg_le_abs _)
    obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hab hgc.continuousOn (⟨h, h'⟩ : (0 : ℝ) ∈ Icc _ _)
    refine ⟨c, hc, fun x hx => ?_⟩
    rcases le_total c x with hcx | hcx
    · rw [abs_of_nonneg (sub_nonneg.2 hcx)]
      exact le_trans (by linarith [hinc c hc x hx hcx]) (le_abs_self _)
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hcx)]
      exact le_trans (by linarith [hinc x hx c hc hcx]) (neg_le_abs _)
  have hs : 0 < √μ := Real.sqrt_pos.2 hμ
  -- away from the interval `[c - 1 / √μ, c + 1 / √μ]` the first derivative is at least `√μ`
  have hfar : ∀ x ∈ Icc a b, 1 / √μ ≤ |x - c| → √μ ≤ |g x| := fun x hx h => by
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left h hμ.le).trans (hcg x hx))
    rw [mul_one_div, le_div_iff₀ hs, Real.mul_self_sqrt hμ.le]
  have h0 : 0 < 1 / √μ := by positivity
  have h1 : ‖∫ x in a..max a (c - 1 / √μ), cexp (φ x * I)‖ ≤ 4 / √μ := by
    rcases le_total a (c - 1 / √μ) with hle | hle
    · rw [max_eq_right hle]
      have hsub : ∀ x ∈ Icc a (c - 1 / √μ), x ∈ Icc a b := fun x hx =>
        ⟨hx.1, by linarith [hx.2, hc.2]⟩
      refine norm_integral_cexp_le_of_le_abs_deriv hle hs hφ hg hg'
        (fun x hx => hμ.le.trans (hpos x (hsub x hx))) fun x hx => hfar x (hsub x hx) ?_
      rw [abs_sub_comm]
      exact le_trans (by linarith [hx.2]) (le_abs_self _)
    · rw [max_eq_left hle, intervalIntegral.integral_same, norm_zero]
      positivity
  have h3 : ‖∫ x in min b (c + 1 / √μ)..b, cexp (φ x * I)‖ ≤ 4 / √μ := by
    rcases le_total (c + 1 / √μ) b with hle | hle
    · rw [min_eq_right hle]
      have hsub : ∀ x ∈ Icc (c + 1 / √μ) b, x ∈ Icc a b := fun x hx =>
        ⟨by linarith [hx.1, hc.1], hx.2⟩
      refine norm_integral_cexp_le_of_le_abs_deriv hle hs hφ hg hg'
        (fun x hx => hμ.le.trans (hpos x (hsub x hx))) fun x hx => hfar x (hsub x hx) ?_
      exact le_trans (by linarith [hx.1]) (le_abs_self _)
    · rw [min_eq_left hle, intervalIntegral.integral_same, norm_zero]
      positivity
  have h2 : ‖∫ x in max a (c - 1 / √μ)..min b (c + 1 / √μ), cexp (φ x * I)‖ ≤ 2 / √μ := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1)
      fun x _ => (Complex.norm_exp_ofReal_mul_I _).le).trans ?_
    have h4 : max a (c - 1 / √μ) ≤ min b (c + 1 / √μ) :=
      max_le (le_min hab (by linarith [hc.1])) (le_min (by linarith [hc.2]) (by linarith))
    rw [one_mul, abs_of_nonneg (sub_nonneg.2 h4)]
    calc _ ≤ c + 1 / √μ - (c - 1 / √μ) := sub_le_sub (min_le_right _ _) (le_max_right _ _)
      _ = 2 / √μ := by ring
  have hI : ∀ u v, IntervalIntegrable (fun x : ℝ => cexp (φ x * I)) volume u v :=
    fun u v => (continuous_cexp_phase hφ).intervalIntegrable u v
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI a (max a (c - 1 / √μ))) (hI _ b),
    ← intervalIntegral.integral_add_adjacent_intervals (hI _ (min b (c + 1 / √μ))) (hI _ b)]
  refine (norm_add_le _ _).trans ((add_le_add h1 ((norm_add_le _ _).trans
    (add_le_add h2 h3))).trans (le_of_eq ?_))
  ring

/-- A truncated tail of a Gaussian integral with complex parameter. -/
private theorem norm_integral_gaussian_tail_le {b : ℂ} {α R : ℝ} (hb : 0 < b.re) (hα : 0 < α)
    (hR : α ≤ R) : ‖∫ x in α..R, cexp (-b * (x : ℂ) ^ 2)‖ ≤ 1 / (‖b‖ * α) := by
  have hb0 : b ≠ 0 := fun h => by simp [h] at hb
  have hbn : 0 < ‖b‖ := norm_pos_iff.2 hb0
  have hpos : ∀ x ∈ Icc α R, (0 : ℝ) < x := fun x hx => hα.trans_le hx.1
  have hne : ∀ x ∈ Icc α R, (x : ℂ) ≠ 0 := fun x hx => by exact_mod_cast (hpos x hx).ne'
  have hle1 : ∀ x : ℝ, ‖cexp (-b * (x : ℂ) ^ 2)‖ ≤ 1 := fun x => by
    rw [norm_cexp_neg_mul_sq]
    exact Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg x])
  have h1 := integral_add_mul_cexp (ψ := fun x : ℝ => -b * (x : ℂ) ^ 2)
    (ψ' := fun x : ℝ => -b * (2 * x)) (h := fun x : ℝ => -(2 * b)⁻¹ * (x : ℂ)⁻¹)
    (h' := fun x : ℝ => (2 * b)⁻¹ * ((x : ℂ) ^ 2)⁻¹) hR
    (fun x => by simpa using ((hasDerivAt_id' x).ofReal_comp.fun_pow 2).const_mul (-b))
    (by fun_prop) (fun x hx => by
      refine (((hasDerivAt_id' x).ofReal_comp.fun_inv (hne x hx)).const_mul _).congr_deriv ?_
      push_cast
      ring)
    (continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun x hx => pow_ne_zero 2 (hne x hx)))
  have h2 : ∫ x in α..R, -(2 * b)⁻¹ * (x : ℂ)⁻¹ * (-b * (2 * x)) * cexp (-b * (x : ℂ) ^ 2) =
      ∫ x in α..R, cexp (-b * (x : ℂ) ^ 2) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hR] at hx
    have := hne x hx
    field_simp
  have hint : IntervalIntegrable (fun x : ℝ => (2 * ‖b‖)⁻¹ * (x ^ 2)⁻¹) volume α R := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hR]
    exact continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun x hx =>
      pow_ne_zero 2 (hpos x hx).ne')
  have h3 : ∫ x in α..R, (2 * ‖b‖)⁻¹ * (x ^ 2)⁻¹ = (2 * ‖b‖)⁻¹ * -R⁻¹ - (2 * ‖b‖)⁻¹ * -α⁻¹ := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => (2 * ‖b‖)⁻¹ * -x⁻¹)
      (fun x hx => ?_) hint
    rw [uIcc_of_le hR] at hx
    refine (((hasDerivAt_id' x).fun_inv (hpos x hx).ne').fun_neg.const_mul _).congr_deriv ?_
    ring
  have h4 : ‖∫ x in α..R, (2 * b)⁻¹ * ((x : ℂ) ^ 2)⁻¹ * cexp (-b * (x : ℂ) ^ 2)‖ ≤
      ∫ x in α..R, (2 * ‖b‖)⁻¹ * (x ^ 2)⁻¹ := by
    refine intervalIntegral.norm_integral_le_of_norm_le hR (ae_of_all _ fun x _ => ?_) hint
    rw [norm_mul, norm_mul, norm_inv, norm_inv, norm_mul, norm_pow, Complex.norm_real,
      Complex.norm_ofNat, Real.norm_eq_abs, sq_abs]
    exact mul_le_of_le_one_right (by positivity) (hle1 x)
  have h5 : ∀ x ∈ Icc α R, ‖-(2 * b)⁻¹ * (x : ℂ)⁻¹ * cexp (-b * (x : ℂ) ^ 2)‖ ≤
      (2 * ‖b‖)⁻¹ * x⁻¹ := fun x hx => by
    rw [norm_mul, norm_mul, norm_neg, norm_inv, norm_inv, norm_mul, Complex.norm_real,
      Complex.norm_ofNat, Real.norm_of_nonneg (hpos x hx).le]
    exact mul_le_of_le_one_right (by have := hpos x hx; positivity) (hle1 x)
  rw [h2, ← eq_sub_iff_add_eq'] at h1
  rw [h1]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add
    (h5 R (right_mem_Icc.2 hR)) (h5 α (left_mem_Icc.2 hR)))) (h4.trans h3.le)).trans (le_of_eq ?_))
  field_simp
  ring

/-- The truncated Fresnel integral. -/
private theorem norm_integral_cexp_sq_le {s α : ℝ} (hs : 0 < s) (hα : 0 < α) :
    ‖∫ x in -α..α, cexp ((s * x ^ 2 / 2 : ℝ) * I)‖ ≤ √(2 * π / s) + 4 / (s * α) := by
  -- the same bound for the Gaussian integrals with parameter `η - s / 2 * I`, `0 < η`
  have key : ∀ η : ℝ, 0 < η → ‖∫ x in -α..α, cexp (-((η : ℂ) - s / 2 * I) * (x : ℂ) ^ 2)‖ ≤
      √(2 * π / s) + 4 / (s * α) := by
    intro η hη
    set b : ℂ := (η : ℂ) - s / 2 * I with hbdef
    have hb : 0 < b.re := by simpa [hbdef] using hη
    have hbn : s / 2 ≤ ‖b‖ := by
      have := Complex.abs_im_le_norm b
      rwa [show b.im = -(s / 2) by simp [hbdef], abs_neg, abs_of_pos (by positivity)] at this
    have hbpos : 0 < ‖b‖ := lt_of_lt_of_le (by positivity) hbn
    have hI : ∀ u v, IntervalIntegrable (fun x : ℝ => cexp (-b * (x : ℂ) ^ 2)) volume u v :=
      fun u v => (by fun_prop : Continuous fun x : ℝ => cexp (-b * (x : ℂ) ^ 2)).intervalIntegrable
        u v
    have hlim := ((intervalIntegral_tendsto_integral (integrable_cexp_neg_mul_sq hb)
      tendsto_neg_atTop_atBot tendsto_id).norm).add_const (2 / (‖b‖ * α))
    have hle : ∀ᶠ R : ℝ in atTop, ‖∫ x in -α..α, cexp (-b * (x : ℂ) ^ 2)‖ ≤
        ‖∫ x in -R..id R, cexp (-b * (x : ℂ) ^ 2)‖ + 2 / (‖b‖ * α) := by
      filter_upwards [eventually_ge_atTop α] with R hR
      have h1 := norm_integral_gaussian_tail_le hb hα hR
      have h2 : ‖∫ x in -R..-α, cexp (-b * (x : ℂ) ^ 2)‖ ≤ 1 / (‖b‖ * α) := by
        rw [← intervalIntegral.integral_comp_neg fun x : ℝ => cexp (-b * (x : ℂ) ^ 2)]
        simpa using h1
      have h3 : ∫ x in -α..α, cexp (-b * (x : ℂ) ^ 2) =
          (∫ x in -R..id R, cexp (-b * (x : ℂ) ^ 2)) -
            ((∫ x in -R..-α, cexp (-b * (x : ℂ) ^ 2)) + ∫ x in α..R, cexp (-b * (x : ℂ) ^ 2)) := by
        rw [id_eq, ← intervalIntegral.integral_add_adjacent_intervals (hI (-R) (-α)) (hI (-α) R),
          ← intervalIntegral.integral_add_adjacent_intervals (hI (-α) α) (hI α R)]
        ring
      rw [h3]
      refine (norm_sub_le _ _).trans (add_le_add le_rfl ((norm_add_le _ _).trans
        ((add_le_add h2 h1).trans (le_of_eq ?_))))
      ring
    refine (ge_of_tendsto hlim hle).trans ?_
    rw [integral_gaussian_complex hb, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_real, norm_div, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      ← Real.sqrt_eq_rpow]
    refine add_le_add (Real.sqrt_le_sqrt ?_) ?_
    · rw [div_le_div_iff₀ hbpos hs]
      nlinarith [Real.pi_pos]
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
  -- let `η` tend to `0`
  have hcont : Continuous fun η : ℝ =>
      ‖∫ x in -α..α, cexp (-((η : ℂ) - s / 2 * I) * (x : ℂ) ^ 2)‖ :=
    continuous_norm.comp
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) _ _)
  have h0 : ∫ x in -α..α, cexp ((s * x ^ 2 / 2 : ℝ) * I) =
      ∫ x in -α..α, cexp (-(((0 : ℝ) : ℂ) - s / 2 * I) * (x : ℂ) ^ 2) := by
    congr 1 with x
    push_cast
    ring_nf
  rw [h0]
  refine le_of_tendsto ((hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))) ?_
  filter_upwards [self_mem_nhdsWithin] with η hη using key η hη

theorem norm_integral_cexp_le_near_stationary {φ g g' g'' : ℝ → ℝ} {x₀ ρ s : ℝ} (hρ : 0 < ρ)
    (hφ : ∀ x, HasDerivAt φ (g x) x) (hg : ∀ x, HasDerivAt g (g' x) x)
    (hg' : ∀ x, HasDerivAt g' (g'' x) x) (h0 : g x₀ = 0) (h1 : 1 ≤ g' x₀)
    (hs : ∀ x, |x - x₀| ≤ ρ → |g'' x| ≤ s) :
    ‖∫ x in (x₀ - ρ)..(x₀ + ρ), cexp (φ x * I)‖ ≤ √(2 * π) + 4 / ρ + 2 * s * ρ ^ 4 := by
  set c := g' x₀ with hc
  have hc0 : 0 < c := by linarith
  have hs0 : 0 ≤ s := (abs_nonneg _).trans (hs x₀ (by simpa using hρ.le))
  have hball : ∀ x ∈ Icc (x₀ - ρ) (x₀ + ρ), |x - x₀| ≤ ρ := fun x hx =>
    abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hx₀ : x₀ ∈ Icc (x₀ - ρ) (x₀ + ρ) := ⟨by linarith, by linarith⟩
  -- a function vanishing at `x₀` is at most `ρ` times a bound for its derivative
  have hmvt : ∀ {f f' : ℝ → ℝ} {C : ℝ}, 0 ≤ C → (∀ x, HasDerivAt f (f' x) x) → f x₀ = 0 →
      (∀ x ∈ Icc (x₀ - ρ) (x₀ + ρ), |f' x| ≤ C) → ∀ x ∈ Icc (x₀ - ρ) (x₀ + ρ), |f x| ≤ C * ρ := by
    intro f f' C hC hf hf0 hf' x hx
    have := (convex_Icc (𝕜 := ℝ) (x₀ - ρ) (x₀ + ρ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y _ => (hf y).hasDerivWithinAt) hf' hx₀ hx
    rw [hf0, sub_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_left (hball x hx) hC)
  -- compare `φ` with its quadratic Taylor polynomial at `x₀`
  have e1 := hmvt hs0 (fun x => (hg' x).sub_const c) (sub_self c) fun x hx => hs x (hball x hx)
  have e2 := hmvt (f := fun x => g x - c * (x - x₀)) (by positivity)
    (fun x => by simpa using (hg x).fun_sub (((hasDerivAt_id' x).sub_const x₀).const_mul c))
    (by simp [h0]) e1
  have e3 := hmvt (f := fun x => φ x - (φ x₀ + c * (x - x₀) ^ 2 / 2)) (by positivity)
    (fun x => by
      refine ((hφ x).fun_sub ((((((hasDerivAt_id' x).sub_const x₀).fun_pow 2).const_mul
        c).div_const 2).const_add (φ x₀))).congr_deriv ?_
      push_cast
      ring) (by simp) e2
  have hmain : ‖∫ x in (x₀ - ρ)..(x₀ + ρ), cexp ((φ x₀ + c * (x - x₀) ^ 2 / 2 : ℝ) * I)‖ ≤
      √(2 * π) + 4 / ρ := by
    have h2 : ∫ x in (x₀ - ρ)..(x₀ + ρ), cexp ((φ x₀ + c * (x - x₀) ^ 2 / 2 : ℝ) * I) =
        cexp (φ x₀ * I) * ∫ x in -ρ..ρ, cexp ((c * x ^ 2 / 2 : ℝ) * I) := by
      have h3 := intervalIntegral.integral_comp_sub_right (a := x₀ - ρ) (b := x₀ + ρ)
        (fun x : ℝ => cexp (φ x₀ * I) * cexp ((c * x ^ 2 / 2 : ℝ) * I)) x₀
      rw [show x₀ - ρ - x₀ = -ρ by ring, show x₀ + ρ - x₀ = ρ by ring] at h3
      rw [← intervalIntegral.integral_const_mul, ← h3]
      congr 1 with x
      rw [← Complex.exp_add, Complex.ofReal_add, add_mul]
    rw [h2, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    refine (norm_integral_cexp_sq_le hc0 hρ).trans (add_le_add (Real.sqrt_le_sqrt ?_) ?_)
    · exact div_le_self (by positivity) h1
    · exact div_le_div_of_nonneg_left (by norm_num) hρ (le_mul_of_one_le_left hρ.le h1)
  have hdiff : ‖∫ x in (x₀ - ρ)..(x₀ + ρ), (cexp (φ x * I) -
      cexp ((φ x₀ + c * (x - x₀) ^ 2 / 2 : ℝ) * I))‖ ≤ 2 * s * ρ ^ 4 := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := s * ρ * ρ * ρ)
      fun x hx => ?_).trans (le_of_eq ?_)
    · rw [uIoc_of_le (by linarith)] at hx
      have h4 : cexp (φ x * I) - cexp ((φ x₀ + c * (x - x₀) ^ 2 / 2 : ℝ) * I) =
          cexp ((φ x₀ + c * (x - x₀) ^ 2 / 2 : ℝ) * I) *
            (cexp (I * (φ x - (φ x₀ + c * (x - x₀) ^ 2 / 2) : ℝ)) - 1) := by
        rw [mul_sub, ← Complex.exp_add, mul_one]
        congr 2
        push_cast
        ring
      rw [h4, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans (e3 x (Ioc_subset_Icc_self hx))
    · rw [show x₀ + ρ - (x₀ - ρ) = 2 * ρ by ring, abs_of_pos (by positivity)]
      ring
  rw [intervalIntegral.integral_sub ((continuous_cexp_phase hφ).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun x : ℝ =>
      cexp ((φ x₀ + c * (x - x₀) ^ 2 / 2 : ℝ) * I)).intervalIntegrable _ _)] at hdiff
  have := norm_le_norm_add_norm_sub' (∫ x in (x₀ - ρ)..(x₀ + ρ), cexp (φ x * I))
    (∫ x in (x₀ - ρ)..(x₀ + ρ), cexp ((φ x₀ + c * (x - x₀) ^ 2 / 2 : ℝ) * I))
  linarith

theorem norm_integral_cexp_sub_boundary_le {φ g g' g'' : ℝ → ℝ} {a b d σ s : ℝ} (hab : a ≤ b)
    (hd : 0 < d) (hφ : ∀ x, HasDerivAt φ (g x) x) (hg : ∀ x, HasDerivAt g (g' x) x)
    (hg' : ∀ x, HasDerivAt g' (g'' x) x) (hg'' : Continuous g'')
    (hgd : ∀ x ∈ Icc a b, d ≤ |g x|) (hσ : ∀ x ∈ Icc a b, |g' x| ≤ σ)
    (hs : ∀ x ∈ Icc a b, |g'' x| ≤ s) :
    ‖(∫ x in a..b, cexp (φ x * I)) -
        (cexp (φ b * I) / (g b * I) - cexp (φ a * I) / (g a * I))‖ ≤
      2 * σ / d ^ 3 + (b - a) * (s / d ^ 3 + 3 * σ ^ 2 / d ^ 4) := by
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun x => (hg x).continuousAt
  have hg'c : Continuous g' := continuous_iff_continuousAt.2 fun x => (hg' x).continuousAt
  have h0 : ∀ x ∈ Icc a b, g x ≠ 0 := fun x hx => ne_zero_of_le_abs hd (hgd x hx)
  have ha := left_mem_Icc.2 hab
  have hb := right_mem_Icc.2 hab
  have hσ0 : 0 ≤ σ := (abs_nonneg _).trans (hσ a ha)
  have hs0 : 0 ≤ s := (abs_nonneg _).trans (hs a ha)
  -- a second integration by parts
  have h1 := integral_add_mul_cexp (h := fun x => ((g' x / g x ^ 3 : ℝ) : ℂ))
    (h' := fun x => ((g'' x / g x ^ 3 - 3 * g' x ^ 2 / g x ^ 4 : ℝ) : ℂ)) hab
    (fun x => (hφ x).ofReal_comp.mul_const I) (by fun_prop) (fun x hx => by
      have := h0 x hx
      refine HasDerivAt.ofReal_comp (((hg' x).fun_div ((hg x).fun_pow 3)
        (pow_ne_zero 3 this)).congr_deriv ?_)
      field_simp
      push_cast
      ring)
    (Complex.continuous_ofReal.comp_continuousOn
      ((hg''.continuousOn.div (by fun_prop) fun x hx => pow_ne_zero 3 (h0 x hx)).sub
        ((by fun_prop : Continuous fun x => 3 * g' x ^ 2).continuousOn.div (by fun_prop)
          fun x hx => pow_ne_zero 4 (h0 x hx))))
  have h2 : ∫ x in a..b, ((g' x / g x ^ 3 : ℝ) : ℂ) * (g x * I) * cexp (φ x * I) =
      ∫ x in a..b, ((g' x / g x ^ 2 : ℝ) : ℂ) * I * cexp (φ x * I) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hab] at hx
    have : (g x : ℂ) ≠ 0 := by exact_mod_cast h0 x hx
    push_cast
    field_simp
  have hquot : ∀ {y C : ℝ} (k : ℕ), |y| ≤ C → ∀ x ∈ Icc a b, |y / g x ^ k| ≤ C / d ^ k :=
    fun k hy x hx => by
      rw [abs_div, abs_pow]
      exact div_le_div₀ ((abs_nonneg _).trans hy) hy (by positivity)
        (pow_le_pow_left₀ hd.le (hgd x hx) k)
  have hbdry : ∀ x ∈ Icc a b, ‖((g' x / g x ^ 3 : ℝ) : ℂ) * cexp (φ x * I)‖ ≤ σ / d ^ 3 :=
    fun x hx => by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real]
      exact hquot 3 (hσ x hx) x hx
  have hrem : ‖∫ x in a..b, ((g'' x / g x ^ 3 - 3 * g' x ^ 2 / g x ^ 4 : ℝ) : ℂ) *
      cexp (φ x * I)‖ ≤ (b - a) * (s / d ^ 3 + 3 * σ ^ 2 / d ^ 4) := by
    rw [mul_comm, ← abs_of_nonneg (sub_nonneg.2 hab)]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
    rw [uIoc_of_le hab] at hx
    have hx' := Ioc_subset_Icc_self hx
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real]
    refine (abs_sub _ _).trans (add_le_add (hquot 3 (hs x hx') x hx') (hquot 4 ?_ x hx'))
    rw [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    gcongr
    exact hσ x hx'
  rw [h2, ← eq_sub_iff_add_eq'] at h1
  rw [integral_cexp_eq hab hφ hg hg'c h0, h1, sub_sub_cancel_left, neg_sub]
  refine (norm_sub_le _ _).trans ((add_le_add hrem ((norm_sub_le _ _).trans
    (add_le_add (hbdry b hb) (hbdry a ha)))).trans (le_of_eq ?_))
  ring

end MathlibExt.Analysis.OscillatoryIntegral
