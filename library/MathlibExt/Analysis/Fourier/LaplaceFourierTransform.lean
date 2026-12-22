/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import MathlibExt.Analysis.Fourier.Scaling

/-!
# Fourier transforms of `e^{-|x|}` and of the Poisson kernel on the line

Use the convention $\hat f(u)=\int e^{iux}f(x)\,dx$, with the complex Bochner integral against
Lebesgue measure on the real line. Both formulas below have nonzero right-hand sides for the
stated parameters, so the integrands are integrable: the integral of a nonintegrable function
would be zero.

* $e^{-|x|}$ has transform $2/(1+u^2)$: split the line at $0$ and integrate the exponentials
  $e^{(iu\mp1)x}$;
* for $y>0$ the Poisson kernel $P(x,y)=\frac1\pi\frac{y}{x^2+y^2}$ has transform $e^{-|u|y}$. The
  transform of $e^{-|x|}$ is integrable by `integrable_inv_one_add_sq`, so Fourier inversion
  recovers $e^{-|x|}$ from $2/(1+u^2)$; rescaling the variable gives the transform of $P(\cdot,y)$.
-/

public section

open Complex MeasureTheory Set Real
open scoped FourierTransform

namespace LaplaceFourierTransform

private theorem integrableOn_Ioi (u : ℝ) :
    IntegrableOn (fun x : ℝ ↦ Complex.exp (u * x * I) * Real.exp (-|x|)) (Ioi 0) := by
  refine (integrableOn_exp_mul_complex_Ioi (a := u * I - 1) (by simp) 0).congr_fun
    (fun x hx ↦ ?_) measurableSet_Ioi
  simp only [abs_of_pos (show (0 : ℝ) < x from hx), ofReal_exp, ← Complex.exp_add]
  congr 1; push_cast; ring

private theorem integrableOn_Iic (u : ℝ) :
    IntegrableOn (fun x : ℝ ↦ Complex.exp (u * x * I) * Real.exp (-|x|)) (Iic 0) := by
  refine (integrableOn_exp_mul_complex_Iic (a := u * I + 1) (by simp) 0).congr_fun
    (fun x hx ↦ ?_) measurableSet_Iic
  simp only [abs_of_nonpos (show x ≤ 0 from hx), ofReal_exp, ← Complex.exp_add]
  congr 1; push_cast; ring

private theorem integrable (u : ℝ) :
    Integrable fun x : ℝ ↦ Complex.exp (u * x * I) * Real.exp (-|x|) := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact (integrableOn_Iic u).union (integrableOn_Ioi u)

/-- **The Fourier transform of $e^{-|x|}$.** For every real $u$,
$\int_{\mathbb R}e^{iux}e^{-|x|}\,dx=\dfrac{2}{1+u^2}$, with the complex Bochner integral
against Lebesgue measure.

Source: proved here. See also R. F. Bass, *Real Analysis for Graduate Students*, v5.0, Exercise
24.4(1), p. 366, and (16.1), p. 161 (not read; unverified). -/
theorem integral_exp_mul_exp_neg_abs (u : ℝ) :
    ∫ x : ℝ, Complex.exp (u * x * I) * Real.exp (-|x|) = 2 / (1 + u ^ 2) := by
  rw [← intervalIntegral.integral_Iic_add_Ioi (integrableOn_Iic u) (integrableOn_Ioi u)]
  have h1 : ∫ x in Iic (0 : ℝ), Complex.exp (u * x * I) * Real.exp (-|x|) =
      ∫ x in Iic (0 : ℝ), Complex.exp ((u * I + 1) * x) := by
    refine setIntegral_congr_fun measurableSet_Iic fun x hx ↦ ?_
    rw [abs_of_nonpos hx, ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  have h2 : ∫ x in Ioi (0 : ℝ), Complex.exp (u * x * I) * Real.exp (-|x|) =
      ∫ x in Ioi (0 : ℝ), Complex.exp ((u * I - 1) * x) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [abs_of_pos hx, ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [h1, h2, integral_exp_mul_complex_Iic (by simp), integral_exp_mul_complex_Ioi (by simp)]
  have hp : (u : ℂ) * I + 1 ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp at this
  have hm : (u : ℂ) * I - 1 ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp at this
  have hs : (1 : ℂ) + u ^ 2 ≠ 0 := by
    norm_cast; positivity
  simp only [ofReal_zero, mul_zero, Complex.exp_zero]
  field_simp
  ring_nf
  rw [I_sq]
  ring

/-- **The Fourier transform of the Poisson kernel on the line.** For $y>0$ let
$P(x,y)=\dfrac1\pi\dfrac{y}{x^2+y^2}$. For every real $u$, its complex Bochner integral against
Lebesgue measure satisfies $\int_{\mathbb R}e^{iux}P(x,y)\,dx=e^{-|u|y}$.

Source: proved here. See also R. F. Bass, *Real Analysis for Graduate Students*, v5.0, Exercise
24.4(2), p. 366, (24.4), p. 354, and (16.1), p. 161 (not read; unverified). -/
theorem integral_exp_mul_poissonKernel {y : ℝ} (hy : 0 < y) (u : ℝ) :
    ∫ x : ℝ, Complex.exp (u * x * I) * ((y / (π * (x ^ 2 + y ^ 2)) : ℝ) : ℂ) =
      Real.exp (-|u| * y) := by
  have hπ := Real.pi_pos
  set f : ℝ → ℂ := fun x ↦ ((Real.exp (-|x|) : ℝ) : ℂ) with hfdef
  have hfint : Integrable f := by simpa [f] using integrable 0
  have hFf : ∀ w, 𝓕 f w = 2 / (1 + ((2 * π * w : ℝ) : ℂ) ^ 2) := by
    intro w
    rw [fourier_real_eq_integral_exp_smul]
    have := integral_exp_mul_exp_neg_abs (-2 * π * w)
    rw [show ((-2 * π * w : ℝ) : ℂ) ^ 2 = ((2 * π * w : ℝ) : ℂ) ^ 2 by push_cast; ring] at this
    rw [← this]
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    simp only [f, smul_eq_mul]
    congr 2
    push_cast; ring
  have hFint : Integrable (𝓕 f) := by
    have h1 : Integrable fun w : ℝ ↦ (1 + (2 * π * w) ^ 2)⁻¹ :=
      integrable_inv_one_add_sq.comp_mul_left' (by positivity)
    refine ((h1.const_mul 2).ofReal).congr (ae_of_all _ fun w ↦ ?_)
    rw [hFf]
    simp only [Complex.coe_algebraMap]
    push_cast
    ring
  have hcont : ContinuousAt f (u * y) := by fun_prop
  -- the Poisson kernel is a dilation of `𝓕 f`
  set a : ℝ := 2 * π * y with hadef
  have ha : 0 < a := by positivity
  set P : ℝ → ℂ := fun x ↦ ((y / (π * (x ^ 2 + y ^ 2)) : ℝ) : ℂ) with hPdef
  have he : (fun t ↦ P (a * t)) = ((a : ℂ)⁻¹) • 𝓕 f := by
    funext t
    rw [Pi.smul_apply, hFf, smul_eq_mul]
    have hden : (1 : ℂ) + ((2 * π * t : ℝ) : ℂ) ^ 2 ≠ 0 := by norm_cast; positivity
    simp only [P, hadef]
    push_cast
    field_simp
    ring
  have hdil : ∀ w, 𝓕 P w = 𝓕 (𝓕 f) (w * a) := fun w ↦ by
    have H := Real.fourier_comp_mul_left_of_pos P ha (w * a)
    have hs : 𝓕 (((a : ℂ)⁻¹) • (𝓕 f)) = (a : ℂ)⁻¹ • 𝓕 (𝓕 f) :=
      VectorFourier.fourierIntegral_const_smul _ _ _ _ _
    rw [he, hs, mul_div_cancel_right₀ _ ha.ne'] at H
    change (a : ℂ)⁻¹ * 𝓕 (𝓕 f) (w * a) = (a : ℂ)⁻¹ * 𝓕 P w at H
    exact (mul_left_cancel₀ (inv_ne_zero (by exact_mod_cast ha.ne')) H).symm
  -- The integral in the statement is `𝓕 P` at `-u / (2π)`
  have hLHS : ∫ x : ℝ, Complex.exp (u * x * I) * ((y / (π * (x ^ 2 + y ^ 2)) : ℝ) : ℂ) =
      𝓕 P (-u / (2 * π)) := by
    rw [fourier_real_eq_integral_exp_smul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [P, smul_eq_mul]
    congr 2
    push_cast
    field_simp
  rw [hLHS, hdil, show -u / (2 * π) * a = -(u * y) by rw [hadef]; field_simp,
    ← fourierInv_eq_fourier_neg, hfint.fourierInv_fourier_eq hFint hcont]
  simp only [f, abs_mul, abs_of_pos hy, neg_mul]

end LaplaceFourierTransform
