/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Fourier coefficients of a primitive decay like `1 / |n|`

Let $f(x)=f(0)+\int_0^xg$, where $g$ is integrable on bounded intervals; neither periodicity of
$f$ nor boundedness of $g$ is needed. Shifting by $h=\pi/|n|$ multiplies the integrand
$f(x)e^{-inx}$ by $e^{inh}=-1$, and moving the window $[-\pi,\pi]$ by $h$ costs two boundary
terms of length $h$. With $G(x)=\int_0^x|g|$ we have $|f(x+h)-f(x)|\le G(x+h)-G(x)$, so if
$B$ bounds $|f|$ and $|G|$ on $[-\pi,2\pi]$, then $|c_n|\le B/|n|$.
-/

public section

open Complex MeasureTheory intervalIntegral Set

namespace FourierCoefficientDecay

/-- Moving `[-π, π]` by `h ∈ [0, π]` changes the integral of a function bounded by `B` on
`[-π, 2π]` by at most `2 B h`. -/
private theorem shift_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ℝ → E} (hφ : Continuous φ) {B h : ℝ}
    (hB : ∀ x ∈ Icc (-Real.pi) (2 * Real.pi), ‖φ x‖ ≤ B) (hh0 : 0 ≤ h) (hhπ : h ≤ Real.pi) :
    ‖(∫ x in -Real.pi + h..Real.pi + h, φ x) - ∫ x in -Real.pi..Real.pi, φ x‖ ≤ 2 * B * h := by
  have hπ := Real.pi_pos
  have hi : ∀ a b, IntervalIntegrable φ volume a b := fun a b ↦ hφ.intervalIntegrable a b
  rw [integral_interval_sub_interval_comm' (hi _ _) (hi _ _) (hi _ _)]
  have h1 : ‖∫ x in Real.pi..Real.pi + h, φ x‖ ≤ B * |Real.pi + h - Real.pi| :=
    norm_integral_le_of_norm_le_const fun x hx ↦ by
      rw [uIoc_of_le (by linarith)] at hx
      exact hB x ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h2 : ‖∫ x in -Real.pi..-Real.pi + h, φ x‖ ≤ B * |-Real.pi + h - -Real.pi| :=
    norm_integral_le_of_norm_le_const fun x hx ↦ by
      rw [uIoc_of_le (by linarith)] at hx
      exact hB x ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [show |Real.pi + h - Real.pi| = h by rw [add_sub_cancel_left, abs_of_nonneg hh0]] at h1
  rw [show |-Real.pi + h - -Real.pi| = h by
    rw [show -Real.pi + h - -Real.pi = h by ring, abs_of_nonneg hh0]] at h2
  calc _ ≤ ‖∫ x in Real.pi..Real.pi + h, φ x‖ + ‖∫ x in -Real.pi..-Real.pi + h, φ x‖ :=
        norm_sub_le _ _
    _ ≤ 2 * B * h := by linarith

/-- The coefficient bound for the expanded integral. -/
private theorem exists_norm_integral_le {f g : ℝ → ℂ}
    (hint : ∀ a b, IntervalIntegrable g volume a b)
    (hf : ∀ x, f x = f 0 + ∫ t in (0 : ℝ)..x, g t) :
    ∃ C > 0, ∀ n : ℤ, n ≠ 0 →
      ‖(1 / (2 * Real.pi) : ℂ) * ∫ x in -Real.pi..Real.pi, f x * exp (-(n * x) * I)‖ ≤
        C / |(n : ℝ)| := by
  have hπ := Real.pi_pos
  set G : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, ‖g t‖ with hGdef
  have hintn : ∀ a b, IntervalIntegrable (fun t ↦ ‖g t‖) volume a b :=
    fun a b ↦ (hint a b).norm
  have hGc : Continuous G := continuous_primitive hintn 0
  have hfc : Continuous f := by
    have := (continuous_primitive hint 0).const_add (f 0)
    exact this.congr fun x ↦ (hf x).symm
  obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hfc.continuousOn (s := Icc (-Real.pi) (2 * Real.pi)))
  obtain ⟨B₂, hB₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hGc.continuousOn (s := Icc (-Real.pi) (2 * Real.pi)))
  set B := max (max B₁ B₂) 0 with hBdef
  have hB0 : 0 ≤ B := le_max_right _ _
  have hfB : ∀ x ∈ Icc (-Real.pi) (2 * Real.pi), ‖f x‖ ≤ B :=
    fun x hx ↦ (hB₁ x hx).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hGB : ∀ x ∈ Icc (-Real.pi) (2 * Real.pi), ‖G x‖ ≤ B :=
    fun x hx ↦ (hB₂ x hx).trans ((le_max_right _ _).trans (le_max_left _ _))
  -- increments are controlled by the primitive of `‖g‖`
  have hinc : ∀ x h : ℝ, 0 ≤ h → ‖f (x + h) - f x‖ ≤ G (x + h) - G x := by
    intro x h hh
    have heq : f (x + h) - f x = ∫ t in x..x + h, g t := by
      rw [hf (x + h), hf x, add_sub_add_left_eq_sub,
        integral_interval_sub_left (hint 0 (x + h)) (hint 0 x)]
    have hGeq : G (x + h) - G x = ∫ t in x..x + h, ‖g t‖ :=
      integral_interval_sub_left (hintn 0 (x + h)) (hintn 0 x)
    rw [heq, hGeq]
    exact norm_integral_le_integral_norm (by linarith)
  refine ⟨B + 1, by positivity, fun n hn ↦ ?_⟩
  have hn' : (0 : ℝ) < |(n : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hn)
  set h : ℝ := Real.pi / |(n : ℝ)| with hhdef
  have hh0 : 0 ≤ h := by positivity
  have hhπ : h ≤ Real.pi := by
    rw [hhdef, div_le_iff₀ hn']
    have : (1 : ℝ) ≤ |(n : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn
    nlinarith
  set e : ℝ → ℂ := fun x ↦ exp (-(n * x) * I) with hedef
  set c : ℂ := ∫ x in -Real.pi..Real.pi, f x * e x with hcdef
  have he1 : ∀ x : ℝ, ‖e x‖ = 1 := fun x ↦ by
    simp only [hedef]
    rw [show -((n : ℂ) * x) * I = ((-(n * x) : ℝ) : ℂ) * I by push_cast; ring,
      norm_exp_ofReal_mul_I]
  have hec : Continuous e := by simp only [hedef]; fun_prop
  have hfe : Continuous (fun u ↦ f u * e u) := hfc.mul hec
  have hfeB : ∀ x ∈ Icc (-Real.pi) (2 * Real.pi), ‖f x * e x‖ ≤ B := fun x hx ↦ by
    rw [norm_mul, he1, mul_one]; exact hfB x hx
  -- the shifted integral is `-(∫ over [-π + h, π + h])`
  have hshift : (∫ x in -Real.pi..Real.pi, f (x + h) * e x) =
      -∫ x in -Real.pi + h..Real.pi + h, f x * e x := by
    have hsub : (fun x ↦ f (x + h) * e x) =
        fun x ↦ exp ((n : ℂ) * h * I) * (f (x + h) * e (x + h)) := by
      funext x
      simp only [hedef]
      rw [mul_left_comm, ← exp_add]
      congr 2
      push_cast; ring
    rw [hsub, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_add_right (fun u ↦ f u * e u) h]
    have hexp : exp ((n : ℂ) * h * I) = -1 := by
      rcases lt_or_gt_of_ne (Int.cast_ne_zero.mpr hn : (n : ℝ) ≠ 0) with hneg | hpos
      · rw [hhdef, abs_of_neg hneg, show (n : ℂ) * ↑(Real.pi / -(n : ℝ)) * I = -(Real.pi * I) by
          push_cast; field_simp, exp_neg, exp_pi_mul_I]; norm_num
      · rw [hhdef, abs_of_pos hpos, show (n : ℂ) * ↑(Real.pi / (n : ℝ)) * I = Real.pi * I by
          push_cast; field_simp, exp_pi_mul_I]
    rw [hexp, neg_one_mul]
  set R : ℂ := (∫ x in -Real.pi + h..Real.pi + h, f x * e x) - c with hRdef
  have hR : ‖R‖ ≤ 2 * B * h := shift_le hfe hfeB hh0 hhπ
  have hint_e : ∀ k : ℝ,
      IntervalIntegrable (fun x ↦ f (x + k) * e x) volume (-Real.pi) Real.pi :=
    fun k ↦ ((hfc.comp (continuous_id.add continuous_const)).mul hec).intervalIntegrable _ _
  have h2c : (∫ x in -Real.pi..Real.pi, (f (x + h) - f x) * e x) = -2 * c - R := by
    simp only [sub_mul]
    rw [integral_sub (hint_e h) (by simpa using hint_e 0), hshift, hRdef]
    ring
  have hGs : Continuous (fun x ↦ G (x + h)) := hGc.comp (continuous_id.add continuous_const)
  have hle : ‖∫ x in -Real.pi..Real.pi, (f (x + h) - f x) * e x‖ ≤ 2 * B * h := by
    calc _ ≤ ∫ x in -Real.pi..Real.pi, (G (x + h) - G x) :=
          norm_integral_le_of_norm_le (by linarith)
            (Filter.Eventually.of_forall fun x _ ↦ by
              rw [norm_mul, he1, mul_one]; exact hinc x h hh0)
            ((hGs.sub hGc).intervalIntegrable _ _)
      _ = (∫ x in -Real.pi + h..Real.pi + h, G x) - ∫ x in -Real.pi..Real.pi, G x := by
          rw [intervalIntegral.integral_sub (hGs.intervalIntegrable _ _)
            (hGc.intervalIntegrable _ _), intervalIntegral.integral_comp_add_right G h]
      _ ≤ ‖(∫ x in -Real.pi + h..Real.pi + h, G x) - ∫ x in -Real.pi..Real.pi, G x‖ :=
          Real.le_norm_self _
      _ ≤ 2 * B * h := shift_le hGc hGB hh0 hhπ
  rw [h2c] at hle
  have hc : 2 * ‖c‖ ≤ 4 * B * h := by
    have h2 : ‖(2 : ℂ) * c‖ ≤ ‖-2 * c - R‖ + ‖R‖ := by
      have : (2 : ℂ) * c = -(-2 * c - R) - R := by ring
      rw [this]
      exact (norm_sub_le _ _).trans (by rw [norm_neg])
    rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num] at h2
    linarith
  rw [norm_mul, show ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) by
    rw [norm_div, norm_one, show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
      norm_real, Real.norm_of_nonneg (by positivity)]]
  rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) hn']
  have hcn : ‖c‖ * |(n : ℝ)| ≤ 2 * B * Real.pi := by
    have hc' : ‖c‖ ≤ 2 * B * h := by linarith
    have := mul_le_mul_of_nonneg_right hc' hn'.le
    rwa [hhdef, show 2 * B * (Real.pi / |(n : ℝ)|) * |(n : ℝ)| = 2 * B * Real.pi by
      field_simp] at this
  nlinarith

/-- Mathlib's Fourier coefficient on `[-π, π]` is the expanded integral. -/
private theorem fourierCoeffOn_eq (f : ℝ → ℂ) (n : ℤ) :
    fourierCoeffOn (neg_lt_self Real.pi_pos) f n = (1 / (2 * Real.pi) : ℂ) *
      ∫ x in -Real.pi..Real.pi, f x * exp (-(n * x) * I) := by
  rw [fourierCoeffOn_eq_integral]
  simp only [real_smul, smul_eq_mul, ofReal_div, ofReal_one, ofReal_sub, ofReal_neg]
  congr 1
  · congr 1; ring
  · apply intervalIntegral.integral_congr
    intro x _
    have : Fact (0 < Real.pi - -Real.pi) := ⟨by linarith [Real.pi_pos]⟩
    change (fourier (-n) (x : AddCircle (Real.pi - -Real.pi)) : ℂ) * f x = f x * _
    rw [fourier_coe_apply, mul_comm (exp _)]; congr 2
    push_cast
    field_simp [Real.pi_ne_zero]; ring

/-- **Fourier coefficients of a primitive are $O(1/|n|)$.** Let $g:\mathbb R\to\mathbb C$
be integrable on every bounded interval, and let $f:\mathbb R\to\mathbb C$ satisfy
$f(x)=f(0)+\int_0^xg$ for every $x$. Write
$c_n=\frac1{2\pi}\int_{-\pi}^{\pi}f(x)e^{-inx}\,dx$, Mathlib's `fourierCoeffOn` on
$[-\pi,\pi]$. Then there is $C>0$ with $|c_n|\le C/|n|$
for every integer $n\ne0$. Neither periodicity of $f$ nor boundedness of $g$ is assumed.

Source: posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§11.8, Exercise 11.8.11, p. 207, for $f$ $2\pi$-periodic and $g$ Riemann integrable on every
interval; that exercise is the special case of this statement. The statement assuming only
integrability on bounded intervals, and the proof, are derived here. -/
theorem exists_norm_fourierCoeff_le {f g : ℝ → ℂ}
    (hint : ∀ a b, IntervalIntegrable g volume a b)
    (hf : ∀ x, f x = f 0 + ∫ t in (0 : ℝ)..x, g t) :
    ∃ C > 0, ∀ n : ℤ, n ≠ 0 →
      ‖fourierCoeffOn (neg_lt_self Real.pi_pos) f n‖ ≤ C / |(n : ℝ)| := by
  obtain ⟨C, hC, h⟩ := exists_norm_integral_le hint hf
  exact ⟨C, hC, fun n hn ↦ by rw [fourierCoeffOn_eq]; exact h n hn⟩

end FourierCoefficientDecay
