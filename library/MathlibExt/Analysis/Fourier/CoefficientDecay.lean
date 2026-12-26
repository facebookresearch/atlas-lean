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

Let $f$ be $2\pi$-periodic with $f(x)=f(0)+\int_0^xg$, where $g$ is integrable and bounded on
bounded intervals. Shifting by $h=\pi/|n|$ multiplies the $n$-th Fourier coefficient by
$e^{inh}=-1$, so twice its modulus is at most the mean of $|f(x+h)-f(x)|\le Mh$. Hence
$|c_n|\le M\pi/(2|n|)$.
-/

public section

open Complex MeasureTheory intervalIntegral Set

namespace FourierCoefficientDecay

/-- The coefficient bound for the expanded integral. -/
private theorem exists_norm_integral_le {f g : ℝ → ℂ} (hper : Function.Periodic f (2 * Real.pi))
    (hint : ∀ a b, IntervalIntegrable g volume a b)
    (hbdd : ∀ a b, ∃ M, ∀ x ∈ Icc a b, ‖g x‖ ≤ M)
    (hf : ∀ x, f x = f 0 + ∫ t in (0 : ℝ)..x, g t) :
    ∃ C > 0, ∀ n : ℤ, n ≠ 0 →
      ‖(1 / (2 * Real.pi) : ℂ) * ∫ x in -Real.pi..Real.pi, f x * exp (-(n * x) * I)‖ ≤
        C / |(n : ℝ)| := by
  have hπ := Real.pi_pos
  obtain ⟨M₀, hM₀⟩ := hbdd (-Real.pi) (2 * Real.pi)
  set M := max M₀ 0 with hMdef
  have hM : 0 ≤ M := le_max_right _ _
  have hgM : ∀ x ∈ Icc (-Real.pi) (2 * Real.pi), ‖g x‖ ≤ M :=
    fun x hx ↦ (hM₀ x hx).trans (le_max_left _ _)
  -- `f` is continuous, being a primitive
  have hfc : Continuous f := by
    have := (continuous_primitive hint 0).const_add (f 0)
    exact this.congr fun x ↦ (hf x).symm
  -- increments over short steps from `[-π, π]`
  have hinc : ∀ x ∈ Icc (-Real.pi) Real.pi, ∀ h ∈ Icc (0 : ℝ) Real.pi,
      ‖f (x + h) - f x‖ ≤ M * h := by
    intro x hx h hh
    have heq : f (x + h) - f x = ∫ t in x..x + h, g t := by
      rw [hf (x + h), hf x, add_sub_add_left_eq_sub,
        integral_interval_sub_left (hint 0 (x + h)) (hint 0 x)]
    rw [heq]
    have := norm_integral_le_of_norm_le_const (a := x) (b := x + h) (f := g) (C := M)
      fun t ht ↦ by
        rw [uIoc_of_le (by linarith [hh.1])] at ht
        exact hgM t ⟨by linarith [hx.1, ht.1], by linarith [hx.2, hh.2, ht.2]⟩
    rwa [show |x + h - x| = h by rw [add_sub_cancel_left, abs_of_nonneg hh.1]] at this
  refine ⟨M * Real.pi / 2 + 1, by positivity, fun n hn ↦ ?_⟩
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
  -- the shifted integral is `e^{inh} c = -c`
  have hshift : (∫ x in -Real.pi..Real.pi, f (x + h) * e x) = -c := by
    have hperiod : Function.Periodic (fun u ↦ f u * e u) (2 * Real.pi) := fun u ↦ by
      simp only [hedef]
      rw [hper u, show -((n : ℂ) * ↑(u + 2 * Real.pi)) * I = -((n : ℂ) * u) * I +
        ((-n : ℤ) : ℂ) * (2 * Real.pi * I) by push_cast; ring, exp_add, exp_int_mul_two_pi_mul_I,
        mul_one]
    have hsub : (fun x ↦ f (x + h) * e x) =
        fun x ↦ exp ((n : ℂ) * h * I) * (f (x + h) * e (x + h)) := by
      funext x
      simp only [hedef]
      rw [mul_left_comm, ← exp_add]
      congr 2
      push_cast; ring
    rw [hsub, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_add_right (fun u ↦ f u * e u) h,
      show Real.pi + h = (-Real.pi + h) + 2 * Real.pi by ring,
      hperiod.intervalIntegral_add_eq (-Real.pi + h) (-Real.pi),
      show -Real.pi + 2 * Real.pi = Real.pi by ring]
    have hexp : exp ((n : ℂ) * h * I) = -1 := by
      rcases lt_or_gt_of_ne (Int.cast_ne_zero.mpr hn : (n : ℝ) ≠ 0) with hneg | hpos
      · rw [hhdef, abs_of_neg hneg, show (n : ℂ) * ↑(Real.pi / -(n : ℝ)) * I = -(Real.pi * I) by
          push_cast; field_simp, exp_neg, exp_pi_mul_I]; norm_num
      · rw [hhdef, abs_of_pos hpos, show (n : ℂ) * ↑(Real.pi / (n : ℝ)) * I = Real.pi * I by
          push_cast; field_simp, exp_pi_mul_I]
    rw [hexp, neg_one_mul]
  -- bound `2 ‖c‖` by the mean increment
  have hint_e : ∀ k : ℝ,
      IntervalIntegrable (fun x ↦ f (x + k) * e x) volume (-Real.pi) Real.pi :=
    fun k ↦ ((hfc.comp (continuous_id.add continuous_const)).mul
      (by fun_prop)).intervalIntegrable _ _
  have h2c : (∫ x in -Real.pi..Real.pi, (f (x + h) - f x) * e x) = -2 * c := by
    simp only [sub_mul]
    rw [integral_sub (hint_e h) (by simpa using hint_e 0), hshift]
    ring
  have hle : ‖∫ x in -Real.pi..Real.pi, (f (x + h) - f x) * e x‖ ≤ M * h * |Real.pi - -Real.pi| :=
    norm_integral_le_of_norm_le_const fun x hx ↦ by
      rw [uIoc_of_le (by linarith)] at hx
      have he1 : ‖e x‖ = 1 := by
        simp only [hedef]
        rw [show -((n : ℂ) * x) * I = ((-(n * x) : ℝ) : ℂ) * I by push_cast; ring,
          norm_exp_ofReal_mul_I]
      rw [norm_mul, he1, mul_one]
      exact hinc x ⟨hx.1.le, hx.2⟩ h ⟨hh0, hhπ⟩
  rw [h2c, norm_mul, norm_neg, show ‖(2 : ℂ)‖ = 2 by norm_num,
    show |Real.pi - -Real.pi| = 2 * Real.pi by rw [sub_neg_eq_add, abs_of_pos (by linarith)]; ring]
    at hle
  rw [norm_mul, show ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) by
    rw [norm_div, norm_one, show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
      norm_real, Real.norm_of_nonneg (by positivity)]]
  rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) hn']
  have hc : ‖c‖ ≤ M * h * Real.pi := by linarith
  rw [hhdef] at hc
  have : ‖c‖ * |(n : ℝ)| ≤ M * Real.pi * Real.pi := by
    have := mul_le_mul_of_nonneg_right hc hn'.le
    rwa [show M * (Real.pi / |(n : ℝ)|) * Real.pi * |(n : ℝ)| = M * Real.pi * Real.pi by
      field_simp] at this
  nlinarith [hM]

/-- Mathlib's Fourier coefficient on `[-π, π]` is the expanded integral. -/
private theorem fourierCoeffOn_eq (f : ℝ → ℂ) (n : ℤ) :
    AddCircle.fourierCoeffOn (neg_lt_self Real.pi_pos) f n = (1 / (2 * Real.pi) : ℂ) *
      ∫ x in -Real.pi..Real.pi, f x * exp (-(n * x) * I) := by
  rw [AddCircle.fourierCoeffOn_eq_integral]
  simp only [real_smul, smul_eq_mul, ofReal_div, ofReal_one, ofReal_sub, ofReal_neg]
  congr 1
  · congr 1; ring
  · apply intervalIntegral.integral_congr
    intro x _
    have : Fact (0 < Real.pi - -Real.pi) := ⟨by linarith [Real.pi_pos]⟩
    change (AddCircle.fourier (-n) (x : AddCircle (Real.pi - -Real.pi)) : ℂ) * f x = f x * _
    rw [AddCircle.fourier_coe_apply, mul_comm (exp _)]; congr 2
    push_cast
    field_simp [Real.pi_ne_zero]; ring

/-- **Fourier coefficients of a periodic primitive are $O(1/|n|)$.** Let $g:\mathbb R\to\mathbb C$
be integrable and bounded on every bounded interval, and let $f:\mathbb R\to\mathbb C$ be
$2\pi$-periodic with $f(x)=f(0)+\int_0^xg$ for every $x$. Write
$c_n=\frac1{2\pi}\int_{-\pi}^{\pi}f(x)e^{-inx}\,dx$, Mathlib's `fourierCoeffOn` on
$[-\pi,\pi]$. Then there is $C>0$ with $|c_n|\le C/|n|$
for every integer $n\ne0$.

Source: posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§11.8, Exercise 11.8.11, p. 207, for $g$ Riemann integrable on every interval; the statement
assuming only integrability and boundedness on bounded intervals, and the proof, are derived
here. -/
theorem exists_norm_fourierCoeff_le {f g : ℝ → ℂ} (hper : Function.Periodic f (2 * Real.pi))
    (hint : ∀ a b, IntervalIntegrable g volume a b)
    (hbdd : ∀ a b, ∃ M, ∀ x ∈ Icc a b, ‖g x‖ ≤ M)
    (hf : ∀ x, f x = f 0 + ∫ t in (0 : ℝ)..x, g t) :
    ∃ C > 0, ∀ n : ℤ, n ≠ 0 →
      ‖AddCircle.fourierCoeffOn (neg_lt_self Real.pi_pos) f n‖ ≤ C / |(n : ℝ)| := by
  obtain ⟨C, hC, h⟩ := exists_norm_integral_le hper hint hbdd hf
  exact ⟨C, hC, fun n hn ↦ by rw [fourierCoeffOn_eq]; exact h n hn⟩

end FourierCoefficientDecay
