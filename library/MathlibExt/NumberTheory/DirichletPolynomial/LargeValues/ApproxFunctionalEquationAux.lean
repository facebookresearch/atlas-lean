/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import MathlibExt.Analysis.SpecialFunctions.VanDerCorputDerivativeTests
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# An oscillatory integral in logarithmic coordinates

For real $\tau$ and $a \le b$ let
$$J(\tau) = \int_a^b e^{i(\tau x - 2\pi c e^x)}\, dx, \qquad c = \pm 1.$$
After the substitution $v = e^x$ this is the integral $\int_{e^a}^{e^b} v^{-1 + i\tau} e(-cv)\, dv$
that appears in the proof of the approximate functional equation of
[Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(Lemma 6.2)][guth2024largevalues]. This file proves the bound
$|J(\tau)| \le 18 |\tau|^{-1/2}$ for $|\tau| \ge 1$, uniformly in $a$ and $b$.

In the variable $x$ the amplitude is constant, so van der Corput's tests apply without a dyadic
decomposition. For $c = 1$ and $\tau \ge 1$ the phase $\varphi(x) = \tau x - 2\pi e^x$ has
$\varphi'(x) = \tau - 2\pi e^x \ge \tau/2$ for $e^x \le \tau/(4\pi)$ (first-derivative test) and
$|\varphi''(x)| = 2\pi e^x \ge \tau/2$ for $e^x \ge \tau/(4\pi)$ (second-derivative test). For
$c = 1$ and $\tau \le -1$ one has $|\varphi'| \ge |\tau|$ everywhere. The case $c = -1$ follows
by complex conjugation.

## References

* [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
  (§6, proof of Lemma 6.2)][guth2024largevalues]
-/

namespace MathlibExt.NumberTheory.DirichletPolynomial.LargeValues

open Complex MeasureTheory
open MathlibExt.Analysis.VanDerCorputDerivativeTests
open scoped Real

-- The phase `x ↦ τ x - 2π e^x` and its derivatives.
private theorem hasDerivAt_phase (τ x : ℝ) :
    HasDerivAt (fun x => τ * x - 2 * π * Real.exp x) (τ - 2 * π * Real.exp x) x := by
  exact (((hasDerivAt_id x).const_mul τ).sub
    ((Real.hasDerivAt_exp x).const_mul (2 * π))).congr_deriv (by simp)

private theorem hasDerivAt_phase' (τ x : ℝ) :
    HasDerivAt (fun x => τ - 2 * π * Real.exp x) (-(2 * π * Real.exp x)) x := by
  exact ((hasDerivAt_const x τ).sub
    ((Real.hasDerivAt_exp x).const_mul (2 * π))).congr_deriv (by simp)

private theorem antitoneOn_phase' (τ : ℝ) (s : Set ℝ) :
    AntitoneOn (fun x => τ - 2 * π * Real.exp x) s := fun x _ y _ hxy => by
  have := Real.exp_le_exp.mpr hxy
  have := Real.pi_pos
  simp only
  nlinarith

-- Where `e^x ≤ τ / (4π)`, the derivative of the phase is at least `τ / 2`.
private theorem norm_integral_le_of_le_log {τ a b : ℝ} (hτ : 0 < τ) (hab : a ≤ b)
    (hb : b ≤ Real.log (τ / (4 * π))) :
    ‖∫ x in a..b, cexp (((τ * x - 2 * π * Real.exp x : ℝ) : ℂ) * I)‖ ≤ 6 / τ := by
  have h := norm_integral_exp_le_of_deriv_monotone hab (half_pos hτ)
    (φ := fun x => τ * x - 2 * π * Real.exp x) (φ' := fun x => τ - 2 * π * Real.exp x)
    (fun x _ => hasDerivAt_phase τ x) (by fun_prop) (Or.inr (antitoneOn_phase' τ _))
    (fun x hx => by
      have hx' : Real.exp x ≤ τ / (4 * π) := by
        rw [← Real.exp_log (by positivity : 0 < τ / (4 * π))]
        exact Real.exp_le_exp.mpr (hx.2.trans hb)
      have hπ := Real.pi_pos
      have : 2 * π * Real.exp x ≤ τ / 2 := by
        calc 2 * π * Real.exp x ≤ 2 * π * (τ / (4 * π)) := by gcongr
          _ = τ / 2 := by field_simp; ring
      rw [abs_of_pos (by linarith)]
      linarith)
  calc _ ≤ 2 / (τ / 2) := h
    _ = 2 * 2 / τ := div_div_eq_mul_div 2 τ 2
    _ ≤ 6 / τ := div_le_div_of_nonneg_right (by norm_num) hτ.le

-- Where `e^x ≥ τ / (4π)`, the second derivative of the phase is at least `τ / 2` in modulus.
private theorem norm_integral_le_of_log_le {τ a b : ℝ} (hτ : 0 < τ) (hab : a ≤ b)
    (ha : Real.log (τ / (4 * π)) ≤ a) :
    ‖∫ x in a..b, cexp (((τ * x - 2 * π * Real.exp x : ℝ) : ℂ) * I)‖ ≤ 8 / Real.sqrt (τ / 2) := by
  refine (norm_integral_exp_le_of_second_deriv hab (half_pos hτ)
    (φ := fun x => τ * x - 2 * π * Real.exp x) (φ' := fun x => τ - 2 * π * Real.exp x)
    (φ'' := fun x => -(2 * π * Real.exp x))
    (fun x _ => hasDerivAt_phase τ x) (fun x _ => hasDerivAt_phase' τ x) (by fun_prop)
    (fun x hx => ?_)).trans (div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _))
  have hx' : τ / (4 * π) ≤ Real.exp x := by
    rw [← Real.exp_log (by positivity : 0 < τ / (4 * π))]
    exact Real.exp_le_exp.mpr (ha.trans hx.1)
  have hπ := Real.pi_pos
  rw [abs_neg, abs_of_pos (by positivity)]
  calc τ / 2 = 2 * π * (τ / (4 * π)) := by field_simp; ring
    _ ≤ 2 * π * Real.exp x := by gcongr

private theorem eight_div_sqrt_le {τ : ℝ} (hτ : 0 < τ) :
    8 / Real.sqrt (τ / 2) ≤ 12 / Real.sqrt τ := by
  have hs : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  rw [Real.sqrt_div' τ (by norm_num : (0 : ℝ) ≤ 2), div_div_eq_mul_div,
    div_le_div_iff_of_pos_right hs]
  have h2 : Real.sqrt 2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  linarith

private theorem inv_le_inv_sqrt {τ : ℝ} (hτ : 1 ≤ τ) : 1 / τ ≤ 1 / Real.sqrt τ := by
  have hs : 0 < Real.sqrt τ := Real.sqrt_pos.mpr (by linarith)
  apply one_div_le_one_div_of_le hs
  calc Real.sqrt τ ≤ Real.sqrt τ * Real.sqrt τ :=
        le_mul_of_one_le_right hs.le (Real.one_le_sqrt.mpr hτ)
    _ = τ := Real.mul_self_sqrt (by linarith)

-- The case `c = 1`, `τ ≥ 1`.
private theorem norm_integral_le_of_one_le {τ a b : ℝ} (hτ : 1 ≤ τ) (hab : a ≤ b) :
    ‖∫ x in a..b, cexp (((τ * x - 2 * π * Real.exp x : ℝ) : ℂ) * I)‖ ≤ 18 / Real.sqrt τ := by
  have hτ0 : 0 < τ := by linarith
  have h6 : 6 / τ ≤ 6 / Real.sqrt τ := by
    have := inv_le_inv_sqrt hτ
    rw [div_eq_mul_one_div 6 τ, div_eq_mul_one_div 6 (Real.sqrt τ)]
    gcongr
  have h12 := eight_div_sqrt_le hτ0
  have hs : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ0
  set x₁ := Real.log (τ / (4 * π))
  rcases le_or_gt b x₁ with hb | hb
  · refine (norm_integral_le_of_le_log hτ0 hab hb).trans (h6.trans ?_)
    gcongr
    norm_num
  rcases le_or_gt x₁ a with ha | ha
  · refine (norm_integral_le_of_log_le hτ0 hab ha).trans (h12.trans ?_)
    gcongr
    norm_num
  have hI : ∀ a' b' : ℝ, IntervalIntegrable
      (fun x => cexp (((τ * x - 2 * π * Real.exp x : ℝ) : ℂ) * I)) volume a' b' :=
    fun a' b' => (by fun_prop : Continuous fun x : ℝ =>
      cexp (((τ * x - 2 * π * Real.exp x : ℝ) : ℂ) * I)).intervalIntegrable a' b'
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (hI a x₁) (hI x₁ b)
  rw [← hsplit]
  refine (norm_add_le _ _).trans ?_
  have e1 := norm_integral_le_of_le_log hτ0 ha.le le_rfl
  have e2 := norm_integral_le_of_log_le hτ0 hb.le le_rfl
  calc _ ≤ 6 / Real.sqrt τ + 12 / Real.sqrt τ := add_le_add (e1.trans h6) (e2.trans h12)
    _ = 18 / Real.sqrt τ := by ring

-- The case `c = 1`, `τ ≤ -1`: the derivative of the phase is at most `τ`.
private theorem norm_integral_le_of_le_neg_one {τ a b : ℝ} (hτ : τ ≤ -1) (hab : a ≤ b) :
    ‖∫ x in a..b, cexp (((τ * x - 2 * π * Real.exp x : ℝ) : ℂ) * I)‖ ≤ 18 / Real.sqrt |τ| := by
  have habs : 1 ≤ |τ| := by rw [abs_of_neg (by linarith)]; linarith
  have h0 : 0 < |τ| := by linarith
  have h := norm_integral_exp_le_of_deriv_monotone hab h0
    (φ := fun x => τ * x - 2 * π * Real.exp x) (φ' := fun x => τ - 2 * π * Real.exp x)
    (fun x _ => hasDerivAt_phase τ x) (by fun_prop) (Or.inr (antitoneOn_phase' τ _))
    (fun x _ => by
      have := Real.exp_pos x
      have := Real.pi_pos
      rw [abs_of_neg (show τ - 2 * π * Real.exp x < 0 by nlinarith),
        abs_of_neg (show τ < 0 by linarith)]
      nlinarith)
  refine h.trans ?_
  have := inv_le_inv_sqrt habs
  rw [div_eq_mul_one_div 2 |τ|, div_eq_mul_one_div 18 (Real.sqrt |τ|)]
  gcongr
  norm_num

private theorem norm_integral_le_one {τ a b : ℝ} (hτ : 1 ≤ |τ|) (hab : a ≤ b) :
    ‖∫ x in a..b, cexp (((τ * x - 2 * π * Real.exp x : ℝ) : ℂ) * I)‖ ≤ 18 / Real.sqrt |τ| := by
  rcases le_or_gt 0 τ with h | h
  · rw [abs_of_nonneg h] at hτ ⊢
    exact norm_integral_le_of_one_le hτ hab
  · rw [abs_of_neg h] at hτ
    exact norm_integral_le_of_le_neg_one (by linarith) hab

/-- **An oscillatory integral in logarithmic coordinates.** For $c = \pm 1$, real $\tau$ with
$|\tau| \ge 1$ and $a \le b$,
$$\Bigl|\int_a^b e^{i(\tau x - 2\pi c e^x)}\, dx\Bigr| \le \frac{18}{\sqrt{|\tau|}}.$$ -/
public theorem norm_integral_exp_phase_le {τ c a b : ℝ} (hc : c = 1 ∨ c = -1) (hτ : 1 ≤ |τ|)
    (hab : a ≤ b) :
    ‖∫ x in a..b, cexp (((τ * x - 2 * π * c * Real.exp x : ℝ) : ℂ) * I)‖ ≤
      18 / Real.sqrt |τ| := by
  rcases hc with rfl | rfl
  · simpa using norm_integral_le_one hτ hab
  · have hτ' : 1 ≤ |-τ| := by rwa [abs_neg]
    have h := norm_integral_le_one hτ' hab
    rw [abs_neg] at h
    refine le_of_eq_of_le ?_ h
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
      ← RCLike.norm_conj, ← integral_conj]
    congr 2
    funext x
    rw [← exp_conj]
    congr 1
    simp only [map_mul, conj_ofReal, conj_I]
    push_cast
    ring

end MathlibExt.NumberTheory.DirichletPolynomial.LargeValues
