/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.EarthScience.Theis.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import MathlibExt.Analysis.SpecialFunctions.ExponentialIntegral.E1.EulerConstantNormalization
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Theis well function and its logarithmic approximation

The exact correction to the logarithmic well function lies strictly between zero and `u`.

## i. Overview

For a positive similarity variable `u`, the Theis well function is the exponential
integral on the positive real axis. Removing `-γ - log u` leaves the entire function
`Ein`. Its derivative on the positive axis lies strictly between zero and one.
The mean value theorem gives a strict bound on the correction. Here `γ` is exact.
Rounding it in a numerical approximation introduces a separate error.

## ii. Key results

- `wellFunction_log_error` bounds the signed error for every positive argument.
- `wellFunction_expansion` gives the convergent series and the small-argument bound.

## iii. Table of contents

- A. The regular part of the well function
- B. Error in the logarithmic approximation
- C. The convergent Theis expansion

## iv. References

- [C. V. Theis, *The relation between the lowering of the piezometric surface and the
  rate and duration of discharge of a well using ground-water storage*
  (USGS 1952 reprint, p. 3, (3)–(4))][theis1935relation].
- [H. H. Cooper and C. E. Jacob, *A generalized graphical method for evaluating formation
  constants and summarizing well-field history* (p. 527, (1)–(2))][cooper1946generalized].
-/

namespace PhyslibExt.EarthScience.Theis

open MeasureTheory

/-! ## A. The regular part of the well function -/

private lemma correction_eq_ein {u : ℝ} (hu : 0 < u) :
    ((wellFunction u - (-Real.eulerMascheroniConstant - Real.log u) : ℝ) : ℂ) =
      Complex.ein u := by
  have h := Complex.principalE1Raw_eq_expIntegralTail hu
  rw [Complex.principalExponentialIntegralE1Raw, ← Complex.ofReal_log hu.le,
    integral_complex_ofReal] at h
  unfold wellFunction
  rw [Complex.ofReal_sub, Complex.ofReal_sub, Complex.ofReal_neg, ← h]
  ring

-- Domination by the exponential series also gives absolute convergence.
private lemma summable_einTerm (u : ℝ) :
    Summable (fun k : ℕ => Complex.einTerm k u) := by
  refine Summable.of_norm_bounded ((summable_nat_add_iff 1).mpr
    (Real.summable_pow_div_factorial |u|)) ?_
  intro k
  rw [Complex.einTerm, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    norm_pow, Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_natCast,
    Complex.norm_natCast]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (le_mul_of_one_le_left (by positivity) (by simp))

/-! ## B. Error in the logarithmic approximation -/

/-- For `u > 0` the logarithmic approximation with the exact Euler–Mascheroni constant
underestimates the Theis well function by less than `u`.

Source: [H. H. Cooper and C. E. Jacob, *A generalized graphical method for evaluating
formation constants and summarizing well-field history* (p. 527, (1)–(2))][cooper1946generalized].
The reference motivates the truncation. The strict error bound is proved here. -/
public lemma wellFunction_log_error {u : ℝ} (hu : 0 < u) :
    0 < wellFunction u - (-Real.eulerMascheroniConstant - Real.log u) ∧
      wellFunction u - (-Real.eulerMascheroniConstant - Real.log u) < u := by
  have hc := Complex.continuous_re.comp
    (Complex.differentiable_ein.continuous.comp Complex.continuous_ofReal)
  obtain ⟨v, hv, h⟩ := exists_hasDerivAt_eq_slope
    (fun x : ℝ => (Complex.ein x).re) (fun x : ℝ => (deriv Complex.ein (x : ℂ)).re) hu
    hc.continuousOn (fun x _ => (Complex.differentiable_ein (x : ℂ)).hasDerivAt.real_of_complex)
  have hzero : Complex.ein 0 = 0 := by simp [Complex.ein, Complex.einTerm]
  rw [Complex.ofReal_zero, hzero, Complex.zero_re, sub_zero, sub_zero,
    ← correction_eq_ein hu, Complex.ofReal_re] at h
  have he := congrArg Complex.re (Complex.mul_deriv_ein (v : ℂ))
  rw [Complex.re_ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.sub_re,
    Complex.one_re, Complex.ofReal_re] at he
  have hpos : 0 < (deriv Complex.ein (v : ℂ)).re := by
    apply pos_of_mul_pos_right _ hv.1.le
    rw [he]
    exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hv.1))
  have hlt : (deriv Complex.ein (v : ℂ)).re < 1 := by
    apply (mul_lt_mul_iff_right₀ hv.1).mp
    rw [he, mul_one]
    linarith [Real.add_one_lt_exp (neg_ne_zero.mpr hv.1.ne')]
  rw [← (eq_div_iff hu.ne').mp h]
  exact ⟨mul_pos hpos hu, mul_lt_of_lt_one_left hu hlt⟩

/-! ## C. The convergent Theis expansion -/

/-- For every $u > 0$ the series $\sum_{k=1}^\infty (-u)^k/(k\,k!)$ converges to
$-\gamma-\log u-W(u)$. There is a constant $C$ such that on $0 < u \le 1$ the
logarithmic approximation to $W(u)$ has absolute error at most $C u$. The proof uses
`wellFunction_log_error` to take $C = 1$.

Sources:
- [C. V. Theis, *The relation between the lowering of the piezometric surface and the rate
  and duration of discharge of a well using ground-water storage*
  (USGS 1952 reprint, p. 3, (3)–(4))][theis1935relation].
- [H. H. Cooper and C. E. Jacob, *A generalized graphical method for evaluating formation
  constants and summarizing well-field history* (p. 527, (1)–(2))][cooper1946generalized].
The bound with the exact Euler–Mascheroni constant is derived here. -/
public theorem wellFunction_expansion :
    (∀ u : ℝ, 0 < u →
      HasSum (fun k : ℕ => (-u) ^ (k + 1) / ((k + 1 : ℝ) * ((k + 1).factorial : ℝ)))
        (-Real.eulerMascheroniConstant - Real.log u - wellFunction u)) ∧
    (∃ C : ℝ, ∀ u : ℝ, 0 < u → u ≤ 1 →
      |wellFunction u - (-Real.eulerMascheroniConstant - Real.log u)| ≤ C * u) := by
  constructor
  · intro u hu
    apply Complex.hasSum_ofReal.mp
    rw [show -Real.eulerMascheroniConstant - Real.log u - wellFunction u =
      -(wellFunction u - (-Real.eulerMascheroniConstant - Real.log u)) by ring,
      Complex.ofReal_neg, correction_eq_ein hu]
    refine (summable_einTerm u).hasSum.neg.congr_fun fun k => ?_
    simp only [Complex.einTerm, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_neg,
      Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one,
      Nat.cast_add, Nat.cast_one]
    rw [neg_pow (u : ℂ) (k + 1), pow_succ (-1 : ℂ)]
    ring
  · refine ⟨1, fun u hu _ => ?_⟩
    obtain ⟨hpos, hlt⟩ := wellFunction_log_error hu
    rw [abs_of_pos hpos, one_mul]
    exact hlt.le

end PhyslibExt.EarthScience.Theis
