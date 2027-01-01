/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ShiftedZetaMoments.SmoothedSeries
public import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Antiderivatives for the smoothed inequality

The logarithm of the norm of a complex differentiable function has horizontal derivative equal
to the real part of its logarithmic derivative at nonzeros. For a finite smoothed von Mangoldt
sum, dividing its coefficients by `log n` gives an antiderivative with the opposite sign.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.ShiftedZetaMoments

open Complex ArithmeticFunction

/-- At a nonzero value of a complex differentiable function on the horizontal line through
`z`, the derivative of `log ‖f(x + z)‖` with respect to `x` equals the real part of the
complex logarithmic derivative. The logarithm is taken locally after dividing by `f(x + z)`. -/
theorem horizontal_log_norm {f : ℂ → ℂ} {x : ℝ} {z : ℂ} (hf : DifferentiableAt ℂ f (x + z))
    (hn : f (x + z) ≠ 0) :
    HasDerivAt (fun t : ℝ => Real.log ‖f (t + z)‖) (logDeriv f (x + z)).re x := by
  have hg := hf.hasDerivAt.comp (x : ℂ) ((hasDerivAt_id' (x : ℂ)).add_const z)
  have hc := (hg.div_const (f (x + z))).clog (by simp [hn])
  have hd := (hc.real_of_complex).add_const (Real.log ‖f (x + z)‖)
  simp only [Function.comp_apply, div_self hn, div_one, mul_one, log_re] at hd
  apply hd.congr_of_eventuallyEq
  have hu : ContinuousAt (fun t : ℝ => f (t + z)) x := hg.comp_ofReal.continuousAt
  filter_upwards [hu.eventually_ne hn] with t ht
  rw [norm_div, Real.log_div (norm_ne_zero_iff.mpr ht) (norm_ne_zero_iff.mpr hn), sub_add_cancel]

/-- Differentiating `smoothedSum` in the complex variable negates the sum and multiplies
its coefficients by `log n`, by `LSeries.hasDerivAt_term`. -/
theorem hasDerivAt_smoothedSum (a : ℕ → ℂ) (l : ℝ) (s : ℂ) :
    HasDerivAt (fun z => smoothedSum a z l) (-smoothedSum (LSeries.logMul a) s l) s := by
  unfold smoothedSum
  rw [← Finset.sum_neg_distrib]
  refine HasDerivAt.fun_sum fun n _ => ?_
  simpa only [neg_mul] using
    (LSeries.hasDerivAt_term a n s).mul_const ((l - Real.log n : ℝ) : ℂ)

/-- Coefficients `Λ(n) / log n` of the logarithm of zeta, zero at `0` and `1`. -/
noncomputable def logCoeff (n : ℕ) : ℂ := ((vonMangoldt n / Real.log n : ℝ) : ℂ)

/-- Multiplication of `logCoeff` by the complex logarithm recovers the von Mangoldt function,
including at zero and one. -/
theorem logMul_logCoeff : LSeries.logMul logCoeff = fun n => (vonMangoldt n : ℂ) := by
  funext n
  obtain hn | hn := le_or_gt n 1
  · interval_cases n <;> simp [logCoeff, LSeries.logMul]
  have hl := Real.log_pos (show 1 < (n : ℝ) by exact_mod_cast hn)
  unfold LSeries.logMul logCoeff
  rw [← ofReal_natCast, ← ofReal_log (Nat.cast_nonneg n), ← ofReal_mul,
    mul_div_cancel₀ _ hl.ne']

/-- The coefficients of the logarithm of zeta have norm at most one, by
`ArithmeticFunction.vonMangoldt_le_log` and nonnegativity of the von Mangoldt function. -/
theorem norm_logCoeff_le (n : ℕ) : ‖logCoeff n‖ ≤ 1 := by
  have h := vonMangoldt_le_log (n := n)
  have hn := vonMangoldt_nonneg (n := n)
  rw [logCoeff, norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hn (hn.trans h))]
  exact div_le_one_of_le₀ h (hn.trans h)

/-- For `l ≥ 0` and real part at least two, the smoothed sum with coefficients `Λ(n)/log n`
has norm at most `l` times the absolute L-series of the constant sequence one at two. -/
theorem norm_log_sum_le {l : ℝ} {s : ℂ} (hl : 0 ≤ l) (hs : 2 ≤ s.re) :
    ‖smoothedSum logCoeff s l‖ ≤ l * ∑' n, ‖LSeries.term 1 2 n‖ := by
  have hsum : LSeriesSummable 1 2 := LSeriesSummable_one_iff.mpr (by norm_num)
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((summable_norm_iff.mpr hsum).sum_le_tsum (Finset.Icc 1 ⌊Real.exp l⌋₊)
      (fun _ _ => norm_nonneg _)) hl)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun n hn => ?_
  obtain ⟨hn1, hn'⟩ := Finset.mem_Icc.mp hn
  have hp : 1 ≤ (n : ℝ) := by exact_mod_cast hn1
  have hx := (Real.log_le_iff_le_exp (zero_lt_one.trans_le hp)).mpr
    ((Nat.le_floor_iff (Real.exp_pos l).le).mp hn')
  rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hx), mul_comm]
  refine mul_le_mul (sub_le_self _ (Real.log_nonneg hp)) ?_ (norm_nonneg _) hl
  refine (LSeries.norm_term_le s ?_).trans
    (LSeries.norm_term_le_of_re_le_re 1 (by simpa using hs) n)
  simpa using norm_logCoeff_le n

end MathlibExt.NumberTheory.ShiftedZetaMoments
