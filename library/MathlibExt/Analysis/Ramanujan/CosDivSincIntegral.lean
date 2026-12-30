/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import MathlibExt.Analysis.Ramanujan.SinSinc
public import MathlibExt.Analysis.SpecialFunctions.ArcsinTaylorSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Log
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The integral of θ cot θ and the integrated arcsine series

For $0 \le x \le \pi/2$, the integral of $\theta \cot \theta$ over $[0, x]$ equals the integrated
arcsine series at $\sin x$. At $x = \pi/2$, comparing with the integral of $\log \sin \theta$ over
$[0, \pi/2]$ gives the value $\frac{\pi}{2} \log 2$ of that series at $1$.
-/

@[expose] public section

namespace MathlibExt.Analysis.Ramanujan.CosDivSincIntegral

open MathlibExt.Analysis.Ramanujan.SinSinc
open MathlibExt.Analysis.SpecialFunctions.ArcsinTaylorSeries

private lemma continuousOn_arcsinIntegralSeries_sin (s : Set ℝ) :
    ContinuousOn (fun y : ℝ => arcsinIntegralSeries (Real.sin y)) s :=
  continuousOn_arcsinIntegralSeries.comp Real.continuous_sin.continuousOn
    (fun y _ => Real.sin_mem_Icc y)

private lemma hasDerivAt_arcsinIntegralSeries_sin {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    HasDerivAt (fun y : ℝ => arcsinIntegralSeries (Real.sin y)) (cosDivSinc θ) θ := by
  have hnorm := norm_lt_one_and_ne_zero_of_mem_Ioo hθ
  have hcomp := (hasDerivAt_arcsinIntegralSeries hnorm.1 hnorm.2.2.1).comp θ
    (Real.hasDerivAt_sin θ)
  rw [Real.arcsin_sin (by linarith [hθ.1, Real.pi_pos]) hθ.2.le] at hcomp
  rw [cosDivSinc_eq_mul_div hθ]
  exact hcomp.congr_deriv (by ring)

/-- **Integral of $\theta \cot \theta$ as an integrated arcsine series.** Let $x$ be a real number
with $0 \le x \le \pi/2$, and let $g(\theta) = \theta \cot \theta$ for $0 < \theta \le \pi/2$ and
$g(0) = 1$. Then
$$\int_0^x g(\theta)\, d\theta = \sum_{n=0}^{\infty} \binom{2n}{n}
\frac{\sin^{2n+1} x}{4^n (2n+1)^2}.$$ -/
theorem integral_cosDivSinc_eq_arcsinIntegralSeries_sin {x : ℝ} (hx0 : 0 ≤ x)
    (hx : x ≤ Real.pi / 2) :
    (∫ θ in (0 : ℝ)..x, cosDivSinc θ) = arcsinIntegralSeries (Real.sin x) := by
  have hint : IntervalIntegrable cosDivSinc MeasureTheory.volume 0 x :=
    (continuousOn_cosDivSinc.mono (Set.Icc_subset_Icc le_rfl hx)).intervalIntegrable_of_Icc hx0
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx0
    (continuousOn_arcsinIntegralSeries_sin _)
    (fun θ hθ => hasDerivAt_arcsinIntegralSeries_sin ⟨hθ.1, hθ.2.trans_le hx⟩) hint
  rwa [Real.sin_zero, arcsinIntegralSeries_zero, sub_zero] at hFTC

/-- **The integrated arcsine series at one.**
$$\sum_{n=0}^{\infty} \binom{2n}{n} \frac{1}{4^n (2n+1)^2} = \frac{\pi}{2} \log 2.$$ -/
theorem arcsinIntegralSeries_one : arcsinIntegralSeries 1 = Real.pi / 2 * Real.log 2 := by
  have hle : (0 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hderiv : ∀ u ∈ Set.Ioo 0 (Real.pi / 2), HasDerivAt
      (fun u : ℝ => arcsinIntegralSeries (Real.sin u) - mulLogSin u)
      (-Real.log (Real.sin u)) u := fun u hu =>
    ((hasDerivAt_arcsinIntegralSeries_sin hu).sub (hasDerivAt_mulLogSin hu)).congr_deriv
      (by ring)
  have hlog_int : IntervalIntegrable (fun u : ℝ => Real.log (Real.sin u))
      MeasureTheory.volume 0 (Real.pi / 2) := intervalIntegrable_log_sin
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle
    ((continuousOn_arcsinIntegralSeries_sin _).sub continuousOn_mulLogSin) hderiv hlog_int.neg
  rw [intervalIntegral.integral_neg, integral_log_sin_zero_pi_div_two] at hFTC
  simp only [Pi.sub_apply, mulLogSin, Real.sin_pi_div_two, Real.sin_zero, Real.log_one, mul_zero,
    zero_mul, arcsinIntegralSeries_zero, sub_zero] at hFTC
  linarith

end MathlibExt.Analysis.Ramanujan.CosDivSincIntegral
