/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.GaussianCdf
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Probability.Distributions.Gaussian.Real
import MathlibExt.Probability.Distributions.CochranIndependence

/-!
# The Gaussian error function and Gaussian interval probabilities

The Gauss error function `erf x = (2 / √π) ∫₀ˣ e^{-t²} dt` is the standard normal cdf `Φ` in
another scale: `erf x = 2 Φ(√2 x) - 1`. Hence `erf 0 = 0`, `erf (-x) = -erf x`,
`erf x → 1` as `x → ∞`, `erf` is strictly increasing and `-1 ≤ erf x ≤ 1`; in particular
`0 ≤ erf x` for `x ≥ 0` and `0 < erf x` for `x > 0`.

For a Gaussian law `N(μ, v)` with variance `v ≠ 0`:

* the interval `[μ - δ, μ + δ]` has probability `erf (δ / √(2v))` for every `δ ≥ 0`;
* the half-lines `(-∞, μ + δ]` and `[μ - δ, ∞)` have probability `(1 + erf (δ / √(2v))) / 2`
  for every real `δ`;
* for `n ≥ 1`, the mean of an i.i.d. `N(μ, v)` sample of size `n` lies in `[μ - δ, μ + δ]` with
  probability `erf (δ √n / √(2v))` for every `δ ≥ 0`, and in each of the two half-lines with
  probability `(1 + erf (δ √n / √(2v))) / 2` for every real `δ`;
* for every real `m`, the expected positive part of `X - m` for `X ~ N(μ, v)` is
  `√(v / (2π)) e^{-(μ - m)² / (2v)} + (μ - m) (1 + erf ((μ - m) / √(2v))) / 2`.

## Main results

* `erf`, `hasDerivAt_erf`, `erf_eq_two_mul_cdf_sub_one`, `cdf_gaussianReal_std_eq_erf`,
  `erf_zero`, `erf_neg`, `tendsto_erf_atTop`.
* `strictMono_erf`, `erf_mem_Icc`, `erf_le_one`, `erf_nonneg_of_nonneg`, `erf_pos_of_pos`.
* `gaussianReal_real_Icc_eq_erf`, `gaussianReal_real_Iic_eq_erf`, `gaussianReal_real_Ici_eq_erf`.
* `pi_gaussianReal_real_sampleMean_mem_Icc`, `pi_gaussianReal_real_sampleMean_le`,
  `pi_gaussianReal_real_le_sampleMean`.
* `integral_Ioi_sub_mul_exp_neg_sq_div`, `integral_max_sub_gaussianReal`.

## References

* M. C. Wendl and R. K. Wilson, *Statistical aspects of discerning indel-type structural
  variation via DNA sequence alignment*, BMC Genomics 10 (2009), 359.
-/

@[expose] public section

open MeasureTheory Filter Topology Set Real
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-- **Gauss error function.** For a real `x`, `erf x = (2 / √π) ∫₀ˣ e^{-t²} dt`, with the
oriented interval integral, so that `erf x = -(2 / √π) ∫ₓ⁰ e^{-t²} dt` for `x < 0`.

Source: M. C. Wendl and R. K. Wilson, *Statistical aspects of discerning indel-type structural
variation via DNA sequence alignment*, BMC Genomics 10 (2009), 359, Theorem 1 and Table 1 (erf,
the Gaussian error function). -/
noncomputable def erf (x : ℝ) : ℝ :=
  2 / √π * ∫ t in (0 : ℝ)..x, rexp (-t ^ 2)

/-- **Derivative of the error function.** For every real $x$, the error function
$\operatorname{erf}(x) = \frac{2}{\sqrt\pi}\int_0^x e^{-t^2}\,dt$ is differentiable at $x$, with
derivative $\frac{2}{\sqrt\pi} e^{-x^2}$.

This is the fundamental theorem of calculus, `intervalIntegral.integral_hasDerivAt_right`,
specialized to the continuous integrand $e^{-t^2}$.

Source: derived here. -/
theorem hasDerivAt_erf (x : ℝ) : HasDerivAt erf (2 / √π * rexp (-x ^ 2)) x := by
  have hc : Continuous fun t : ℝ => rexp (-t ^ 2) := by fun_prop
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_mul (2 / √π)

private theorem two_mul_gaussianPDFReal_sqrt_two_mul (x : ℝ) :
    2 * (gaussianPDFReal 0 1 (√2 * x) * √2) = 2 / √π * rexp (-x ^ 2) := by
  have h2 : -(√2 * x - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ)) = -x ^ 2 := by
    rw [sub_zero, mul_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), NNReal.coe_one]
    ring
  have hπ : √(2 * π * ((1 : ℝ≥0) : ℝ)) = √2 * √π := by
    rw [NNReal.coe_one, mul_one, sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  rw [gaussianPDFReal, h2, hπ]
  have hs2 : √2 ≠ 0 := by positivity
  have hsπ : √π ≠ 0 := by positivity
  field_simp

/-- **Error function as a rescaled normal cdf.** For every real `x`,
`erf x = 2 Φ(√2 x) - 1`, where `Φ` is the cdf of the standard normal law `N(0, 1)`.

Source: M. C. Wendl and R. K. Wilson, *Statistical aspects of discerning indel-type structural
variation via DNA sequence alignment*, BMC Genomics 10 (2009), 359, Methods, Proof of Theorem 1
(the change of variables `x = (l' - λ) / (√2 σ_S)`). -/
theorem erf_eq_two_mul_cdf_sub_one (x : ℝ) :
    erf x = 2 * cdf (gaussianReal 0 1) (√2 * x) - 1 := by
  set g : ℝ → ℝ := fun y => erf y - (2 * cdf (gaussianReal 0 1) (√2 * y) - 1) with hg
  have hd : ∀ y, HasDerivAt g 0 y := by
    intro y
    have h2 : HasDerivAt (fun y => cdf (gaussianReal 0 1) (√2 * y))
        (gaussianPDFReal 0 1 (√2 * y) * √2) y := by
      have h := (hasDerivAt_stdNormal_cdf (√2 * y)).comp y ((hasDerivAt_id y).const_mul √2)
      rw [mul_one] at h
      exact h
    have h3 := (hasDerivAt_erf y).sub ((h2.const_mul 2).sub_const 1)
    convert h3 using 1
    rw [two_mul_gaussianPDFReal_sqrt_two_mul]
    ring
  have hconst := is_const_of_deriv_eq_zero (fun y => (hd y).differentiableAt)
    (fun y => (hd y).deriv)
  have h0 : g 0 = 0 := by
    simp only [hg, erf, intervalIntegral.integral_same, mul_zero, cdf_gaussianReal_zero]
    norm_num
  have hx := hconst x 0
  rw [h0] at hx
  simp only [hg] at hx
  linarith

/-- **Standard normal cdf in terms of the error function.** For every real `y`,
`Φ(y) = (1 + erf (y / √2)) / 2`, where `Φ` is the cdf of `N(0, 1)`.

Source: M. C. Wendl and R. K. Wilson, *Statistical aspects of discerning indel-type structural
variation via DNA sequence alignment*, BMC Genomics 10 (2009), 359, Methods, Proof of Theorem 1. -/
theorem cdf_gaussianReal_std_eq_erf (y : ℝ) :
    cdf (gaussianReal 0 1) y = (1 + erf (y / √2)) / 2 := by
  have h : √2 * (y / √2) = y := by
    have hs2 : √2 ≠ 0 := by positivity
    field_simp
  rw [erf_eq_two_mul_cdf_sub_one, h]
  ring

/-- **Error function at zero.** `erf 0 = 0`.

Source: M. C. Wendl and R. K. Wilson, *Statistical aspects of discerning indel-type structural
variation via DNA sequence alignment*, BMC Genomics 10 (2009), 359, Methods, Proof of Theorem 1
(the identity `erf (-x) = -erf (x)`, at `x = 0`). -/
theorem erf_zero : erf 0 = 0 := by
  simp [erf]

/-- **The error function is odd.** For every real `x`, `erf (-x) = -erf x`.

Source: M. C. Wendl and R. K. Wilson, *Statistical aspects of discerning indel-type structural
variation via DNA sequence alignment*, BMC Genomics 10 (2009), 359, Methods, Proof of Theorem 1
(the identity `erf (-x) = -erf (x)`). -/
theorem erf_neg (x : ℝ) : erf (-x) = -erf x := by
  rw [erf_eq_two_mul_cdf_sub_one, erf_eq_two_mul_cdf_sub_one, mul_neg, cdf_gaussianReal_neg]
  ring

/-- **Limit of the error function at infinity.** `erf x → 1` as `x → ∞`.

Source: M. C. Wendl and R. K. Wilson, *Statistical aspects of discerning indel-type structural
variation via DNA sequence alignment*, BMC Genomics 10 (2009), 359, Methods, Proof of Theorem 1
(the identity `erf (∞) = 1`). -/
theorem tendsto_erf_atTop : Tendsto erf atTop (𝓝 1) := by
  have h : Tendsto (fun x : ℝ => √2 * x) atTop atTop :=
    tendsto_id.const_mul_atTop (by positivity)
  have h2 := (((tendsto_cdf_atTop (gaussianReal 0 1)).comp h).const_mul 2).sub_const 1
  rw [show (2 : ℝ) * 1 - 1 = 1 by norm_num] at h2
  refine h2.congr fun x => ?_
  simp only [Function.comp_apply]
  exact (erf_eq_two_mul_cdf_sub_one x).symm

/-- **The error function is strictly increasing.** For real numbers `x < y`, `erf x < erf y`.

Source: M. C. Wendl and R. K. Wilson, *Statistical aspects of discerning indel-type structural
variation via DNA sequence alignment*, BMC Genomics 10 (2009), 359, Methods, Proof of Theorem 1
(the change of variables `x = (l' - λ) / (√2 σ_S)`, which writes `erf` through the normal cdf). -/
theorem strictMono_erf : StrictMono erf := by
  intro x y hxy
  rw [erf_eq_two_mul_cdf_sub_one, erf_eq_two_mul_cdf_sub_one]
  have h := strictMono_cdf_gaussianReal 0 (v := 1) one_ne_zero
    (mul_lt_mul_of_pos_left hxy (by positivity : (0 : ℝ) < √2))
  linarith

/-- **Range of the error function.** For every real `x`, `-1 ≤ erf x ≤ 1`.

Source: M. C. Wendl and R. K. Wilson, *Statistical aspects of discerning indel-type structural
variation via DNA sequence alignment*, BMC Genomics 10 (2009), 359, Methods, Proof of Theorem 1
(the change of variables `x = (l' - λ) / (√2 σ_S)`, which writes `erf` through the normal cdf). -/
theorem erf_mem_Icc (x : ℝ) : erf x ∈ Icc (-1) 1 := by
  rw [erf_eq_two_mul_cdf_sub_one]
  have h0 := cdf_nonneg (gaussianReal 0 1) (√2 * x)
  have h1 := cdf_le_one (gaussianReal 0 1) (√2 * x)
  constructor <;> linarith

/-- **Upper bound of the error function.** For every real `x`, `erf x ≤ 1`.

Source: M. C. Wendl and R. K. Wilson, *Statistical aspects of discerning indel-type structural
variation via DNA sequence alignment*, BMC Genomics 10 (2009), 359, Methods, Proof of Theorem 1
(the change of variables `x = (l' - λ) / (√2 σ_S)`, which writes `erf` through the normal cdf). -/
theorem erf_le_one (x : ℝ) : erf x ≤ 1 :=
  (erf_mem_Icc x).2

/-- **Nonnegativity of the error function.** For every real `x ≥ 0`, `0 ≤ erf x`.

Source: M. C. Wendl and R. K. Wilson, *Statistical aspects of discerning indel-type structural
variation via DNA sequence alignment*, BMC Genomics 10 (2009), 359, Methods, Proof of Theorem 1
(the change of variables `x = (l' - λ) / (√2 σ_S)`, which writes `erf` through the normal cdf). -/
theorem erf_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ erf x := by
  simpa only [erf_zero] using strictMono_erf.monotone hx

/-- **Positivity of the error function.** For every real `x > 0`, `0 < erf x`.

Source: M. C. Wendl and R. K. Wilson, *Statistical aspects of discerning indel-type structural
variation via DNA sequence alignment*, BMC Genomics 10 (2009), 359, Methods, Proof of Theorem 1
(the change of variables `x = (l' - λ) / (√2 σ_S)`, which writes `erf` through the normal cdf). -/
theorem erf_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < erf x := by
  simpa only [erf_zero] using strictMono_erf hx

private theorem cdf_gaussianReal_add (μ δ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    cdf (gaussianReal μ v) (μ + δ) = (1 + erf (δ / √(2 * (v : ℝ)))) / 2 := by
  rw [cdf_gaussianReal_eq_std μ _ hv, cdf_gaussianReal_std_eq_erf, add_sub_cancel_left]
  congr 3
  rw [sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), div_div, mul_comm]

/-- **Gaussian lower half-line probability.** Let `μ` and `δ` be real numbers and `v ≠ 0` a
variance. The Gaussian law `N(μ, v)` gives the half-line `(-∞, μ + δ]` the probability
`(1 + erf (δ / √(2v))) / 2`.

Source: M. C. Wendl and R. K. Wilson, *Statistical aspects of discerning indel-type structural
variation via DNA sequence alignment*, BMC Genomics 10 (2009), 359, Methods, Proof of Theorem 1
(the case `a' → -∞`). -/
theorem gaussianReal_real_Iic_eq_erf (μ δ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    (gaussianReal μ v).real (Iic (μ + δ)) = (1 + erf (δ / √(2 * (v : ℝ)))) / 2 := by
  rw [← cdf_eq_real, cdf_gaussianReal_add μ δ hv]

/-- **Gaussian upper half-line probability.** Let `μ` and `δ` be real numbers and `v ≠ 0` a
variance. The Gaussian law `N(μ, v)` gives the half-line `[μ - δ, ∞)` the probability
`(1 + erf (δ / √(2v))) / 2`.

Source: M. C. Wendl and R. K. Wilson, *Statistical aspects of discerning indel-type structural
variation via DNA sequence alignment*, BMC Genomics 10 (2009), 359, Methods, Proof of Theorem 1
(the case `b' → ∞`). -/
theorem gaussianReal_real_Ici_eq_erf (μ δ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    (gaussianReal μ v).real (Ici (μ - δ)) = (1 + erf (δ / √(2 * (v : ℝ)))) / 2 := by
  have := nullSingletonClass_gaussianReal (μ := μ) hv
  have h1 : (gaussianReal μ v).real (Ici (μ - δ))
      = 1 - (gaussianReal μ v).real (Iic (μ - δ)) := by
    rw [← compl_Iio, measureReal_compl measurableSet_Iio, probReal_univ,
      measureReal_congr Iio_ae_eq_Iic]
  rw [h1, show μ - δ = μ + -δ by ring, gaussianReal_real_Iic_eq_erf μ (-δ) hv, neg_div, erf_neg]
  ring

/-- **Gaussian probability of a symmetric interval.** Let `μ` be a real number, `v ≠ 0` a
variance and `δ ≥ 0`. The Gaussian law `N(μ, v)` gives the interval `[μ - δ, μ + δ]` the
probability `erf (δ / √(2v))`.

Source: M. C. Wendl and R. K. Wilson, *Statistical aspects of discerning indel-type structural
variation via DNA sequence alignment*, BMC Genomics 10 (2009), 359, Methods, Proof of Theorem 1
(the case `(a', b') = (λ - δ, λ + δ)`). -/
theorem gaussianReal_real_Icc_eq_erf (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {δ : ℝ} (hδ : 0 ≤ δ) :
    (gaussianReal μ v).real (Icc (μ - δ) (μ + δ)) = erf (δ / √(2 * (v : ℝ))) := by
  have := nullSingletonClass_gaussianReal (μ := μ) hv
  have hle : μ - δ ≤ μ + δ := by linarith
  rw [← measureReal_congr Ioc_ae_eq_Icc, measureReal_def,
    MathlibExt.Probability.CdfContinuityPoints.measure_Ioc_eq_ofReal_cdf,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ((cdf _).mono hle)), cdf_gaussianReal_add μ δ hv,
    show μ - δ = μ + -δ by ring, cdf_gaussianReal_add μ (-δ) hv, neg_div, erf_neg]
  ring

private theorem div_sqrt_two_mul_div_natCast (v : ℝ≥0) {n : ℕ} (hn : 0 < n) (δ : ℝ) :
    δ / √(2 * ((v / n : ℝ≥0) : ℝ)) = δ * √n / √(2 * (v : ℝ)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [NNReal.coe_div, NNReal.coe_natCast, mul_div_assoc', sqrt_div' _ hn'.le,
    div_div_eq_mul_div]

private theorem div_natCast_ne_zero {v : ℝ≥0} (hv : v ≠ 0) {n : ℕ} (hn : 0 < n) :
    v / n ≠ 0 :=
  div_ne_zero hv (by exact_mod_cast hn.ne')

/-- **Sample-mean interval probability.** Let `n ≥ 1`, let `μ` be a real number, `v ≠ 0` a
variance and `δ ≥ 0`. Under the law of an i.i.d. `N(μ, v)` sample `x` of size `n`, the sample
mean `(∑ᵢ xᵢ) / n` lies in `[μ - δ, μ + δ]` with probability `erf (δ √n / √(2v))`.

Source: M. C. Wendl and R. K. Wilson, *Statistical aspects of discerning indel-type structural
variation via DNA sequence alignment*, BMC Genomics 10 (2009), 359, Theorem 1, Eq. (2), and
Methods, Proof of Theorem 1 (`σ_S = σ / √k`). -/
theorem pi_gaussianReal_real_sampleMean_mem_Icc {n : ℕ} (hn : 0 < n) (μ : ℝ) {v : ℝ≥0}
    (hv : v ≠ 0) {δ : ℝ} (hδ : 0 ≤ δ) :
    (Measure.pi fun _ : Fin n => gaussianReal μ v).real
        {x | (∑ i, x i) / n ∈ Icc (μ - δ) (μ + δ)}
      = erf (δ * √n / √(2 * (v : ℝ))) := by
  have hm : Measurable fun x : Fin n → ℝ => (∑ i, x i) / n := by fun_prop
  calc _ = ((Measure.pi fun _ : Fin n => gaussianReal μ v).map
          fun x : Fin n → ℝ => (∑ i, x i) / n).real (Icc (μ - δ) (μ + δ)) :=
        (map_measureReal_apply hm measurableSet_Icc).symm
    _ = _ := by
      rw [(hasLaw_sampleMean hn μ v).map_eq,
        gaussianReal_real_Icc_eq_erf μ (div_natCast_ne_zero hv hn) hδ,
        div_sqrt_two_mul_div_natCast v hn]

/-- **Sample-mean lower one-sided probability.** Let `n ≥ 1`, let `μ` and `δ` be real numbers and
`v ≠ 0` a variance. Under the law of an i.i.d. `N(μ, v)` sample `x` of size `n`, the sample mean
`(∑ᵢ xᵢ) / n` is at most `μ + δ` with probability `(1 + erf (δ √n / √(2v))) / 2`.

Source: M. C. Wendl and R. K. Wilson, *Statistical aspects of discerning indel-type structural
variation via DNA sequence alignment*, BMC Genomics 10 (2009), 359, Theorem 1, Eq. (3), and
Methods, Proof of Theorem 1. -/
theorem pi_gaussianReal_real_sampleMean_le {n : ℕ} (hn : 0 < n) (μ δ : ℝ) {v : ℝ≥0}
    (hv : v ≠ 0) :
    (Measure.pi fun _ : Fin n => gaussianReal μ v).real {x | (∑ i, x i) / n ≤ μ + δ}
      = (1 + erf (δ * √n / √(2 * (v : ℝ)))) / 2 := by
  have hm : Measurable fun x : Fin n → ℝ => (∑ i, x i) / n := by fun_prop
  calc _ = ((Measure.pi fun _ : Fin n => gaussianReal μ v).map
          fun x : Fin n → ℝ => (∑ i, x i) / n).real (Iic (μ + δ)) :=
        (map_measureReal_apply hm measurableSet_Iic).symm
    _ = _ := by
      rw [(hasLaw_sampleMean hn μ v).map_eq,
        gaussianReal_real_Iic_eq_erf μ δ (div_natCast_ne_zero hv hn),
        div_sqrt_two_mul_div_natCast v hn]

/-- **Sample-mean upper one-sided probability.** Let `n ≥ 1`, let `μ` and `δ` be real numbers and
`v ≠ 0` a variance. Under the law of an i.i.d. `N(μ, v)` sample `x` of size `n`, the sample mean
`(∑ᵢ xᵢ) / n` is at least `μ - δ` with probability `(1 + erf (δ √n / √(2v))) / 2`.

Source: M. C. Wendl and R. K. Wilson, *Statistical aspects of discerning indel-type structural
variation via DNA sequence alignment*, BMC Genomics 10 (2009), 359, Theorem 1, Eq. (3), and
Methods, Proof of Theorem 1. -/
theorem pi_gaussianReal_real_le_sampleMean {n : ℕ} (hn : 0 < n) (μ δ : ℝ) {v : ℝ≥0}
    (hv : v ≠ 0) :
    (Measure.pi fun _ : Fin n => gaussianReal μ v).real {x | μ - δ ≤ (∑ i, x i) / n}
      = (1 + erf (δ * √n / √(2 * (v : ℝ)))) / 2 := by
  have hm : Measurable fun x : Fin n → ℝ => (∑ i, x i) / n := by fun_prop
  calc _ = ((Measure.pi fun _ : Fin n => gaussianReal μ v).map
          fun x : Fin n → ℝ => (∑ i, x i) / n).real (Ici (μ - δ)) :=
        (map_measureReal_apply hm measurableSet_Ici).symm
    _ = _ := by
      rw [(hasLaw_sampleMean hn μ v).map_eq,
        gaussianReal_real_Ici_eq_erf μ δ (div_natCast_ne_zero hv hn),
        div_sqrt_two_mul_div_natCast v hn]

/-- **First moment of a shifted Gaussian kernel over an upper half-line.** For a variance
parameter `v > 0` and reals `b` and `m`,
`∫_{y > b} (y - m) e^{-(y - m)² / (2v)} dy = v e^{-(b - m)² / (2v)}`. -/
theorem integral_Ioi_sub_mul_exp_neg_sq_div {v : ℝ} (hv : 0 < v) (b m : ℝ) :
    ∫ y in Ioi b, (y - m) * rexp (-(y - m) ^ 2 / (2 * v))
      = v * rexp (-(b - m) ^ 2 / (2 * v)) := by
  let F y := -v * rexp (-(y - m) ^ 2 / (2 * v))
  have d y : HasDerivAt F ((y - m) * rexp (-(y - m) ^ 2 / (2 * v))) y := by
    have a := ((((hasDerivAt_id y).sub_const m).pow 2).neg.div_const (2 * v)).exp.const_mul (-v)
    exact a.congr_deriv (by dsimp; field_simp)
  have hi := integrable_mul_exp_neg_mul_sq (b := 1 / (2 * v)) (by positivity)
  have shifted := (measurePreserving_add_right volume (-m)).integrable_comp_of_integrable hi
  have inte : Integrable (fun y : ℝ => (y - m) * rexp (-(y - m) ^ 2 / (2 * v))) := by
    convert shifted using 1; funext y; dsimp; congr 1; ring_nf
  have grow := (tendsto_pow_atTop (show (2 : ℕ) ≠ 0 by decide)).comp
    (tendsto_atTop_add_const_right atTop (-m) tendsto_id)
  have decay := grow.atTop_div_const (by positivity : 0 < 2 * v)
  have lim := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp decay)
  have lf : Tendsto F atTop (𝓝 0) := by
    simpa [F, sub_eq_add_neg, Function.comp_def, neg_div] using lim.const_mul (-v)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun y _ => d y) inte.integrableOn lf]
  dsimp [F]; ring

/-- **Expected positive part of a shifted Gaussian variable.** Let `μ` and `m` be real numbers
and `v ≠ 0` a variance. For `X ~ N(μ, v)`,
`E[max (X - m) 0] = √(v / (2π)) e^{-(μ - m)² / (2v)} + (μ - m) (1 + erf ((μ - m) / √(2v))) / 2`.

Source: M. C. Wendl and R. K. Wilson, *Statistical aspects of discerning indel-type structural
variation via DNA sequence alignment*, BMC Genomics 10 (2009), 359, Methods, Proof of Theorem 3
(the integral representation of `P(S)` and its evaluation by the change of variables of the
proof of Theorem 1). -/
theorem integral_max_sub_gaussianReal (μ m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∫ x, max (x - m) 0 ∂gaussianReal μ v
      = √((v : ℝ) / (2 * π)) * rexp (-(μ - m) ^ 2 / (2 * v))
        + (μ - m) * (1 + erf ((μ - m) / √(2 * (v : ℝ)))) / 2 := by
  have hv' : (0 : ℝ) < v := by
    have : (0 : ℝ≥0) < v := pos_iff_ne_zero.mpr hv
    exact_mod_cast this
  set f : ℝ → ℝ := gaussianPDFReal μ v with hf
  rw [integral_gaussianReal_eq_integral_smul hv]
  simp only [smul_eq_mul]
  have h1 : ∫ x, f x * max (x - m) 0 = ∫ x in Ioi m, f x * (x - m) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi m)]
    · refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      simp only [max_eq_left (sub_nonneg.mpr (le_of_lt (mem_Ioi.mp hx)))]
    · intro x hx
      rw [max_eq_right (sub_nonpos.mpr (not_lt.mp hx)), mul_zero]
  have hint : Integrable fun x => f x * (x - μ) := by
    have hb : (0 : ℝ) < 1 / (2 * v) := by positivity
    have := ((integrable_mul_exp_neg_mul_sq hb).comp_sub_right μ).const_mul
      ((√(2 * π * v))⁻¹)
    refine this.congr (ae_of_all _ fun x => ?_)
    simp only [hf, gaussianPDFReal]
    rw [show -(1 / (2 * (v : ℝ))) * (x - μ) ^ 2 = -(x - μ) ^ 2 / (2 * v) by ring]
    ring
  have hint2 : Integrable f := integrable_gaussianPDFReal μ v
  have h2 : ∫ x in Ioi m, f x * (x - m)
      = (∫ x in Ioi m, f x * (x - μ)) + (μ - m) * ∫ x in Ioi m, f x := by
    rw [← integral_const_mul, ← integral_add hint.integrableOn
      (hint2.integrableOn.const_mul _)]
    congr 1
    ext x
    ring
  have h3 : ∫ x in Ioi m, f x = (1 + erf ((μ - m) / √(2 * (v : ℝ)))) / 2 := by
    have := nullSingletonClass_gaussianReal (μ := μ) hv
    have hnn : 0 ≤ ∫ x in Ioi m, f x :=
      setIntegral_nonneg measurableSet_Ioi fun x _ => gaussianPDFReal_nonneg _ _ _
    have h' : (gaussianReal μ v).real (Ioi m) = ∫ x in Ioi m, f x := by
      rw [measureReal_def, gaussianReal_apply_eq_integral μ hv, ENNReal.toReal_ofReal hnn]
    have hI := gaussianReal_real_Ici_eq_erf μ (μ - m) hv
    rw [sub_sub_cancel] at hI
    rw [← h', measureReal_congr Ioi_ae_eq_Ici, hI]
  have h4 : ∫ x in Ioi m, f x * (x - μ) = v * f m := by
    have e x : f x * (x - μ)
        = (√(2 * π * v))⁻¹ * ((x - μ) * rexp (-(x - μ) ^ 2 / (2 * v))) := by
      simp only [hf, gaussianPDFReal]; ring
    simp_rw [e]
    rw [integral_const_mul, integral_Ioi_sub_mul_exp_neg_sq_div hv' m μ]
    simp only [hf, gaussianPDFReal]; ring
  have h5 : (v : ℝ) * f m = √((v : ℝ) / (2 * π)) * rexp (-(μ - m) ^ 2 / (2 * v)) := by
    have hsv : √(v : ℝ) * √(v : ℝ) = v := mul_self_sqrt hv'.le
    have hsv0 : √(v : ℝ) ≠ 0 := (sqrt_pos.mpr hv').ne'
    have hsπ : √(2 * π) ≠ 0 := by positivity
    have hc : (v : ℝ) * (√(2 * π * v))⁻¹ = √((v : ℝ) / (2 * π)) := by
      rw [sqrt_div' _ (by positivity : (0 : ℝ) ≤ 2 * π), sqrt_mul' _ hv'.le]
      calc (v : ℝ) * (√(2 * π) * √(v : ℝ))⁻¹
          = (√(v : ℝ) * √(v : ℝ)) * (√(2 * π) * √(v : ℝ))⁻¹ := by rw [hsv]
        _ = √(v : ℝ) / √(2 * π) := by field_simp
    simp only [hf, gaussianPDFReal]
    rw [show (m - μ) ^ 2 = (μ - m) ^ 2 by ring, ← mul_assoc, hc]
  rw [h1, h2, h3, h4, h5]
  ring

end ProbabilityTheory
