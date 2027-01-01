/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.Distributions.Gaussian.Real
public import MathlibExt.Probability.Distributions.ChiSquare
import MathlibExt.InformationTheory.NormalTailMillsSandwich
import MathlibExt.Probability.Distributions.ChiSquareMedian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# LOD score of a marker effect in a multi-locus model

In a multi-locus association model, let $L_1$ be the maximized natural-log likelihood of the model
containing the markers with nonzero estimated effects and $L_0$ that of the same model with the
effect of one marker removed. The LOD score of that marker is the base-10 logarithm of the
likelihood ratio $e^{L_1}/e^{L_0}$. It equals $(L_1 - L_0)/\ln 10$, so that
$2 \ln 10 \cdot \mathrm{LOD} = 2(L_1 - L_0)$ is the likelihood-ratio statistic; the factor
$2 \ln 10 = 4.60517\ldots$ agrees with the rounded constant $4.6052$ to within $5 \cdot 10^{-5}$,
and $\mathrm{LOD} \ge 3$ exactly when the likelihood ratio is at least $1000$.

The threshold $\mathrm{LOD} \ge 3$ is the cut $2 \ln 10 \cdot \mathrm{LOD} \ge 6 \ln 10$ of the
likelihood-ratio statistic, and $13.8155 \le 6 \ln 10 \le 13.8156$. For the chi-square law
$\chi^2_1$ with one degree of freedom, the law of the square of a standard normal variable, and
every $c$ with $13.8155 \le c \le 13.8156$, the tail probability $\Pr(\chi^2_1 > c)$ lies
between $1.99 \cdot 10^{-4}$ and $2.03 \cdot 10^{-4}$. That the likelihood-ratio statistic has this
chi-square law asymptotically under the null hypothesis that the marker has no effect is not proved
here.

## Main results

* `lodScore_identities`: the LOD score through the log-likelihood difference, the rounded
  constant $4.6052$, and the LOD-$3$ threshold as a likelihood ratio of $1000$.
* `chiSquareOne_tail_lodThree`: the nominal $p$-value of the LOD-$3$ threshold.

## References

* [C. L. Tamba, Y. L. Ni and Y. M. Zhang, *Iterative sure independence screening EM-Bayesian
  LASSO algorithm for multi-locus genome-wide association studies* (Methods, "Significance
  testing", equation (11))][tamba2017iterative] (not read; unverified)
-/

public section

namespace Domains.Biology.StatisticalGenetics.AssociationTests.MultiLocusLODScore

open ProbabilityTheory MeasureTheory Real Filter Set
open scoped Topology

/-- **LOD score of a marker in a multi-locus model.** Let $L_1$ be the maximized natural-log
likelihood of a multi-locus model containing the markers with nonzero estimated effects, and $L_0$
the maximized natural-log likelihood of the same model with the effect of marker $k$ removed. The
LOD score of marker $k$, the base-10 logarithm of the likelihood ratio $e^{L_1}/e^{L_0}$, satisfies

$$\mathrm{LOD} = \frac{L_1 - L_0}{\ln 10} = \frac{-2 (L_0 - L_1)}{2 \ln 10},$$

so $2 \ln 10 \cdot \mathrm{LOD} = 2 (L_1 - L_0)$; moreover $\mathrm{LOD} \ge 3$ exactly when the
likelihood ratio $e^{L_1}/e^{L_0}$ is at least $1000$, and the constant $2 \ln 10$ differs from
$4.6052$ by less than $5 \cdot 10^{-5}$.

Reading the denominator $4.6052$ as $2 \ln 10$, of which it is a rounding, so that the identity
holds exactly, is introduced here.

Source: Derived here from the repository page
[LOD score for a marker effect in a multi-locus model](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/statistical-genetics/association-tests/multi-locus-gwas-by-screening-and-em-bayesian-lasso/lod-score-for-a-marker-effect-in-a-multi-locus-model.md),
which credits [C. L. Tamba, Y. L. Ni and Y. M. Zhang, *Iterative sure independence screening
EM-Bayesian LASSO algorithm for multi-locus genome-wide association studies* (Methods,
"Significance testing", equation (11))][tamba2017iterative] (not read; unverified). -/
theorem lodScore_identities (L₁ L₀ : ℝ) :
    let lod := Real.logb 10 (Real.exp L₁ / Real.exp L₀)
    lod = (L₁ - L₀) / Real.log 10 ∧ lod = -2 * (L₀ - L₁) / (2 * Real.log 10) ∧
      2 * Real.log 10 * lod = 2 * (L₁ - L₀) ∧
      (3 ≤ lod ↔ 1000 ≤ Real.exp L₁ / Real.exp L₀) ∧
      |2 * Real.log 10 - 4.6052| < 5e-5 := by
  intro lod
  have hl : 2.3025850926 < Real.log 10 ∧ Real.log 10 < 2.3025850934 := by
    rw [Real.log_ten_eq]
    constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_five_gt_d9,
      Real.log_five_lt_d9]
  have hlpos : 0 < Real.log 10 := by linarith [hl.1]
  have hlod : lod = (L₁ - L₀) / Real.log 10 := by
    simp only [lod, Real.logb, ← Real.exp_sub, Real.log_exp]
  refine ⟨hlod, ?_, ?_, ?_, ?_⟩
  · rw [hlod]
    field_simp
    ring
  · rw [hlod]
    field_simp
  · have hpos : 0 < Real.exp L₁ / Real.exp L₀ := div_pos (Real.exp_pos _) (Real.exp_pos _)
    simp only [lod]
    rw [Real.le_logb_iff_rpow_le (by norm_num) hpos]
    norm_num
  · rw [abs_lt]
    constructor <;> norm_num <;> linarith [hl.1, hl.2]

/-- The standard normal tail above $t > 0$ is at most $f(t)(1/t - 1/t^3 + 3/t^5)$, with $f$ the
standard normal density: the function $f(x)(1/x - 1/x^3 + 3/x^5)$ decreases to $0$ with
derivative $-f(x)(1 + 15/x^6) \le -f(x)$. -/
private theorem gaussianReal_Ioi_le_three_terms {t : ℝ} (tp : 0 < t) :
    (gaussianReal 0 1).real (Ioi t) ≤
      gaussianPDFReal 0 1 t * (1 / t - 1 / t ^ 3 + 3 / t ^ 5) := by
  set f := gaussianPDFReal 0 1 with hf
  have fpos x : 0 < f x := gaussianPDFReal_pos _ _ _ one_ne_zero
  let c := (√(2 * π))⁻¹
  have form x : f x = c * exp (-x ^ 2 / 2) := by simp [f, c, gaussianPDFReal]
  have der x : HasDerivAt f (-x * f x) x := by
    have d := (((hasDerivAt_id x).pow 2).neg.div_const 2).exp.const_mul c
    convert d using 1
    · funext z
      exact form z
    · rw [form]
      dsimp
      ring
  have limf : Tendsto f atTop (𝓝 0) := by
    have h : Tendsto (fun x : ℝ => -x ^ 2 / 2) atTop atBot := by
      have h := (tendsto_pow_atTop (by decide : 2 ≠ 0) :
        Tendsto (fun x : ℝ => x ^ 2) atTop atTop).atTop_div_const (by norm_num : (0 : ℝ) < 2)
      simpa only [neg_div] using tendsto_neg_atBot_iff.mpr h
    rw [show f = (fun x => c * exp (-x ^ 2 / 2)) from funext form]
    simpa using (tendsto_const_nhds (x := c)).mul (tendsto_exp_atBot.comp h)
  let g := fun x : ℝ => f x * (1 / x - 1 / x ^ 3 + 3 / x ^ 5)
  let v := fun x : ℝ => f x * (1 + 15 / x ^ 6)
  have lim : Tendsto g atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => 1 / x - 1 / x ^ 3 + 3 / x ^ 5) atTop (𝓝 0) := by
      have i1 : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
      have i3 : Tendsto (fun x : ℝ => (x ^ 3)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by decide))
      have i5 : Tendsto (fun x : ℝ => (x ^ 5)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by decide))
      have := (i1.sub i3).add (i5.const_mul 3)
      simpa [one_div, div_eq_mul_inv] using this
    simpa [g] using limf.mul h1
  have prob : (gaussianReal 0 1).real (Ioi t) = ∫ x in Ioi t, f x := by
    rw [show (gaussianReal 0 1).real (Ioi t) = (gaussianReal 0 1 (Ioi t)).toReal by rfl,
      gaussianReal_apply_eq_integral _ one_ne_zero,
      ENNReal.toReal_ofReal (integral_nonneg fun x => (fpos x).le)]
  have dg x (hx : x ∈ Ici t) : HasDerivAt g (-v x) x := by
    have xp := tp.trans_le hx
    have hp : HasDerivAt (fun x : ℝ => 1 / x - 1 / x ^ 3 + 3 / x ^ 5)
        (-1 / x ^ 2 + 3 / x ^ 4 - 15 / x ^ 6) x := by
      have h1 := hasDerivAt_inv xp.ne'
      have h3 := (hasDerivAt_pow 3 x).inv (pow_ne_zero 3 xp.ne')
      have h5 := ((hasDerivAt_pow 5 x).inv (pow_ne_zero 5 xp.ne')).const_mul 3
      convert (h1.sub h3).add h5 using 1
      · funext z
        simp [div_eq_mul_inv]
      · field_simp
        ring
    have h := (der x).mul hp
    convert h using 1
    simp only [v]
    field_simp
    ring
  have neg x (_ : x ∈ Ioi t) : -v x ≤ 0 := by
    apply neg_nonpos.mpr
    exact mul_nonneg (fpos x).le (by positivity)
  have eq := integral_Ioi_of_hasDerivAt_of_nonpos' dg neg lim
  have int := integrableOn_Ioi_deriv_of_nonpos' dg neg lim
  have vi : IntegrableOn v (Ioi t) := by simpa using int.neg
  have vi_eq : (∫ x in Ioi t, v x) = g t := by
    rw [integral_neg] at eq
    linarith
  have fi : IntegrableOn f (Ioi t) := (integrable_gaussianPDFReal 0 1).restrict
  have le := setIntegral_mono_on fi vi measurableSet_Ioi fun x _ =>
    show f x ≤ v x by
      simp only [v]
      nlinarith [mul_nonneg (fpos x).le (by positivity : (0 : ℝ) ≤ 15 / x ^ 6)]
  rw [prob]
  exact le.trans vi_eq.le

/-- **Nominal $p$-value of the LOD-3 threshold.** Let $L_1$ be the maximized natural-log
likelihood of a multi-locus model containing the markers with nonzero estimated effects and $L_0$
that of the same model with the effect of marker $k$ removed, let
$\mathrm{LOD} = \log_{10}(e^{L_1}/e^{L_0})$ be the LOD score of marker $k$, and let
$2 \ln 10 \cdot \mathrm{LOD} = 2 (L_1 - L_0)$ be the likelihood-ratio statistic. Let $\chi^2_1$ be
the chi-square law with one degree of freedom, the law of the square of a standard normal variable.
The threshold $\mathrm{LOD} \ge 3$ is the cut $2 \ln 10 \cdot \mathrm{LOD} \ge 6 \ln 10$ of the
likelihood-ratio statistic, and $13.8155 \le 6 \ln 10 \le 13.8156$. For every $c$ with
$13.8155 \le c \le 13.8156$,

$$1.99 \cdot 10^{-4} \le \Pr(\chi^2_1 > c) \le 2.03 \cdot 10^{-4},$$

so $\Pr\{\chi^2_1 > 13.8155\} \approx 2.0 \cdot 10^{-4}$. That $2 \ln 10 \cdot \mathrm{LOD}$ has the
law $\chi^2_1$ asymptotically under the null hypothesis that the marker has no effect is not proved
here.

Reading the threshold, printed both as $3 \times 4.6052$ (which is $13.8156$) and as $13.8155$, as
any $c \in [13.8155, 13.8156]$, and the approximation $2.0 \cdot 10^{-4}$ as these two bounds, is
introduced here.

Source: Derived here from the repository page
[LOD score for a marker effect in a multi-locus model](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/statistical-genetics/association-tests/multi-locus-gwas-by-screening-and-em-bayesian-lasso/lod-score-for-a-marker-effect-in-a-multi-locus-model.md),
which credits [C. L. Tamba, Y. L. Ni and Y. M. Zhang, *Iterative sure independence screening
EM-Bayesian LASSO algorithm for multi-locus genome-wide association studies* (Methods,
"Significance testing", equation (11))][tamba2017iterative] (not read; unverified). -/
theorem chiSquareOne_tail_lodThree :
    13.8155 ≤ 6 * Real.log 10 ∧ 6 * Real.log 10 ≤ 13.8156 ∧
      ∀ c : ℝ, 13.8155 ≤ c → c ≤ 13.8156 →
        1.99e-4 ≤ (chiSquareSurvival 1 c).toReal ∧ (chiSquareSurvival 1 c).toReal ≤ 2.03e-4 := by
  have hl : 2.3025850926 < Real.log 10 ∧ Real.log 10 < 2.3025850934 := by
    rw [Real.log_ten_eq]
    constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_five_gt_d9,
      Real.log_five_lt_d9]
  refine ⟨by linarith [hl.1], by linarith [hl.2], fun c h1 h2 => ?_⟩
  have hc0 : 0 ≤ c := by linarith
  have hsq : (chiSquareSurvival 1 c).toReal = 2 * (gaussianReal 0 1).real (Ioi (√c)) := by
    have := isProbabilityMeasure_chiSquareMeasure (p := 1) one_pos
    rw [chiSquareSurvival, ← measureReal_def, ← compl_Iic, ← compl_Iic,
      probReal_compl_eq_one_sub measurableSet_Iic, probReal_compl_eq_one_sub measurableSet_Iic,
      ← cdf_eq_real, ← cdf_eq_real, cdf_chiSquareMeasure_one hc0]
    ring
  rw [hsq]
  set t := √c with ht_def
  have htc : t ^ 2 = c := Real.sq_sqrt hc0
  have ht : 3.71692 ≤ t := by
    rw [ht_def]
    apply Real.le_sqrt_of_sq_le
    norm_num
    linarith
  have htpos : 0 < t := by linarith
  -- The density at `t` is `e^{-c/2}/√(2π)`, with `e^{-c/2} = 10⁻³ e^δ` for `δ = 3 ln 10 - c/2`.
  set E := Real.exp (-c / 2) with hE
  have hE_eq : E = 1e-3 * Real.exp (3 * Real.log 10 - c / 2) := by
    have h1000 : Real.exp (3 * Real.log 10) = 1000 := by
      have h : (3 : ℝ) * Real.log 10 = Real.log (10 ^ 3) := by
        rw [Real.log_pow]
        norm_num
      rw [h, Real.exp_log (by norm_num)]
      norm_num
    rw [hE, show -c / 2 = -(3 * Real.log 10) + (3 * Real.log 10 - c / 2) by ring, Real.exp_add,
      Real.exp_neg, h1000]
    norm_num
  set δ := 3 * Real.log 10 - c / 2 with hδ
  have hδlo : -0.0000447223 ≤ δ := by
    rw [hδ]
    linarith [hl.1]
  have hδhi : δ ≤ 0.0000052803 := by
    rw [hδ]
    linarith [hl.2]
  have hexp_lo : 1 - 0.0000447223 ≤ Real.exp δ := by linarith [Real.add_one_le_exp δ]
  have hexp_hi : Real.exp δ ≤ 1.00001 := by
    have h := Real.add_one_le_exp (-δ)
    have hpos : 0 < Real.exp (-δ) := Real.exp_pos _
    have hmul : Real.exp δ * Real.exp (-δ) = 1 := by
      rw [← Real.exp_add]
      simp
    nlinarith
  have hElo : 0.99995527e-3 ≤ E := by
    rw [hE_eq]
    nlinarith
  have hEhi : E ≤ 1.00001e-3 := by
    rw [hE_eq]
    nlinarith
  set s := √(2 * π) with hs
  have hslo : 2.506628 ≤ s := by
    rw [hs]
    apply Real.le_sqrt_of_sq_le
    nlinarith [Real.pi_gt_d6]
  have hshi : s ≤ 2.506629 := by
    rw [hs, show (2.506629 : ℝ) = √(2.506629 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    apply Real.sqrt_le_sqrt
    nlinarith [Real.pi_lt_d6]
  have hf : gaussianPDFReal 0 1 t = E / s := by
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    rw [htc, hE, hs]
    ring
  have hmills := (InformationTheory.normal_tail_mills_sandwich.1 t htpos).1
  have hthree := gaussianReal_Ioi_le_three_terms htpos
  constructor
  · have hlow : 0.995e-4 ≤ t * gaussianPDFReal 0 1 t / (1 + t ^ 2) := by
      rw [hf, htc, le_div_iff₀ (by linarith), mul_div_assoc', le_div_iff₀ (by linarith)]
      have a1 : s * (1 + c) ≤ 2.506629 * 14.8156 :=
        mul_le_mul hshi (by linarith) (by linarith) (by norm_num)
      have a2 : 3.71692 * 0.99995527e-3 ≤ t * E :=
        mul_le_mul ht hElo (by norm_num) (by linarith)
      nlinarith
    linarith
  · have hform : 1 / t - 1 / t ^ 3 + 3 / t ^ 5 = (c ^ 2 - c + 3) / (c ^ 2 * t) := by
      rw [← htc]
      field_simp
    have hup : gaussianPDFReal 0 1 t * (1 / t - 1 / t ^ 3 + 3 / t ^ 5) ≤ 1.015e-4 := by
      rw [hf, hform, div_mul_div_comm, div_le_iff₀ (by positivity)]
      have b1 : E * (c ^ 2 - c + 3) ≤ 1.00001e-3 * 180.0553 :=
        mul_le_mul hEhi (by nlinarith) (by nlinarith) (by norm_num)
      have b2 : 2.506628 * (13.8155 ^ 2 * 3.71692) ≤ s * (c ^ 2 * t) := by
        apply mul_le_mul hslo _ (by positivity) (by linarith)
        exact mul_le_mul (by nlinarith) ht (by norm_num) (by positivity)
      nlinarith
    linarith

end Domains.Biology.StatisticalGenetics.AssociationTests.MultiLocusLODScore
