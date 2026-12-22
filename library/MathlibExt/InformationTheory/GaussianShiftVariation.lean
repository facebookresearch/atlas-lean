/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.MeasurePinsker
public import MathlibExt.Probability.Distributions.GaussianCdf
import Mathlib.MeasureTheory.Measure.WithDensity

namespace InformationTheory

open MeasureTheory ProbabilityTheory Real Set
open MathlibExt.Probability.TotalVariationDistance
open MathlibExt.InformationTheory.MeasurePinsker
open scoped NNReal ENNReal

/-- **Total variation of an equal-variance Gaussian shift is attained at the midpoint.**
For Gaussian laws with ordered real means $a\le b$ and common variance $v>0$, total variation
(the supremum of $|P(B)-Q(B)|$ over measurable sets $B$) is the difference between their
probabilities of the half-line ending at $(a+b)/2$. Its value is $2\Phi((b-a)/(2\sqrt v))-1$,
where $\Phi$ is the standard normal distribution function. The formula includes coincident
means.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §7.7, (7.40), p. 134, for the value when the means are $0$ and $\mu$. The
set that attains the supremum in the proof of Theorem 7.7(a), (7.18), pp. 122–123, is
$\{p>q\}$ (not read; unverified); for $a<b$ it is the half-line without its endpoint $(a+b)/2$,
and for $a=b$ it is empty. Arbitrary means follow by translation invariance (data
processing, Theorem 7.4, (7.15), p. 120, applied to a translation and its inverse)
(not read; unverified).
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem gaussian_shift_variation (a b : ℝ) (hab : a ≤ b) (v : ℝ≥0) (hv : 0 < v) :
    let m := (a+b)/2
    let P := gaussianReal a v
    let Q := gaussianReal b v
    totalVariationDist P Q = P.real (Iic m)-Q.real (Iic m) ∧
      totalVariationDist P Q = 2*cdf (gaussianReal 0 1) ((b-a)/(2*√(v:ℝ)))-1 := by
  intro m P Q
  have v0 : 0<(v:ℝ) := hv
  have comp (x : ℝ) (lo : x≤m) : gaussianPDFReal b v x ≤ gaussianPDFReal a v x := by
    simp only [gaussianPDFReal_def]; apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply exp_le_exp.mpr; apply div_le_div_of_nonneg_right _ (by positivity)
    dsimp only [m] at lo; nlinarith [mul_nonneg (sub_nonneg.mpr hab) (show 0 ≤ a+b-2*x by linarith)]
  have rev (x : ℝ) (hi : m ≤ x) : gaussianPDFReal a v x ≤ gaussianPDFReal b v x := by
    simp only [gaussianPDFReal_def]; apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply exp_le_exp.mpr; apply div_le_div_of_nonneg_right _ (by positivity)
    dsimp only [m] at hi; nlinarith [mul_nonneg (sub_nonneg.mpr hab) (show 0 ≤ 2*x-a-b by linarith)]
  have hahn : IsHahnDecomposition Q P (Iic m) := by
    constructor
    · exact measurableSet_Iic
    · dsimp only [P,Q]
      rw [gaussianReal_of_var_ne_zero _ hv.ne',gaussianReal_of_var_ne_zero _ hv.ne',
        restrict_withDensity measurableSet_Iic,restrict_withDensity measurableSet_Iic]
      exact withDensity_mono (ae_restrict_of_forall_mem measurableSet_Iic fun x hx =>
        ENNReal.ofReal_le_ofReal (comp x hx))
    · dsimp only [P,Q]
      rw [gaussianReal_of_var_ne_zero _ hv.ne',gaussianReal_of_var_ne_zero _ hv.ne',
        restrict_withDensity measurableSet_Iic.compl,restrict_withDensity measurableSet_Iic.compl]
      exact withDensity_mono (ae_restrict_of_forall_mem measurableSet_Iic.compl fun x hx =>
        ENNReal.ofReal_le_ofReal (rev x (le_of_not_ge hx)))
  have eq := totalVariationDist_eq_of_isHahnDecomposition hahn
  rw [totalVariationDist_comm (μ := Q) (ν := P)] at eq
  refine ⟨eq,?_⟩; rw [eq]; dsimp only [P,Q]
  rw [← cdf_eq_real,← cdf_eq_real,cdf_gaussianReal_eq_std _ _ hv.ne',
    cdf_gaussianReal_eq_std _ _ hv.ne']
  have ea : (m-a)/√(v:ℝ)=(b-a)/(2*√(v:ℝ)) := by dsimp [m]; ring
  have eb : (m-b)/√(v:ℝ)=-((b-a)/(2*√(v:ℝ))) := by dsimp [m]; ring
  rw [ea,eb,cdf_gaussianReal_neg]; ring

end InformationTheory

namespace WantedExt.Probability.ShiftedGaussianTotalVariationWanted

open MeasureTheory ProbabilityTheory Set
open MathlibExt.Probability.TotalVariationDistance
open MathlibExt.InformationTheory.MeasurePinsker

/-- **Exact total-variation distance between shifted real Gaussians.** For `σ > 0` and `h ∈ ℝ`,
let `Φ(t) = cdf (gaussianReal 0 1) t` be the standard normal cumulative distribution function.
The total-variation distance (supremum of `|μ(B) - ν(B)|` over measurable `B`) between `N(0, σ²)`
and `N(h, σ²)` is `2Φ(|h|/(2σ)) - 1`; equivalently the total-variation (`L¹`) norm is
`4Φ(|h|/(2σ)) - 2`; and for `h > 0` the supremum is attained at the half-line `[h/2, ∞)`.
Gaussian laws are probability measures, so no further hypotheses are needed.

Sources: E. Torgersen, _Comparison of Statistical Experiments_, Cambridge University Press,
1991, Section 7.5, https://doi.org/10.1017/CBO9780511666353; A. B. Tsybakov, _Introduction to
Nonparametric Estimation_, Springer, 2009, Chapter 2, Section 2.4,
https://doi.org/10.1007/b13794. -/
public theorem totalVariationDist_gaussianReal_shift (σ h : ℝ) (hσ : 0 < σ) :
    totalVariationDist (gaussianReal 0 (σ ^ 2).toNNReal)
      (gaussianReal h (σ ^ 2).toNNReal)
      = 2 * cdf (gaussianReal 0 1) (|h| / (2 * σ)) - 1
    ∧ tvDist (gaussianReal 0 (σ ^ 2).toNNReal)
      (gaussianReal h (σ ^ 2).toNNReal)
      = 4 * cdf (gaussianReal 0 1) (|h| / (2 * σ)) - 2
    ∧ (0 < h →
      |((gaussianReal 0 (σ ^ 2).toNNReal) (Set.Ici (h / 2))).toReal
        - ((gaussianReal h (σ ^ 2).toNNReal) (Set.Ici (h / 2))).toReal|
        = totalVariationDist (gaussianReal 0 (σ ^ 2).toNNReal)
          (gaussianReal h (σ ^ 2).toNNReal)) := by
  set v := (σ ^ 2).toNNReal with hvdef
  have hv : 0 < v := by rw [hvdef]; exact Real.toNNReal_pos.mpr (by positivity)
  have hsq : √(v : ℝ) = σ := by
    rw [hvdef, Real.coe_toNNReal _ (sq_nonneg σ), Real.sqrt_sq hσ.le]
  have value : totalVariationDist (gaussianReal 0 v) (gaussianReal h v)
      = 2 * cdf (gaussianReal 0 1) (|h| / (2 * σ)) - 1 := by
    rcases le_or_gt 0 h with hh | hh
    · rw [(InformationTheory.gaussian_shift_variation 0 h hh v hv).2, hsq, abs_of_nonneg hh,
        sub_zero]
    · rw [totalVariationDist_comm, (InformationTheory.gaussian_shift_variation h 0 hh.le v hv).2,
        hsq, abs_of_neg hh, zero_sub]
  refine ⟨value, ?_, fun hh => ?_⟩
  · rw [tvDist_eq_two_mul_totalVariationDist, value]; ring
  · have hl := (InformationTheory.gaussian_shift_variation 0 h hh.le v hv).1
    simp only [zero_add] at hl
    have compl (μ : ℝ) : ((gaussianReal μ v) (Set.Ici (h / 2))).toReal
        = 1 - (gaussianReal μ v).real (Iic (h / 2)) := by
      have := nullSingletonClass_gaussianReal (μ := μ) hv.ne'
      rw [← measure_congr Ioi_ae_eq_Ici, ← compl_Iic, ← measureReal_def,
        probReal_compl_eq_one_sub measurableSet_Iic]
    rw [compl 0, compl h, hl]
    rw [show 1 - (gaussianReal 0 v).real (Iic (h / 2)) - (1 - (gaussianReal h v).real (Iic (h / 2)))
      = -((gaussianReal 0 v).real (Iic (h / 2)) - (gaussianReal h v).real (Iic (h / 2))) by ring,
      abs_neg, ← hl, abs_of_nonneg totalVariationDist_nonneg]

end WantedExt.Probability.ShiftedGaussianTotalVariationWanted
