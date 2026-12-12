/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.LDScoreLiability
public import Mathlib.Probability.ConditionalProbability
import MathlibExt.Probability.Causality.MissingData.GaussianSelection
import MathlibExt.Probability.Distributions.GaussianCdf
import MathlibExt.Probability.Statistics.GaussianSelection

/-!
# Posterior mean residual liability given status and clinical covariates

In the liability threshold model with clinical covariates of Zaitlen et al. (2012), an individual
with covariate values `t = (t_j)_{j ∈ ι}`, over a finite index type `ι`, has liability
`L = ∑ j, c_j * (t_j - t̄_j) + m + ε`, where `c_j` is the effect of covariate `j` on the liability
scale, `t̄_j` its population mean, `m` an affine term and `ε` a standard normal residual. The
individual is a case (`z = 1`) when `0 ≤ L` and a control (`z = 0`) otherwise: the status is the
case indicator `z = caseInd L 0` of the threshold model. Write `μ(t) = ∑ j, c_j * (t_j - t̄_j) + m`,
so that `L = μ(t) + ε`, and `φ`, `Φ` for the standard normal density and distribution function.

The covariates are fixed values, and the law of `ε` does not depend on them, so the posterior mean
of `ε` given the status and the covariates is the mean of `ε` under the conditional probability of
the status event at those covariate values.

## Main result

`posterior_mean_residual_liability`: for a measurable `ε` with the standard normal law under a
probability measure,

* the case event `{z = 1} = {-μ(t) ≤ ε}` has probability `Φ(μ(t))` and the control event `{z = 0}`
  has probability `1 - Φ(μ(t))`, with `0 < Φ(μ(t)) < 1`, so neither event is null; at the covariate
  means `t = t̄` the case probability is `Φ(m)`;
* the posterior mean of `ε` is `φ(μ(t)) / Φ(μ(t))` for a case and
  `-(φ(μ(t)) / (1 - Φ(μ(t))))` for a control (Zaitlen et al. 2012, Eqs. (1) and (2));
* both `x ↦ φ(x) / Φ(x)` and `x ↦ -(φ(x) / (1 - Φ(x)))` are strictly decreasing on `ℝ`.

The case value is the truncated normal mean of `MathlibExt.Probability.Causality.MissingData`
(`integral_cond_selectionError_eq`), the inverse Mills ratio at `μ(t)`. The control value is the
lower-tail mean `integral_cond_selectionError_lt_eq`. The monotonicity of both values comes from
`strictAnti_inverseMillsRatio`, using `φ(x) / (1 - Φ(x)) = φ(-x) / Φ(-x)`.

## References

* N. Zaitlen, S. Lindström, B. Pasaniuc et al., *Informed conditioning on clinical covariates
  increases power in case-control association studies*, PLoS Genet. 8 (2012), e1003032, Methods,
  "Liability threshold model" and "Association test using posterior mean value of underlying
  quantitative trait", Eqs. (1)–(2).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open MathlibExt.Biology.StatisticalGenetics.LDScoreLiability (caseInd)
open MathlibExt.Probability.Causality.MissingData

namespace Domains.Biology.StatisticalGenetics.LiabilityThresholdCovariates

/-- **Posterior mean residual liability.** In the liability threshold model with clinical
covariates (Zaitlen et al. 2012, Methods), let `P` be a probability measure on `Ω` and
`ε : Ω → ℝ` a measurable residual liability with the standard normal law under `P`. Let `ι` be a
finite index type of covariates, with effects `c : ι → ℝ` on the liability scale, population means
`t̄ : ι → ℝ` and the individual's fixed values `t : ι → ℝ`, and let `m : ℝ`. Write
`μ(t) = ∑ j, c j * (t j - t̄ j) + m`, so that the liability is `L = μ(t) + ε`, and let the status be
the case indicator `z = caseInd L 0`, which is `1` when `0 ≤ L` and `0` otherwise. With
`φ = gaussianPDFReal 0 1` and `Φ = cdf (gaussianReal 0 1)`:

* `P{z = 1} = Φ(μ(t))` and `P{z = 0} = 1 - Φ(μ(t))`, where `0 < Φ(μ(t)) < 1`;
* the mean of `ε` under the conditional probability `P[|{z = 1}]`, which is
  `𝔼[ε * 1{z = 1}] / P{z = 1}`, is `φ(μ(t)) / Φ(μ(t))`, the closed form of Zaitlen et al.'s
  Eq. (1);
* the mean of `ε` under `P[|{z = 0}]`, which is `𝔼[ε * 1{z = 0}] / P{z = 0}`, is
  `-(φ(μ(t)) / (1 - Φ(μ(t))))`, the closed form of their Eq. (2);
* the functions `x ↦ φ(x) / Φ(x)` and `x ↦ -(φ(x) / (1 - Φ(x)))` are strictly decreasing on `ℝ`,
  so both posterior means strictly decrease as `μ(t)` increases, as their type 2 diabetes example
  illustrates. -/
theorem posterior_mean_residual_liability {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : Ω → ℝ} (hεm : Measurable ε)
    (hε : HasLaw ε (gaussianReal 0 1) P) {ι : Type*} [Fintype ι] (c tbar t : ι → ℝ) (m : ℝ) :
    let μt := ∑ j, c j * (t j - tbar j) + m
    let z := caseInd (fun ω => μt + ε ω) 0
    P.real {ω | z ω = 1} = cdf (gaussianReal 0 1) μt ∧
      P.real {ω | z ω = 0} = 1 - cdf (gaussianReal 0 1) μt ∧
      cdf (gaussianReal 0 1) μt ∈ Set.Ioo 0 1 ∧
      ∫ ω, ε ω ∂P[|{ω | z ω = 1}] = gaussianPDFReal 0 1 μt / cdf (gaussianReal 0 1) μt ∧
      ∫ ω, ε ω ∂P[|{ω | z ω = 0}] =
        -(gaussianPDFReal 0 1 μt / (1 - cdf (gaussianReal 0 1) μt)) ∧
      StrictAnti (fun x => gaussianPDFReal 0 1 x / cdf (gaussianReal 0 1) x) ∧
      StrictAnti (fun x => -(gaussianPDFReal 0 1 x / (1 - cdf (gaussianReal 0 1) x))) := by
  intro μt z
  have hcase : {ω | z ω = 1} = {ω | -μt ≤ ε ω} := by
    ext ω
    by_cases h : 0 ≤ μt + ε ω
    · simp only [z, caseInd, Set.mem_ofPred_eq, Set.indicator_of_mem (s := {ω | 0 ≤ μt + ε ω}) h]
      simp only [true_iff]
      linarith
    · simp only [z, caseInd, Set.mem_ofPred_eq,
        Set.indicator_of_notMem (s := {ω | 0 ≤ μt + ε ω}) h, zero_ne_one, false_iff, not_le]
      linarith
  have hctrl : {ω | z ω = 0} = {ω | ε ω < -μt} := by
    ext ω
    by_cases h : 0 ≤ μt + ε ω
    · simp only [z, caseInd, Set.mem_ofPred_eq, Set.indicator_of_mem (s := {ω | 0 ≤ μt + ε ω}) h,
        one_ne_zero, false_iff, not_lt]
      linarith
    · simp only [z, caseInd, Set.mem_ofPred_eq,
        Set.indicator_of_notMem (s := {ω | 0 ≤ μt + ε ω}) h, true_iff]
      linarith
  have hs : MeasurableSet {ω | -μt ≤ ε ω} := hεm measurableSet_Ici
  have hsc : {ω | ε ω < -μt} = {ω | -μt ≤ ε ω}ᶜ := by
    ext ω
    simp [not_le]
  have hcdf := gaussianUpperTail_mem_Ioo (-μt)
  rw [neg_neg] at hcdf
  -- the control value is minus the inverse Mills ratio at `-x`
  have hneg : ∀ x : ℝ, gaussianPDFReal 0 1 x / (1 - cdf (gaussianReal 0 1) x) =
      inverseMillsRatio (-x) := fun x => by
    rw [inverseMillsRatio_neg_eq_pdf_div_upperTail, cdf_gaussianReal_neg]
  refine ⟨?_, ?_, hcdf, ?_, ?_, strictAnti_inverseMillsRatio, ?_⟩
  · rw [hcase]
    exact measureReal_selection_eq_cdf hε
  · rw [hctrl, hsc, measureReal_compl hs, probReal_univ, measureReal_selection_eq_cdf hε]
  · rw [hcase]
    exact integral_cond_selectionError_eq hε hεm
  · rw [hctrl]
    exact integral_cond_selectionError_lt_eq hε hεm
  · intro x y hxy
    simp only [hneg, neg_lt_neg_iff]
    exact strictAnti_inverseMillsRatio (neg_lt_neg hxy)

end Domains.Biology.StatisticalGenetics.LiabilityThresholdCovariates
