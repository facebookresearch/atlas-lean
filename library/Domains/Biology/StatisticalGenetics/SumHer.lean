/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.StratifiedLDScore

/-!
# SumHer: expected association statistics and plug-in heritability estimates

SumHer models the per-SNP heritability as a linear function of functional annotations and
predicts expected association statistics from a reference panel. This module carries the
annotation-based heritability model over the stratified LD-score regression model: the
variance contributed by each SNP, the baseline-one predictor of its expected association
statistic, and the total plug-in heritability.

## Main results

* `WantedExt.Biology.SumHerWanted.perSnpHeritability`: annotation-based expected per-SNP
  heritability.
* `WantedExt.Biology.SumHerWanted.associationPredictor`: SumHer's baseline-one
  expected-statistic predictor.
* `WantedExt.Biology.SumHerWanted.totalHeritability`: total SNP heritability from per-SNP
  plug-in estimates.
* `WantedExt.Biology.SumHerWanted.expected_association_statistics`: expected effect
  variances, expected association statistics, the predictor error bound, linearity of the
  predictor in the annotation parameters, and the plug-in total identity.

## References

* Q. Zhang, F. Privé, B. Vilhjálmsson and D. Speed, "Improved genetic prediction of complex
  traits from individual-level data or summary statistics", Nature Communications 12 (2021),
  4192, Methods, "Heritability models", equations (2) and (3),
  https://doi.org/10.1038/s41467-021-24485-y.
-/

@[expose] public section

namespace WantedExt.Biology.SumHerWanted

open MeasureTheory
open MathlibExt.Biology.StatisticalGenetics

/-- Annotation-based expected per-SNP heritability of SNP `j`: `∑ k, a j k * τ k`, for
annotations `a j k` and parameters `τ k`. At fitted parameters `τhat`, this is the plug-in
estimate `e_j` reported by SumHer. -/
noncomputable def perSnpHeritability {m K : ℕ} (a : Fin m → Fin K → ℝ)
    (τ : Fin K → ℝ) (j : Fin m) : ℝ :=
  ∑ k, a j k * τ k

/-- SumHer's baseline-one expected-statistic predictor of SNP `j`:
`1 + n * ∑ l ∈ W j, (LDScore.ldCorr C j l) ^ 2 * perSnpHeritability a τ l`, using the
reference-panel correlations `LDScore.ldCorr C j l` and a prescribed neighborhood `W j` of
each SNP. -/
noncomputable def associationPredictor {q m K : ℕ} (n : ℕ)
    (C : Matrix (Fin q) (Fin m) ℝ) (W : Fin m → Finset (Fin m))
    (a : Fin m → Fin K → ℝ) (τ : Fin K → ℝ) (j : Fin m) : ℝ :=
  1 + n * ∑ l ∈ W j, LDScore.ldCorr C j l ^ 2 * perSnpHeritability a τ l

/-- Total SNP heritability obtained by summing SumHer's per-SNP plug-in estimates. -/
noncomputable def totalHeritability {m K : ℕ} (a : Fin m → Fin K → ℝ)
    (τhat : Fin K → ℝ) : ℝ :=
  ∑ j, perSnpHeritability a τhat j

/-- The per-marker effect variance `D.sigma2 k` is nonnegative: by `D.integral_beta_mul` it
is the integral of the pointwise-nonnegative integrand `β k * β k`. -/
private theorem sigma2_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {n m : ℕ} (D : StratifiedLDScore.Model μ n m) (k : Fin m) :
    0 ≤ D.sigma2 k := by
  have h : ∫ ω, D.beta k ω * D.beta k ω ∂μ = D.sigma2 k := by
    simpa using D.integral_beta_mul k k
  rw [← h]
  exact integral_nonneg fun ω => mul_self_nonneg _

set_option linter.unusedVariables false in
/-- **SumHer's annotation model and expected association statistics.** In the standardized
random-effects model, the variance contributed by SNP `j` is `∑ k, a j k * τ k`.
The second conjunct gives the expectation of the linear-score proxy
`D.chiSq X j = n * (D.betaHat X j)^2`, with residual intercept `sigmaE2`.
The source instead defines `S_j = n * r_j^2 / (1 - r_j^2)`, where
`r_j = X_jᵀ Y / n` is the sample correlation with the separately standardized phenotype `Y`.
For small `r_j^2`, this statistic is approximated by `n * r_j^2`. The proxy uses
`D.betaHat X j = X_jᵀ y / n` for `y = D.pheno X`, which is not standardized in each
realization; identifying it with `r_j` also requires a phenotype-standardization approximation.
These source-to-proxy replacements form an additional approximation step whose error is not
bounded here.

Replacing the proxy's residual intercept by `1`, replacing study LD by reference-panel LD,
and retaining only SNPs in `W j` gives SumHer's approximate predictor. Here `hbaseline`,
`hreference`, and `htail` explicitly bound these three errors; the source supplies no universal
numerical tolerance. The third conjunct bounds only the proxy-to-predictor expectation error
by `baselineError + n * (referenceError j + tailError j)`, not the gap from `E[S_j]`.

The probability measure, centered square-integrable effects and noise, diagonal second moments
and effect-noise orthogonality give the source's variance interpretation. The latter moment
conditions are supplied by `D` and suffice in place of independence. `hresidual` normalizes the
phenotype's average variance to one, not its sample variance in each realization. `X` and `C`
are fixed standardized study and reference matrices; `W` is a prescribed finite neighborhood,
such as a one-centimorgan window.

The predictor minus its intercept is linear in `τ`, with annotation-weighted reference LD
scores. `τhat` denotes a supplied regression fit; its plug-in per-SNP estimates and total are
`perSnpHeritability a τhat` and `totalHeritability a τhat`. No particular regression loss or
statistical consistency guarantee is specified by this statement.

Source: Q. Zhang, F. Privé, B. Vilhjálmsson and D. Speed, "Improved genetic prediction of complex
traits from individual-level data or summary statistics", Nature Communications 12 (2021),
4192, Methods, "Heritability models", equations (2) and (3),
https://doi.org/10.1038/s41467-021-24485-y. -/
public theorem expected_association_statistics
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n q m K : ℕ} (hn : n ≠ 0) (hq : q ≠ 0) (hm : 0 < m) (hK : 0 < K)
    (D : StratifiedLDScore.Model μ n m)
    (X : Matrix (Fin n) (Fin m) ℝ) (hX : LDScore.IsStandardized X)
    (C : Matrix (Fin q) (Fin m) ℝ) (hC : LDScore.IsStandardized C)
    (W : Fin m → Finset (Fin m)) (a : Fin m → Fin K → ℝ)
    (τ τhat : Fin K → ℝ)
    (hvariance : ∀ j, D.sigma2 j = perSnpHeritability a τ j)
    (hbeta : ∀ j, ∫ ω, D.beta j ω ∂μ = 0)
    (hnoise : ∀ i, ∫ ω, D.eps i ω ∂μ = 0)
    (hresidual : D.sigmaE2 = 1 - ∑ j, D.sigma2 j)
    (baselineError : ℝ) (referenceError tailError : Fin m → ℝ)
    (hbaseline : |D.sigmaE2 - 1| ≤ baselineError)
    (hreference : ∀ j, ∑ l ∈ W j,
      |LDScore.ldCorr X j l ^ 2 - LDScore.ldCorr C j l ^ 2| * D.sigma2 l ≤
        referenceError j)
    (htail : ∀ j, ∑ l ∈ Finset.univ \ W j,
      LDScore.ldCorr X j l ^ 2 * D.sigma2 l ≤ tailError j) :
    (∀ j, ∫ ω, D.beta j ω ^ 2 ∂μ = perSnpHeritability a τ j) ∧
    (∀ j, ∫ ω, D.chiSq X j ω ∂μ =
      D.sigmaE2 + n * ∑ l, LDScore.ldCorr X j l ^ 2 * perSnpHeritability a τ l) ∧
    (∀ j, |(∫ ω, D.chiSq X j ω ∂μ) - associationPredictor n C W a τ j| ≤
      baselineError + n * (referenceError j + tailError j)) ∧
    (∀ (t : Fin K → ℝ) (j : Fin m), associationPredictor n C W a t j =
      1 + n * ∑ k, t k * StratifiedLDScore.annotLDScore C
        (fun l k => if l ∈ W j then a l k else 0) j k) ∧
    totalHeritability a τhat = ∑ k, τhat k * ∑ j, a j k := by
  have h1 : ∀ j, ∫ ω, D.beta j ω ^ 2 ∂μ = perSnpHeritability a τ j := by
    intro j
    have h : ∫ ω, D.beta j ω * D.beta j ω ∂μ = D.sigma2 j := by
      simpa using D.integral_beta_mul j j
    simp [pow_two, h, hvariance j]
  have hE : ∀ j, ∫ ω, D.chiSq X j ω ∂μ =
      D.sigmaE2 + n * ∑ l, LDScore.ldCorr X j l ^ 2 * D.sigma2 l := by
    intro j
    rw [D.integral_chiSq_of_standardized X hn j hX]
    exact add_comm _ _
  have h2 : ∀ j, ∫ ω, D.chiSq X j ω ∂μ =
      D.sigmaE2 + n * ∑ l, LDScore.ldCorr X j l ^ 2 * perSnpHeritability a τ l := by
    intro j
    simp_rw [hE j, hvariance]
  have h3 : ∀ j, |(∫ ω, D.chiSq X j ω ∂μ) - associationPredictor n C W a τ j| ≤
      baselineError + n * (referenceError j + tailError j) := by
    intro j
    have hsplit : ∑ l, LDScore.ldCorr X j l ^ 2 * D.sigma2 l =
        ∑ l ∈ W j, LDScore.ldCorr X j l ^ 2 * D.sigma2 l +
        ∑ l ∈ Finset.univ \ W j, LDScore.ldCorr X j l ^ 2 * D.sigma2 l := by
      have h := Finset.sum_sdiff (Finset.subset_univ (W j))
        (f := fun l => LDScore.ldCorr X j l ^ 2 * D.sigma2 l)
      exact h.symm.trans (add_comm _ _)
    have hA : |∑ l ∈ W j, (LDScore.ldCorr X j l ^ 2 - LDScore.ldCorr C j l ^ 2) *
        D.sigma2 l| ≤ referenceError j := by
      calc |∑ l ∈ W j, (LDScore.ldCorr X j l ^ 2 - LDScore.ldCorr C j l ^ 2) *
              D.sigma2 l|
          ≤ ∑ l ∈ W j, |(LDScore.ldCorr X j l ^ 2 - LDScore.ldCorr C j l ^ 2) *
              D.sigma2 l| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ l ∈ W j, |LDScore.ldCorr X j l ^ 2 - LDScore.ldCorr C j l ^ 2| *
              D.sigma2 l := by
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [abs_mul, abs_of_nonneg (sigma2_nonneg μ D l)]
        _ ≤ referenceError j := hreference j
    have hBnonneg : 0 ≤ ∑ l ∈ Finset.univ \ W j,
        LDScore.ldCorr X j l ^ 2 * D.sigma2 l :=
      Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) (sigma2_nonneg μ D l)
    have hP : associationPredictor n C W a τ j =
        1 + n * ∑ l ∈ W j, LDScore.ldCorr C j l ^ 2 * D.sigma2 l := by
      unfold associationPredictor
      congr 1
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hvariance l]
    have hAeq : (∑ l ∈ W j, (LDScore.ldCorr X j l ^ 2 - LDScore.ldCorr C j l ^ 2) *
        D.sigma2 l) =
        (∑ l ∈ W j, LDScore.ldCorr X j l ^ 2 * D.sigma2 l) -
        ∑ l ∈ W j, LDScore.ldCorr C j l ^ 2 * D.sigma2 l := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      ring
    have hdiff : (∫ ω, D.chiSq X j ω ∂μ) - associationPredictor n C W a τ j =
        (D.sigmaE2 - 1) + n * ((∑ l ∈ W j, (LDScore.ldCorr X j l ^ 2 -
          LDScore.ldCorr C j l ^ 2) * D.sigma2 l) +
          ∑ l ∈ Finset.univ \ W j, LDScore.ldCorr X j l ^ 2 * D.sigma2 l) := by
      rw [hE j, hP, hsplit, hAeq]
      ring
    have hAB : |(∑ l ∈ W j, (LDScore.ldCorr X j l ^ 2 - LDScore.ldCorr C j l ^ 2) *
        D.sigma2 l) + ∑ l ∈ Finset.univ \ W j,
        LDScore.ldCorr X j l ^ 2 * D.sigma2 l| ≤
        referenceError j + tailError j := by
      calc |(∑ l ∈ W j, (LDScore.ldCorr X j l ^ 2 - LDScore.ldCorr C j l ^ 2) *
              D.sigma2 l) + ∑ l ∈ Finset.univ \ W j,
              LDScore.ldCorr X j l ^ 2 * D.sigma2 l|
          ≤ |∑ l ∈ W j, (LDScore.ldCorr X j l ^ 2 - LDScore.ldCorr C j l ^ 2) *
              D.sigma2 l| + |∑ l ∈ Finset.univ \ W j,
              LDScore.ldCorr X j l ^ 2 * D.sigma2 l| :=
            abs_add_le _ _
        _ = |∑ l ∈ W j, (LDScore.ldCorr X j l ^ 2 - LDScore.ldCorr C j l ^ 2) *
              D.sigma2 l| + ∑ l ∈ Finset.univ \ W j,
              LDScore.ldCorr X j l ^ 2 * D.sigma2 l := by
            rw [abs_of_nonneg hBnonneg]
        _ ≤ referenceError j + tailError j := add_le_add hA (htail j)
    have hnn : |(n : ℝ)| = (n : ℝ) := abs_of_nonneg (Nat.cast_nonneg n)
    calc |(∫ ω, D.chiSq X j ω ∂μ) - associationPredictor n C W a τ j|
        = |(D.sigmaE2 - 1) + n * ((∑ l ∈ W j, (LDScore.ldCorr X j l ^ 2 -
            LDScore.ldCorr C j l ^ 2) * D.sigma2 l) +
            ∑ l ∈ Finset.univ \ W j, LDScore.ldCorr X j l ^ 2 * D.sigma2 l)| := by
          rw [hdiff]
      _ ≤ |D.sigmaE2 - 1| + |n * ((∑ l ∈ W j, (LDScore.ldCorr X j l ^ 2 -
            LDScore.ldCorr C j l ^ 2) * D.sigma2 l) +
            ∑ l ∈ Finset.univ \ W j, LDScore.ldCorr X j l ^ 2 * D.sigma2 l)| :=
          abs_add_le _ _
      _ = |D.sigmaE2 - 1| + n * |(∑ l ∈ W j, (LDScore.ldCorr X j l ^ 2 -
            LDScore.ldCorr C j l ^ 2) * D.sigma2 l) +
            ∑ l ∈ Finset.univ \ W j, LDScore.ldCorr X j l ^ 2 * D.sigma2 l| := by
          rw [abs_mul, hnn]
      _ ≤ baselineError + n * (referenceError j + tailError j) :=
          add_le_add hbaseline (mul_le_mul_of_nonneg_left hAB (Nat.cast_nonneg n))
  have h4 : ∀ (t : Fin K → ℝ) (j : Fin m), associationPredictor n C W a t j =
      1 + n * ∑ k, t k * StratifiedLDScore.annotLDScore C
        (fun l k => if l ∈ W j then a l k else 0) j k := by
    intro t j
    have hW : Finset.univ.filter (fun l : Fin m => l ∈ W j) = W j := by
      ext l
      simp
    simp only [associationPredictor, perSnpHeritability,
      StratifiedLDScore.annotLDScore]
    congr 1
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    conv_lhs => rw [← hW, Finset.sum_filter]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hl : l ∈ W j
    · simp only [ite_eq_left hl]
      ring
    · simp only [ite_eq_right hl, zero_mul, mul_zero]
  have h5 : totalHeritability a τhat = ∑ k, τhat k * ∑ j, a j k := by
    simp only [totalHeritability, perSnpHeritability]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  exact ⟨h1, h2, h3, h4, h5⟩

end WantedExt.Biology.SumHerWanted
