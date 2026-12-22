/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.GREML
public import Domains.Biology.StatisticalGenetics.LDScoreLiability
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Order.Filter.Extr

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace WantedExt.Biology.StatisticalGenetics.PrediXcan

/-- The genetically regulated expression `∑ k, w k * x k` of `M` markers, with real weights
`w k` and reference-allele counts `x k ∈ {0, 1, 2}` (Gamazon et al. 2015, Methods, Eq. (2)). -/
def grex (M : ℕ) (w : Fin M → ℝ) (x : Fin M → Fin 3) : ℝ :=
  ∑ k, w k * (x k).val

/-- The elastic-net objective
`(1 / (2 |s|)) ∑ i ∈ s, (Y i - grex M w (X i)) ^ 2 + penalty * ((1 - α) / 2 * ∑ k, w k ^ 2 +
α * ∑ k, |w k|)` on a set `s` of reference individuals, with no intercept. For `s = ∅` the
data term is `0` (`x / 0 = 0`). -/
noncomputable def elasticNet (N M : ℕ) (s : Finset (Fin N))
    (X : Fin N → Fin M → Fin 3) (Y : Fin N → ℝ) (α penalty : ℝ) (w : Fin M → ℝ) : ℝ :=
  (∑ i ∈ s, (Y i - grex M w (X i)) ^ 2) / (2 * (s.card : ℝ)) +
    penalty * (((1 - α) / 2) * ∑ k, w k ^ 2 + α * ∑ k, |w k|)

/-- One of four gene-level association procedures: linear, logistic or Cox regression, or a
rank correlation (Spearman); Gamazon et al. (2015) name these as examples. -/
inductive AssociationMethod
  | linear
  | logistic
  | cox
  | rankCorrelation

/-- An association-test specification on `N` individuals: a method, a predictor value and a
response for each individual, event/censoring indicators used by Cox regression, and a null
set of values of the test's parameter (the expression coefficient for a regression, the
population rank correlation for a rank test). -/
structure AssociationTest (N : ℕ) where
  method : AssociationMethod
  predictor : Fin N → ℝ
  response : Fin N → ℝ
  event : Fin N → Bool
  null : Set ℝ

/-- Data and conditions for a reference-trained, gene-indexed PrediXcan analysis: for each
gene, elastic-net fits with α = 1/2 for every candidate penalty on every training fold (the
folds hold individuals out), the penalty minimising the held-out mean squared error, the
full-sample elastic-net fit at that penalty, LASSO fits (α = 1) for every penalty,
single-marker least-squares fits with intercept and their marginal scores, the imputed GReX of
each GWAS individual, and one association test per gene with null `{0}`.

It also requires two population facts. The accuracy ceiling: for a probability measure,
measurable genotypes `x`, square-integrable noise `ε` independent of `x`, expression equal to
`grex M w x + ε` almost surely and of positive variance, the squared correlation `corrSq` of
the expression with any square-integrable function of the genotypes is at most
`Var(grex M w x) / Var(expression)`. The mixed-model covariance: for a standardized genotype
matrix `Z`, nonnegative `σ_local²` and `σ_e²`, square-integrable genetic and noise effects
that are independent, with genetic covariance `GRM(Z) σ_local²` and uncorrelated noise of
variance `σ_e²`, the response `C b + genetic + noise` has covariance
`GRM(Z) σ_local² + I σ_e²`. -/
structure Analysis (N M G F L W : ℕ)
    (X : Fin N → Fin M → Fin 3) (Y : Fin G → Fin N → ℝ)
    (fold : Fin N → Fin F) (penalty : Fin L → ℝ)
    (XGWAS : Fin W → Fin M → Fin 3) (phenotype : Fin W → ℝ)
    (event : Fin W → Bool) (method : Fin G → AssociationMethod) where
  foldWeights : Fin G → Fin L → Fin F → Fin M → ℝ
  foldFits : ∀ g l f, IsMinOn
    (elasticNet N M (Finset.univ.filter fun i => fold i ≠ f) X (Y g) (1 / 2) (penalty l))
    Set.univ (foldWeights g l f)
  selected : Fin G → Fin L
  crossValidated : ∀ g, IsMinOn
    (fun l => (∑ i, (Y g i - grex M (foldWeights g l (fold i)) (X i)) ^ 2) / N)
    Set.univ (selected g)
  weights : Fin G → Fin M → ℝ
  fullFits : ∀ g, IsMinOn
    (elasticNet N M Finset.univ X (Y g) (1 / 2) (penalty (selected g)))
    Set.univ (weights g)
  lassoWeights : Fin G → Fin L → Fin M → ℝ
  lassoFits : ∀ g l, IsMinOn
    (elasticNet N M Finset.univ X (Y g) 1 (penalty l)) Set.univ (lassoWeights g l)
  marginalIntercepts : Fin G → Fin M → ℝ
  marginalEffects : Fin G → Fin M → ℝ
  marginalFits : ∀ g k, IsMinOn
    (fun ab : ℝ × ℝ => ∑ i, (Y g i - ab.1 - ab.2 * (X i k).val) ^ 2)
    Set.univ (marginalIntercepts g k, marginalEffects g k)
  marginalScores : Fin G → Fin W → ℝ
  marginalScoring : ∀ g i, marginalScores g i = grex M (marginalEffects g) (XGWAS i)
  imputed : Fin G → Fin W → ℝ
  imputation : ∀ g i, imputed g i = grex M (weights g) (XGWAS i)
  tests : Fin G → AssociationTest W
  association : ∀ g, (tests g).method = method g ∧
    (tests g).predictor = imputed g ∧ (tests g).response = phenotype ∧
    (tests g).event = event ∧ (tests g).null = {0}
  accuracyCeiling : ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (x : Ω → Fin M → Fin 3) (w : Fin M → ℝ)
    (ε expression : Ω → ℝ), Measurable x → MemLp ε 2 μ →
    IndepFun x ε μ →
    (∀ᵐ ω ∂μ, expression ω = grex M w (x ω) + ε ω) →
    0 < variance expression μ →
    ∀ (predict : (Fin M → Fin 3) → ℝ), MemLp (fun ω => predict (x ω)) 2 μ →
      MathlibExt.Biology.StatisticalGenetics.LDScoreLiability.corrSq μ expression
          (fun ω => predict (x ω)) ≤
        variance (fun ω => grex M w (x ω)) μ / variance expression μ
  localCovariance : ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (P : ℕ)
    (Z : Matrix (Fin N) (Fin M) ℝ) (C : Matrix (Fin N) (Fin P) ℝ)
    (b : Fin P → ℝ) (genetic noise : Fin N → Ω → ℝ) (σLocalSq σNoiseSq : ℝ),
    MathlibExt.Biology.StatisticalGenetics.LDScore.IsStandardized Z →
    0 ≤ σLocalSq → 0 ≤ σNoiseSq →
    (∀ i, MemLp (genetic i) 2 μ ∧ MemLp (noise i) 2 μ) →
    IndepFun (fun ω i => genetic i ω) (fun ω i => noise i ω) μ →
    (∀ i j, covariance (genetic i) (genetic j) μ =
      MathlibExt.Biology.StatisticalGenetics.GREML.grm Z i j * σLocalSq) →
    (∀ i j, covariance (noise i) (noise j) μ = if i = j then σNoiseSq else 0) →
    ∀ i j, covariance (fun ω => (∑ p, C i p * b p) + genetic i ω + noise i ω)
      (fun ω => (∑ p, C j p * b p) + genetic j ω + noise j ω) μ =
      MathlibExt.Biology.StatisticalGenetics.GREML.grm Z i j * σLocalSq +
        if i = j then σNoiseSq else 0

/-- PrediXcan genetically regulated expression association (Gamazon, Wheeler,
Shah et al., “A gene-based association method for mapping traits using reference
transcriptome data”, Nature Genetics, 2015, doi:10.1038/ng.3367, Methods,
Equations (1) and (2)).

For finite reference and GWAS samples, train elastic-net expression predictors
with mixing parameter α = 0.5, choose λ by held-out cross-validation, impute
GReX from GWAS genotypes without GWAS expression measurements, and specify one
linear, logistic, Cox, or rank-correlation association test per gene.
The additive population model has allele counts in {0,1,2} and non-genetic
noise independent of the complete genotype vector. Its cis-heritability, the
fraction of expression variance due to GReX, bounds population prediction R².
The local mixed model has covariance A_local σ_local² + I σ_e², using the
existing GRM on standardized local SNPs. This covariance model supports
estimating cis-heritability; a finite-sample estimate is not asserted to be an
exact upper bound.

A nonempty reference sample (0 < N), a finite nonempty list of nonnegative candidate
penalties, and nonempty training folds describe the cross-validation inputs.
Measurability, finite second moments, and positive
expression variance make the source's population variance and R² well-defined.
A constant predictor has R² = 0. The association data specify the design and
null, not a particular significance-test calibration. Binary phenotypes are
used for logistic regression and event indicators for Cox regression. LASSO
(α = 1) fits for the candidate penalties and marginal-eQTL scores are also
provided as alternatives to the PrediXcan fit. Marginal eQTL estimates use
single-marker least squares with a fitted intercept. Markers within 1 Mb are
a practical choice, not a mathematical restriction. -/
def_wanted prediXcan (N M G F L W : ℕ)
    (hN : 0 < N) (hL : 0 < L)
    (X : Fin N → Fin M → Fin 3) (Y : Fin G → Fin N → ℝ)
    (fold : Fin N → Fin F)
    (hTrain : ∀ f, (Finset.univ.filter fun i => fold i ≠ f).Nonempty)
    (penalty : Fin L → ℝ) (hPenalty : ∀ l, 0 ≤ penalty l)
    (XGWAS : Fin W → Fin M → Fin 3) (phenotype : Fin W → ℝ)
    (event : Fin W → Bool) (method : Fin G → AssociationMethod)
    (hBinary : ∀ g, method g = .logistic → ∀ i, phenotype i = 0 ∨ phenotype i = 1) :
    Analysis N M G F L W X Y fold penalty XGWAS phenotype event method

end WantedExt.Biology.StatisticalGenetics.PrediXcan
