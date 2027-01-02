/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.GREML
public import Domains.Biology.StatisticalGenetics.LDScoreLiability
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Order.Filter.Extr

import CSLibExt.MachineLearning.Regression.LeastSquares
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Order.Compact
import MathlibExt.Probability.FiniteProbability
import MathlibExt.Probability.Moments.CorrelationCauchySchwarz

/-!
# PrediXcan genetically regulated expression association

`WantedExt.Biology.StatisticalGenetics.PrediXcan.prediXcan` constructs a PrediXcan analysis
(`WantedExt.Biology.StatisticalGenetics.PrediXcan.Analysis`) from reference genotypes and
expression, held-out training folds, a nonempty finite list of nonnegative candidate penalties,
GWAS genotypes and phenotypes, and one association method per gene. Its hypotheses also ask for a
nonempty reference sample, nonempty training folds and binary phenotypes for the genes tested by
logistic regression; the construction uses only the penalties and the nonempty list.

For each gene the analysis holds elastic-net fits with α = 1/2 that minimise their objective on
every training fold for every candidate penalty, a penalty minimising the held-out mean squared
error, the minimising full-sample fit at that penalty, minimising LASSO fits for every penalty,
single-marker least-squares fits with an intercept and their marginal scores, the imputed
genetically regulated expression of every GWAS individual, and one association test with null
`{0}`. It also proves the accuracy ceiling, that the squared correlation of the expression with a
function of the genotypes is at most the fraction of expression variance due to the regulated
expression, and the local mixed-model covariance `GRM(Z) σ_local² + I σ_e²`, each under the
hypotheses of `Analysis`.

## Construction

Each elastic-net and LASSO objective is minimised: without penalty it is a least-squares
objective, and with a positive penalty it is continuous and grows at least linearly in the
weights. The cross-validated penalty minimises the held-out error over the finite list, and the
single-marker fits are least-squares fits on an intercept and one marker. For the accuracy
ceiling, the noise is independent of the genotypes, so the covariance of the expression with a
function of the genotypes is that of the genetically regulated expression, and the Cauchy–Schwarz
inequality bounds its square. The local mixed-model covariance follows from the bilinearity of
the covariance and the independence of the genetic and noise effects.

## References

* E. R. Gamazon, H. E. Wheeler, K. P. Shah et al., *A gene-based association method for mapping
  traits using reference transcriptome data*, Nature Genetics 47 (2015), 1091–1098, Methods,
  Equations (1) and (2); author manuscript PMC4552594.
-/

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
  /-- The association procedure. -/
  method : AssociationMethod
  /-- The predictor value of each individual. -/
  predictor : Fin N → ℝ
  /-- The response of each individual. -/
  response : Fin N → ℝ
  /-- The event/censoring indicator of each individual, used by Cox regression. -/
  event : Fin N → Bool
  /-- The null set of values of the test's parameter (the expression coefficient for a
  regression, the population rank correlation for a rank test). -/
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
  /-- The elastic-net weights (α = 1/2) of each gene for each candidate penalty and training
  fold; `foldFits` requires them to minimise the objective on the individuals outside the fold. -/
  foldWeights : Fin G → Fin L → Fin F → Fin M → ℝ
  foldFits : ∀ g l f, IsMinOn
    (elasticNet N M (Finset.univ.filter fun i => fold i ≠ f) X (Y g) (1 / 2) (penalty l))
    Set.univ (foldWeights g l f)
  /-- The selected penalty of each gene; `crossValidated` requires it to minimise the held-out
  mean squared error. -/
  selected : Fin G → Fin L
  crossValidated : ∀ g, IsMinOn
    (fun l => (∑ i, (Y g i - grex M (foldWeights g l (fold i)) (X i)) ^ 2) / N)
    Set.univ (selected g)
  /-- The full-sample elastic-net weights of each gene at its selected penalty (`fullFits`). -/
  weights : Fin G → Fin M → ℝ
  fullFits : ∀ g, IsMinOn
    (elasticNet N M Finset.univ X (Y g) (1 / 2) (penalty (selected g)))
    Set.univ (weights g)
  /-- The LASSO weights (α = 1) of each gene for each candidate penalty, fitted on all reference
  individuals (`lassoFits`). -/
  lassoWeights : Fin G → Fin L → Fin M → ℝ
  lassoFits : ∀ g l, IsMinOn
    (elasticNet N M Finset.univ X (Y g) 1 (penalty l)) Set.univ (lassoWeights g l)
  /-- The intercept of the single-marker least-squares fit of each gene's expression on each
  marker (`marginalFits`). -/
  marginalIntercepts : Fin G → Fin M → ℝ
  /-- The slope of the single-marker least-squares fit of each gene's expression on each marker
  (`marginalFits`). -/
  marginalEffects : Fin G → Fin M → ℝ
  marginalFits : ∀ g k, IsMinOn
    (fun ab : ℝ × ℝ => ∑ i, (Y g i - ab.1 - ab.2 * (X i k).val) ^ 2)
    Set.univ (marginalIntercepts g k, marginalEffects g k)
  /-- The marginal score of each gene for each GWAS individual: the GReX of its genotypes with
  the single-marker slopes as weights (`marginalScoring`). -/
  marginalScores : Fin G → Fin W → ℝ
  marginalScoring : ∀ g i, marginalScores g i = grex M (marginalEffects g) (XGWAS i)
  /-- The imputed GReX of each gene for each GWAS individual, with the full-sample weights
  (`imputation`). -/
  imputed : Fin G → Fin W → ℝ
  imputation : ∀ g i, imputed g i = grex M (weights g) (XGWAS i)
  /-- The association test of each gene: the gene's method, the imputed GReX as predictor, the
  phenotype as response, the GWAS event indicators and the null set `{0}` (`association`). -/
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

end WantedExt.Biology.StatisticalGenetics.PrediXcan

end

public section

open MeasureTheory ProbabilityTheory

namespace WantedExt.Biology.StatisticalGenetics.PrediXcan

section Construction

open Matrix Filter Topology

/- For `0 < α ≤ 1` and a nonnegative penalty, the elastic-net objective has a global minimizer:
without penalty it is a least-squares objective, and with a positive penalty it is continuous
and at least `penalty * α` times the norm of the weights. -/
private theorem exists_isMinOn_elasticNet (N M : ℕ) (s : Finset (Fin N))
    (X : Fin N → Fin M → Fin 3) (Y : Fin N → ℝ) {α penalty : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hp : 0 ≤ penalty) :
    ∃ w₀, IsMinOn (elasticNet N M s X Y α penalty) Set.univ w₀ := by
  rcases hp.eq_or_lt with h0 | hpos
  · subst h0
    classical
    let X' : Matrix (Fin N) (Fin M) ℝ := fun i k => if i ∈ s then ((X i k).val : ℝ) else 0
    let y' : Fin N → ℝ := fun i => if i ∈ s then Y i else 0
    have hrss : ∀ w, Cslib.MachineLearning.LeastSquares.rss X' y' w =
        ∑ i ∈ s, (Y i - grex M w (X i)) ^ 2 := by
      intro w
      rw [Cslib.MachineLearning.LeastSquares.rss_eq_sum]
      have hterm : ∀ i, (y' i - (X' *ᵥ w) i) ^ 2 =
          if i ∈ s then (Y i - grex M w (X i)) ^ 2 else 0 := by
        intro i
        by_cases hi : i ∈ s
        · simp only [y', X', hi, ite_true, Matrix.mulVec, dotProduct, grex]
          congr 2
          exact Finset.sum_congr rfl fun k _ => mul_comm _ _
        · simp [y', X', hi, Matrix.mulVec, dotProduct]
      simp_rw [hterm]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    obtain ⟨θ₀, hθ₀⟩ := Cslib.MachineLearning.LeastSquares.exists_rss_le X' y'
    refine ⟨θ₀, fun w _ => ?_⟩
    simp only [Set.mem_ofPred_eq, elasticNet, zero_mul, add_zero]
    have := hθ₀ w
    rw [hrss, hrss] at this
    exact div_le_div_of_nonneg_right this (by positivity)
  · have hcont : Continuous (elasticNet N M s X Y α penalty) := by
      unfold elasticNet grex
      fun_prop
    refine (hcont.exists_forall_le ?_).imp fun w₀ hw₀ => fun w _ => hw₀ w
    have hlow : ∀ w : Fin M → ℝ, penalty * α * ‖w‖ ≤ elasticNet N M s X Y α penalty w := by
      intro w
      have hnorm : ‖w‖ ≤ ∑ k, |w k| := by
        refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun k _ => abs_nonneg _)).2
          fun i => ?_
        rw [Real.norm_eq_abs]
        exact Finset.single_le_sum (f := fun k => |w k|) (fun k _ => abs_nonneg _)
          (Finset.mem_univ i)
      have hdata : 0 ≤ (∑ i ∈ s, (Y i - grex M w (X i)) ^ 2) / (2 * (s.card : ℝ)) := by
        positivity
      have hridge : 0 ≤ ((1 - α) / 2) * ∑ k, w k ^ 2 :=
        mul_nonneg (by linarith) (Finset.sum_nonneg fun k _ => sq_nonneg _)
      unfold elasticNet
      nlinarith [mul_le_mul_of_nonneg_left hnorm (le_of_lt (mul_pos hpos hα))]
    exact tendsto_atTop_mono hlow
      ((tendsto_norm_cocompact_atTop).const_mul_atTop (mul_pos hpos hα))

end Construction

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
noncomputable def prediXcan (N M G F L W : ℕ)
    (hN : 0 < N) (hL : 0 < L)
    (X : Fin N → Fin M → Fin 3) (Y : Fin G → Fin N → ℝ)
    (fold : Fin N → Fin F)
    (hTrain : ∀ f, (Finset.univ.filter fun i => fold i ≠ f).Nonempty)
    (penalty : Fin L → ℝ) (hPenalty : ∀ l, 0 ≤ penalty l)
    (XGWAS : Fin W → Fin M → Fin 3) (phenotype : Fin W → ℝ)
    (event : Fin W → Bool) (method : Fin G → AssociationMethod)
    (hBinary : ∀ g, method g = .logistic → ∀ i, phenotype i = 0 ∨ phenotype i = 1) :
    Analysis N M G F L W X Y fold penalty XGWAS phenotype event method := by
  classical
  exact
  let cvError : Fin G → (Fin L → Fin F → Fin M → ℝ) → Fin L → ℝ := fun g fw l =>
    (∑ i, (Y g i - grex M (fw l (fold i)) (X i)) ^ 2) / N
  let foldWeights : Fin G → Fin L → Fin F → Fin M → ℝ := fun g l f =>
    (exists_isMinOn_elasticNet N M (Finset.univ.filter fun i => fold i ≠ f) X (Y g)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) (hPenalty l)).choose
  let selected : Fin G → Fin L := fun g =>
    (Finset.exists_min_image Finset.univ (cvError g (foldWeights g))
      ⟨⟨0, hL⟩, Finset.mem_univ _⟩).choose
  let weights : Fin G → Fin M → ℝ := fun g =>
    (exists_isMinOn_elasticNet N M Finset.univ X (Y g) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num) (hPenalty (selected g))).choose
  let lassoWeights : Fin G → Fin L → Fin M → ℝ := fun g l =>
    (exists_isMinOn_elasticNet N M Finset.univ X (Y g) one_pos le_rfl (hPenalty l)).choose
  { foldWeights := foldWeights
    foldFits := fun g l f =>
      (exists_isMinOn_elasticNet N M (Finset.univ.filter fun i => fold i ≠ f) X (Y g)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) (hPenalty l)).choose_spec
    selected := selected
    crossValidated := fun g l _ =>
      (Finset.exists_min_image Finset.univ (cvError g (foldWeights g))
        ⟨⟨0, hL⟩, Finset.mem_univ _⟩).choose_spec.2 l (Finset.mem_univ l)
    weights := weights
    fullFits := fun g =>
      (exists_isMinOn_elasticNet N M Finset.univ X (Y g) (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num) (hPenalty (selected g))).choose_spec
    lassoWeights := lassoWeights
    lassoFits := fun g l =>
      (exists_isMinOn_elasticNet N M Finset.univ X (Y g) one_pos le_rfl (hPenalty l)).choose_spec
    marginalIntercepts := fun g k =>
      MathlibExt.Probability.FiniteProbability.olsIntercept (fun i => ((X i k).val : ℝ)) (Y g)
    marginalEffects := fun g k =>
      MathlibExt.Probability.FiniteProbability.olsSlope (fun i => ((X i k).val : ℝ)) (Y g)
    marginalFits := fun g k ab _ => by
      have h := MathlibExt.Probability.FiniteProbability.rssLine_ols_le
        (fun i => ((X i k).val : ℝ)) (Y g) ab.1 ab.2
      simp only [MathlibExt.Probability.FiniteProbability.rssLine, sub_add_eq_sub_sub] at h
      exact h
    marginalScores := fun g i => grex M
      (fun k =>
        MathlibExt.Probability.FiniteProbability.olsSlope (fun i => ((X i k).val : ℝ)) (Y g))
      (XGWAS i)
    marginalScoring := fun _ _ => rfl
    imputed := fun g i => grex M (weights g) (XGWAS i)
    imputation := fun _ _ => rfl
    tests := fun g => ⟨method g, fun i => grex M (weights g) (XGWAS i), phenotype, event, {0}⟩
    association := fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩
    accuracyCeiling := by
      have _ := hN
      have _ := hTrain
      have _ := hBinary
      intro Ω _ μ _ x w ε expression hx hε hind hexpr hvar predict hpred
      set g : Ω → ℝ := fun ω => grex M w (x ω) with hg
      set h : Ω → ℝ := fun ω => predict (x ω) with hh
      have hgm : Measurable g := (measurable_of_countable (grex M w)).comp hx
      have hbound : ∀ ω, ‖g ω‖ ≤ ∑ k, |w k| * 2 := by
        intro ω
        rw [Real.norm_eq_abs]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        rw [abs_mul, Nat.abs_cast]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_of_lt_succ (x ω k).isLt)
          (abs_nonneg _)
      have hgL : MemLp g 2 μ :=
        MemLp.of_bound hgm.aestronglyMeasurable _ (Filter.Eventually.of_forall hbound)
      -- The covariance of the expression with `h` is that of the regulated expression.
      have hE : μ[expression] = μ[g + ε] :=
        integral_congr_ae (hexpr.mono fun ω hω => by simp [hω, g])
      have hcov₁ : cov[expression, h; μ] = cov[g + ε, h; μ] := by
        simp only [covariance]
        rw [hE]
        exact integral_congr_ae (hexpr.mono fun ω hω => by simp [hω, g])
      have hεh : cov[ε, h; μ] = 0 :=
        (hind.comp (measurable_of_countable predict) measurable_id).symm.covariance_eq_zero hε
          hpred
      have hcov : cov[expression, h; μ] = cov[g, h; μ] := by
        rw [hcov₁, covariance_add_left hgL hε hpred, hεh, add_zero]
      -- The Cauchy–Schwarz inequality for the covariance.
      have hcs : cov[g, h; μ] ^ 2 ≤ Var[g; μ] * Var[h; μ] := by
        have hgc : MemLp (fun ω => g ω - μ[g]) 2 μ := hgL.sub (memLp_const _)
        have hhc : MemLp (fun ω => h ω - μ[h]) 2 μ := hpred.sub (memLp_const _)
        obtain ⟨h₁, h₂, -⟩ := CDIS.cauchy_schwarz hgc hhc
        rw [variance_eq_integral hgL.aemeasurable, variance_eq_integral hpred.aemeasurable]
        have hc : cov[g, h; μ] = ∫ ω, (g ω - μ[g]) * (h ω - μ[h]) ∂μ := rfl
        rw [hc, ← sq_abs]
        calc |∫ ω, (g ω - μ[g]) * (h ω - μ[h]) ∂μ| ^ 2
            ≤ (Real.sqrt ((∫ ω, (g ω - μ[g]) ^ 2 ∂μ) * ∫ ω, (h ω - μ[h]) ^ 2 ∂μ)) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) (h₁.trans h₂) 2
          _ = _ := Real.sq_sqrt (mul_nonneg (integral_nonneg fun _ => sq_nonneg _)
              (integral_nonneg fun _ => sq_nonneg _))
      unfold MathlibExt.Biology.StatisticalGenetics.LDScoreLiability.corrSq
      rw [hcov]
      rcases (variance_nonneg h μ).eq_or_lt with h0 | hpos
      · rw [← h0, mul_zero, div_zero]
        exact div_nonneg (variance_nonneg _ _) hvar.le
      · rw [div_le_div_iff₀ (mul_pos hvar hpos) hvar]
        calc cov[g, h; μ] ^ 2 * Var[expression; μ]
            ≤ Var[g; μ] * Var[h; μ] * Var[expression; μ] :=
              mul_le_mul_of_nonneg_right hcs hvar.le
          _ = Var[g; μ] * (Var[expression; μ] * Var[h; μ]) := by ring
    localCovariance := by
      intro Ω _ μ _ P Z C b genetic noise σLocalSq σNoiseSq _ _ _ hmem hind hgen hnoise i j
      have hGN : ∀ i j, cov[genetic i, noise j; μ] = 0 := fun i j =>
        (hind.comp (measurable_pi_apply i) (measurable_pi_apply j)).covariance_eq_zero
          (hmem i).1 (hmem j).2
      have hNG : ∀ i j, cov[noise i, genetic j; μ] = 0 := fun i j => by
        rw [covariance_comm]
        exact hGN j i
      have hsplit : ∀ i, (fun ω => (∑ p, C i p * b p) + genetic i ω + noise i ω) =
          fun ω => (∑ p, C i p * b p) + (genetic i ω + noise i ω) := fun i => by
        funext ω
        ring
      have hsum : ∀ i, MemLp (fun ω => genetic i ω + noise i ω) 2 μ := fun i =>
        (hmem i).1.add (hmem i).2
      have haddl : ∀ {F G H : Ω → ℝ}, MemLp F 2 μ → MemLp G 2 μ → MemLp H 2 μ →
          cov[fun ω => F ω + G ω, H; μ] = cov[F, H; μ] + cov[G, H; μ] :=
        fun hF hG hH => covariance_add_left hF hG hH
      have haddr : ∀ {F G H : Ω → ℝ}, MemLp F 2 μ → MemLp G 2 μ → MemLp H 2 μ →
          cov[F, fun ω => G ω + H ω; μ] = cov[F, G; μ] + cov[F, H; μ] :=
        fun hF hG hH => covariance_add_right hF hG hH
      rw [hsplit i, hsplit j, covariance_const_add_left ((hsum i).integrable one_le_two),
        covariance_const_add_right ((hsum j).integrable one_le_two),
        haddl (hmem i).1 (hmem i).2 (hsum j), haddr (hmem i).1 (hmem j).1 (hmem j).2,
        haddr (hmem i).2 (hmem j).1 (hmem j).2, hGN, hNG, hgen, hnoise]
      ring }

end WantedExt.Biology.StatisticalGenetics.PrediXcan

end
