/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.GeneticEffectImpactCorrelation
public import Domains.Biology.StatisticalGenetics.PolygenicRiskScore
public import MathlibExt.Probability.Distributions.StudentT
public import MathlibExt.Probability.FiniteProbability

/-!
# Genetic correlation between traits at the level of predicted expression

A trait is modelled on $n$ individuals as the sum of the effects mediated by the cis-regulated
expression of $k$ genes and of other genetic effects (`traitModel`),
$y = (\sum_i \alpha_i X_i \beta_{GE,i}) + X_{\mathrm{alt}} \beta_{\mathrm{alt}} + \varepsilon$.
For two traits with gene effects $\alpha^{(1)}, \alpha^{(2)}$, `expressionLevelGeneticCorrelation`
gives the expression-level genetic correlation $\rho_{GE}$, the Pearson correlation of the gene
effects across the $k$ genes (`snpCorrelation`, with the genes sampled uniformly), together with
its estimate from per-gene estimates over $M$ genes, the statistic
$\hat\rho \sqrt{(M - 2) / (1 - \hat\rho^2)}$ (`correlationTStatistic`) with Student's $t$ law on
$M - 2$ degrees of freedom as reference law, the two estimates on ascertained gene sets
(`ascertainedCorrelation`) and the Welch statistic comparing them (`welchStatistic`).

The closest model on main is `StatisticalGenetics.ExpressionMediation.phenotype`
(`Domains/Biology/StatisticalGenetics/ExpressionMediatedHeritability.lean`), `Xγ + XBα + ε` for
one randomly sampled individual with one set of markers shared by the mediated and non-mediated
terms; `traitModel` is instead a sample of `n` individuals with one cis-region genotype matrix
per gene and a separate matrix for the non-mediated effects, the form that the in-sample
regression identity below needs.

The per-gene estimate is `geneEffectEstimate`,
$\hat\alpha = \beta_{GE}^\top V \beta_T / \beta_{GE}^\top V \beta_{GE}$. It is the least-squares
slope of the trait on predicted expression $X \beta_{GE}$ when the genotype matrix $X$ of the
cis-region is standardized, $V$ is its in-sample LD matrix and $\beta_T$ are joint SNP effects of
the trait on the region, meaning that $X^\top (y - X \beta_T) = 0$
(`olsSlope_mulVec_eq_geneEffectEstimate`). For positive quadratic forms it is the local
expression–trait correlation $\beta_{GE}^\top V \beta_T / \sqrt{h_{GE} h_T}$ times
$\sqrt{h_T} / \sqrt{h_{GE}}$ (`geneEffectEstimate_eq_mul`).

## Implementation notes

The Pearson correlations reuse `snpCorrelation` of
`Domains/Biology/StatisticalGenetics/GeneticEffectImpactCorrelation.lean`, with its convention that
a zero denominator gives `0`. The in-sample covariance identity is proved from centred
cross-product sums: column sums of a standardized genotype matrix vanish, so predicted expression
has mean zero, and $X^\top X = n V$.
-/

@[expose] public section

namespace Domains.Biology.StatisticalGenetics.ExpressionLevelCorrelation

open Matrix
open MeasureTheory (Measure)
open ProbabilityTheory (studentTMeasure)
open WantedExt.Biology.GeneticEffectImpactCorrelationWanted (snpCorrelation)
open MathlibExt.Biology.StatisticalGenetics.LDScore (IsStandardized ldCorr)
open MathlibExt.Biology.StatisticalGenetics.PolygenicRiskScore (ldMatrix ldMatrix_apply)
open MathlibExt.Probability.FiniteProbability
  (olsSlope sxy sampleMean sxy_eq_sum_mul_sub card_mul_sampleMean)

/-- The trait model on `n` individuals: `y = (∑ i, α i • (X i *ᵥ βGE i)) + Xalt *ᵥ βalt + ε`.
Here `X i` is the genotype matrix of the cis-region of gene `i`, `βGE i` its causal eQTL
effects, so that `X i *ᵥ βGE i` is the cis-regulated expression of gene `i`, `α i` the effect of
that expression on the trait, `Xalt *ᵥ βalt` the genetic effects not mediated by expression and
`ε` the residual. -/
noncomputable def traitModel {n k q : ℕ} {p : Fin k → ℕ}
    (X : (i : Fin k) → Matrix (Fin n) (Fin (p i)) ℝ) (βGE : (i : Fin k) → Fin (p i) → ℝ)
    (α : Fin k → ℝ) (Xalt : Matrix (Fin n) (Fin q) ℝ) (βalt : Fin q → ℝ) (ε : Fin n → ℝ) :
    Fin n → ℝ :=
  (∑ i, α i • (X i *ᵥ βGE i)) + Xalt *ᵥ βalt + ε

/-- The per-gene effect estimate `βGEᵀ V βT / βGEᵀ V βGE` from eQTL effects `βGE`, trait effects
`βT` and an LD matrix `V` of the gene's cis-region; the denominator is the local expression
heritability `V.toQuadraticForm' βGE`. It is `0` when that quadratic form is `0`. -/
noncomputable def geneEffectEstimate {p : ℕ} (V : Matrix (Fin p) (Fin p) ℝ)
    (βGE βT : Fin p → ℝ) : ℝ :=
  βGE ⬝ᵥ (V *ᵥ βT) / V.toQuadraticForm' βGE

/-- The statistic `r √((M - 2) / (1 - r²))` of a correlation estimate `r` over `M` items, referred
to Student's `t` law with `M - 2` degrees of freedom. It is meant for `M ≥ 3` and `|r| < 1`;
otherwise Lean's conventions (`x / 0 = 0`, `√x = 0` for `x ≤ 0`) give a junk value. The same
formula appears inline, for a one-sided p-value, in
`Domains.Biology.StatisticalGenetics.JointPleiotropicEpigenomicPartitioning.pCorr`. -/
noncomputable def correlationTStatistic (M : ℕ) (r : ℝ) : ℝ :=
  r * Real.sqrt (((M : ℝ) - 2) / (1 - r ^ 2))

/-- The Pearson correlation (`snpCorrelation`) of `a` and `b` restricted to the gene set `S`,
the genes of `S` listed in increasing order. -/
noncomputable def ascertainedCorrelation {M : ℕ} (S : Finset (Fin M)) (a b : Fin M → ℝ) : ℝ :=
  snpCorrelation S.card (fun m => a (S.orderEmbOfFin rfl m)) (fun m => b (S.orderEmbOfFin rfl m))

/-- Welch's statistic `(θ₁ - θ₂) / √(s₁² + s₂²)` comparing two estimates `θ₁`, `θ₂` with
standard errors `s₁`, `s₂`. For two sample means with sample variances `v₁`, `v₂` and sizes
`n₁`, `n₂`, the standard errors `s₁² = v₁ / n₁` and `s₂² = v₂ / n₂` give Welch's two-sample
`t` statistic. It is `0` when `s₁² + s₂² = 0`. It is not the pooled two-sample statistic
`ProbabilityTheory.twoSampleTStatistic`, whose denominator uses a pooled variance. Its reference
law (Student's `t` with Welch–Satterthwaite degrees of freedom) is not stated here. -/
noncomputable def welchStatistic (θ₁ θ₂ s₁ s₂ : ℝ) : ℝ :=
  (θ₁ - θ₂) / Real.sqrt (s₁ ^ 2 + s₂ ^ 2)

/-- For `Xᵀ (y - X βT) = 0` and `n ≠ 0`, the sum `∑ i, (X βGE) i * y i` is `n βGEᵀ V βT`
with `V` the in-sample LD matrix of `X`. -/
private theorem sum_mulVec_mul_eq {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ} (hn : (n : ℝ) ≠ 0)
    (βGE βT : Fin p → ℝ) (y : Fin n → ℝ) (hJoint : Xᵀ *ᵥ (y - X *ᵥ βT) = 0) :
    ∑ i, (X *ᵥ βGE) i * y i = (n : ℝ) * (βGE ⬝ᵥ (ldMatrix X *ᵥ βT)) := by
  have hj : ∀ j, ∑ i, X i j * y i = ∑ i, X i j * ∑ k, X i k * βT k := by
    intro j
    have h := congrFun hJoint j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.sub_apply,
      Pi.zero_apply, mul_sub, Finset.sum_sub_distrib, sub_eq_zero] at h
    exact h
  calc ∑ i, (X *ᵥ βGE) i * y i = ∑ i, (∑ j, X i j * βGE j) * y i := rfl
    _ = ∑ j, βGE j * ∑ i, X i j * y i := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ j, βGE j * ∑ i, X i j * ∑ k, X i k * βT k :=
      Finset.sum_congr rfl fun j _ => by rw [hj j]
    _ = ∑ j, βGE j * ∑ k, (∑ i, X i j * X i k) * βT k := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
    _ = (n : ℝ) * ∑ j, βGE j * ∑ k, ldMatrix X j k * βT k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_left_comm]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [ldMatrix_apply, ldCorr]
      field_simp
    _ = (n : ℝ) * (βGE ⬝ᵥ (ldMatrix X *ᵥ βT)) := rfl

/-- **The per-gene estimate is the regression slope of the trait on predicted expression.**
Let `X` be a standardized genotype matrix (`IsStandardized`) of a gene's cis-region on `n`
individuals, `βGE` the gene's eQTL effects and `y` a trait vector, and let `βT` be joint SNP
effects of the trait on the region, in the sense `Xᵀ (y - X βT) = 0` (the residual is orthogonal
to every genotype column). Then the least-squares slope of `y` on predicted expression `X βGE`,
the in-sample covariance divided by the in-sample variance, equals
`geneEffectEstimate (ldMatrix X) βGE βT = βGEᵀ V βT / βGEᵀ V βGE` with `V` the in-sample LD
matrix (both sides are `0` when `βGEᵀ V βGE = 0`, in particular when `n = 0`). -/
theorem olsSlope_mulVec_eq_geneEffectEstimate {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : IsStandardized X) (βGE βT : Fin p → ℝ) (y : Fin n → ℝ)
    (hJoint : Xᵀ *ᵥ (y - X *ᵥ βT) = 0) :
    olsSlope (X *ᵥ βGE) y = geneEffectEstimate (ldMatrix X) βGE βT := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hV : ldMatrix X = 0 := by
      ext j k
      simp [ldMatrix, ldCorr]
    simp [olsSlope, sxy, geneEffectEstimate, hV]
  · have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    have hsum : ∑ i, (X *ᵥ βGE) i = 0 := by
      calc ∑ i, (X *ᵥ βGE) i = ∑ i, ∑ j, X i j * βGE j := rfl
        _ = ∑ j, βGE j * ∑ i, X i j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => mul_comm _ _
        _ = 0 := Finset.sum_eq_zero fun j _ => by rw [(hX j).1, mul_zero]
    have hmean : sampleMean (X *ᵥ βGE) = 0 := by
      have h := card_mul_sampleMean (X *ᵥ βGE)
      rw [hsum, Fintype.card_fin] at h
      exact (mul_eq_zero.1 h).resolve_left hn'
    have hcov : ∀ (z : Fin n → ℝ) (β : Fin p → ℝ), Xᵀ *ᵥ (z - X *ᵥ β) = 0 →
        sxy (X *ᵥ βGE) z = (n : ℝ) * (βGE ⬝ᵥ (ldMatrix X *ᵥ β)) := fun z β h => by
      rw [sxy_eq_sum_mul_sub, hmean, mul_zero, zero_mul, sub_zero]
      exact sum_mulVec_mul_eq hn' βGE β z h
    have hq : (ldMatrix X).toQuadraticForm' βGE = βGE ⬝ᵥ (ldMatrix X *ᵥ βGE) := by
      simp only [Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
        Matrix.toLinearMap₂'_apply']
    rw [olsSlope, hcov y βT hJoint, hcov (X *ᵥ βGE) βGE (by rw [sub_self, Matrix.mulVec_zero]),
      geneEffectEstimate, hq, mul_div_mul_left _ _ hn']

/-- **The per-gene estimate is proportional to the local expression–trait correlation.** If
the local quadratic forms `hGE = βGEᵀ V βGE` and `hT = βTᵀ V βT` are positive, then
`geneEffectEstimate V βGE βT` equals the local correlation `βGEᵀ V βT / √(hGE hT)` (the true
value of `localGeneticCorrelation`) times `√hT / √hGE`. -/
theorem geneEffectEstimate_eq_mul {p : ℕ} (V : Matrix (Fin p) (Fin p) ℝ) (βGE βT : Fin p → ℝ)
    (hGE : 0 < V.toQuadraticForm' βGE) (hT : 0 < V.toQuadraticForm' βT) :
    geneEffectEstimate V βGE βT =
      βGE ⬝ᵥ (V *ᵥ βT) / Real.sqrt (V.toQuadraticForm' βGE * V.toQuadraticForm' βT) *
        (Real.sqrt (V.toQuadraticForm' βT) / Real.sqrt (V.toQuadraticForm' βGE)) := by
  have ha : Real.sqrt (V.toQuadraticForm' βGE) ≠ 0 := (Real.sqrt_pos.2 hGE).ne'
  have hb : Real.sqrt (V.toQuadraticForm' βT) ≠ 0 := (Real.sqrt_pos.2 hT).ne'
  have hsa : Real.sqrt (V.toQuadraticForm' βGE) * Real.sqrt (V.toQuadraticForm' βGE) =
      V.toQuadraticForm' βGE := Real.mul_self_sqrt hGE.le
  rw [geneEffectEstimate, Real.sqrt_mul hGE.le]
  conv_lhs => rw [← hsa]
  field_simp

/-- The values of `expressionLevelGeneticCorrelation`. -/
structure ExpressionCorrelationValues where
  /-- The expression-level genetic correlation `ρ_GE`. -/
  rhoGE : ℝ
  /-- The estimate `ρ̂_GE` over `M` genes. -/
  rhoHat : ℝ
  /-- The statistic `ρ̂ √((M - 2) / (1 - ρ̂²))`. -/
  tStat : ℝ
  /-- The reference law of `tStat`. -/
  nullLaw : Measure ℝ
  /-- The estimate `ρ_{2|1}` on the genes ascertained for trait 1. -/
  rhoTwoGivenOne : ℝ
  /-- The estimate `ρ_{1|2}` on the genes ascertained for trait 2. -/
  rhoOneGivenTwo : ℝ
  /-- Welch's statistic comparing `rhoTwoGivenOne` and `rhoOneGivenTwo`. -/
  welch : ℝ

/-- **Expression-level genetic correlation between two traits, with its estimator.**

Trait `t ∈ {1, 2}` follows the model `traitModel` on its own `nₜ` individuals: standardized
genotype matrices `Xₜ i` of the cis-regions of `k` genes (region `i` has `p i` SNPs), causal
eQTL effects `βGE i` shared by the two traits, gene effects `αₜ`, effects `Xaltₜ *ᵥ βaltₜ` not
mediated by expression and residuals `εₜ`. The expression-level genetic correlation is
`ρ_GE = snpCorrelation k α₁ α₂`, the Pearson correlation of the gene effects across the `k`
genes; it correlates only the expression effects `α`, not total SNP effects.

Estimation. For each trait, gene `i` and joint SNP effects `βT` of the trait on region `i`
(`Xₜ iᵀ (yₜ - Xₜ i βT) = 0`), the regression slope of `yₜ` on predicted expression
`Xₜ i *ᵥ βGE i`, in-sample covariance over in-sample variance, equals
`geneEffectEstimate (ldMatrix (Xₜ i)) (βGE i) βT`, that is `βGEᵀ V βT / h²_local(GE)`; when both
local quadratic forms are positive this equals the local expression–trait correlation times
`√hT / √hGE`. Both identities are derived here. The estimate `ρ̂_GE = snpCorrelation M a₁ a₂`
is the Pearson correlation of the per-gene estimates `aₜ` over `M` genes, which are inputs: in
the method they are standardized estimates for one gene per 1 Mb locus, chosen so that the gene
effects are approximately independent, and their standardization is not fixed here. The statistic
`correlationTStatistic M ρ̂_GE` is referred to `studentTMeasure (M - 2)`; that this is its law
rests on the approximate independence of the gene effects, which is not proved here.

Directional comparison. `ρ_{2|1} = ascertainedCorrelation S₁ a₁ a₂` and
`ρ_{1|2} = ascertainedCorrelation S₂ a₁ a₂` are the estimates on the genes `S₁` ascertained for
trait 1 and `S₂` ascertained for trait 2, both sets taken among the same `M` genes, and
`welchStatistic ρ_{2|1} ρ_{1|2} s₂₁ s₁₂` compares them, with their standard errors `s₂₁`, `s₁₂`
as inputs; the reference law of Welch's statistic (its degrees of freedom) is not stated.
Discriminating the causal models `T₁ → T₂` and `T₂ → T₁` with this comparison (which cannot
exclude a shared pathway driving both traits) is an inference procedure, not a mathematical
claim, and is not stated here.

Source: N. Mancuso, H. Shi, P. Goddard et al., "Integrating gene expression with summary
association statistics to identify genes associated with 30 complex traits", American Journal
of Human Genetics 100 (2017), 473–487, Material and Methods (the subsections on estimating the
genetic correlation of expression and complex traits from summary data and on the genetic
correlation between traits at the level of predicted expression),
https://doi.org/10.1016/j.ajhg.2017.01.031. -/
noncomputable def expressionLevelGeneticCorrelation
    {k n₁ n₂ q₁ q₂ M : ℕ} {p : Fin k → ℕ}
    (X₁ : (i : Fin k) → Matrix (Fin n₁) (Fin (p i)) ℝ)
    (X₂ : (i : Fin k) → Matrix (Fin n₂) (Fin (p i)) ℝ)
    (hX₁ : ∀ i, IsStandardized (X₁ i)) (hX₂ : ∀ i, IsStandardized (X₂ i))
    (βGE : (i : Fin k) → Fin (p i) → ℝ) (α₁ α₂ : Fin k → ℝ)
    (Xalt₁ : Matrix (Fin n₁) (Fin q₁) ℝ) (Xalt₂ : Matrix (Fin n₂) (Fin q₂) ℝ)
    (βalt₁ : Fin q₁ → ℝ) (βalt₂ : Fin q₂ → ℝ) (ε₁ : Fin n₁ → ℝ) (ε₂ : Fin n₂ → ℝ)
    (a₁ a₂ : Fin M → ℝ) (S₁ S₂ : Finset (Fin M)) (s₂₁ s₁₂ : ℝ) :
    let y₁ := traitModel X₁ βGE α₁ Xalt₁ βalt₁ ε₁
    let y₂ := traitModel X₂ βGE α₂ Xalt₂ βalt₂ ε₂
    let rhoHat := snpCorrelation M a₁ a₂
    { r : ExpressionCorrelationValues //
      r.rhoGE = snpCorrelation k α₁ α₂ ∧
      (∀ (i : Fin k) (βT : Fin (p i) → ℝ),
        ((X₁ i)ᵀ *ᵥ (y₁ - X₁ i *ᵥ βT) = 0 →
          olsSlope (X₁ i *ᵥ βGE i) y₁ = geneEffectEstimate (ldMatrix (X₁ i)) (βGE i) βT) ∧
        ((X₂ i)ᵀ *ᵥ (y₂ - X₂ i *ᵥ βT) = 0 →
          olsSlope (X₂ i *ᵥ βGE i) y₂ = geneEffectEstimate (ldMatrix (X₂ i)) (βGE i) βT)) ∧
      (∀ {pᵢ : ℕ} (V : Matrix (Fin pᵢ) (Fin pᵢ) ℝ) (βGEᵢ βT : Fin pᵢ → ℝ),
        0 < V.toQuadraticForm' βGEᵢ → 0 < V.toQuadraticForm' βT →
        geneEffectEstimate V βGEᵢ βT =
          βGEᵢ ⬝ᵥ (V *ᵥ βT) / Real.sqrt (V.toQuadraticForm' βGEᵢ * V.toQuadraticForm' βT) *
            (Real.sqrt (V.toQuadraticForm' βT) / Real.sqrt (V.toQuadraticForm' βGEᵢ))) ∧
      r.rhoHat = rhoHat ∧
      r.tStat = correlationTStatistic M rhoHat ∧
      r.nullLaw = studentTMeasure (M - 2) ∧
      r.rhoTwoGivenOne = ascertainedCorrelation S₁ a₁ a₂ ∧
      r.rhoOneGivenTwo = ascertainedCorrelation S₂ a₁ a₂ ∧
      r.welch = welchStatistic r.rhoTwoGivenOne r.rhoOneGivenTwo s₂₁ s₁₂ } :=
  ⟨{ rhoGE := snpCorrelation k α₁ α₂
     rhoHat := snpCorrelation M a₁ a₂
     tStat := correlationTStatistic M (snpCorrelation M a₁ a₂)
     nullLaw := studentTMeasure (M - 2)
     rhoTwoGivenOne := ascertainedCorrelation S₁ a₁ a₂
     rhoOneGivenTwo := ascertainedCorrelation S₂ a₁ a₂
     welch := welchStatistic (ascertainedCorrelation S₁ a₁ a₂)
       (ascertainedCorrelation S₂ a₁ a₂) s₂₁ s₁₂ },
    rfl,
    fun i βT => ⟨olsSlope_mulVec_eq_geneEffectEstimate (hX₁ i) (βGE i) βT _,
      olsSlope_mulVec_eq_geneEffectEstimate (hX₂ i) (βGE i) βT _⟩,
    fun V βGEᵢ βT hGE hT => geneEffectEstimate_eq_mul V βGEᵢ βT hGE hT,
    rfl, rfl, rfl, rfl, rfl, rfl⟩

end Domains.Biology.StatisticalGenetics.ExpressionLevelCorrelation
