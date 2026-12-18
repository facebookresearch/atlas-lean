/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.GenomicPrediction
public import Domains.Biology.StatisticalGenetics.LDScoreLiability
public import MathlibExt.Probability.Quantile
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Variance explained by a cross-trait polygenic score

Effects of `m` markers on a first trait are estimated in a training sample, and the estimates are
summed into a polygenic score `Ŝ = ∑ k, β̂ k x k` over the genotypes `x k` of individuals of an
independent target sample, where the score predicts a second trait
`Y₂ = ∑ k, β₂ k x k + E₂` (Dudbridge 2013).

## The model

* **Effects and estimates** (`CrossTraitPRSModel`), on a measure space `(Ω, μ)` (a probability
  space in the main results): the effect-estimate model `PRSModel` of the first trait (effects
  `β k`, estimation errors `e k`, estimates `β̂ k = β k + e k`, raw second moments
  `∫ β k β l = (h² / m) [k = l]`, `∫ e k e l = s² [k = l]`, `∫ β k e l = 0`), and effects `β₂ k`
  on the second trait with `∫ β k β₂ k = σ₁₂` and `∫ e k β₂ k = 0`. For a probability measure and
  mean-zero effects and errors these are the variances `σ₁² = h² / m` and `s²`, the covariance
  `σ₁₂` and the zero-covariance conditions that the cited model's independence assumptions give.
* **Target sample**, on a probability space `(Ξ, ν)`: genotypes `x k` with raw second moments
  `∫ x j x k = [j = k]` (standardized, uncorrelated markers when they have mean zero) and an
  error `E₂`. The joint law is the product `μ ⊗ ν`, so the target sample is independent of the
  effects and of the estimates. The error need not be uncorrelated with the genotypes; the cited
  model takes it independent of them.
* `polygenicScore w x (ω, ξ) = ∑ k, w k ω * x k ξ`; variances and covariances are Mathlib's
  `Var[·; μ.prod ν]` and `cov[·, ·; μ.prod ν]`, and `R²` is the squared correlation
  `LDScoreLiability.corrSq` under `μ ⊗ ν`.

## Main results

* `CrossTraitPRSModel.corrSq_polygenicScore_of_s2`: with `s² = 1 / n₁` and `𝔼[β̂ k] = 0`,
  `Var(Ŝ) = m (σ₁² + 1 / n₁)`, `cov(Ŝ, Y₂) = m σ₁₂`,
  `R² = m σ₁₂² / ((σ₁² + 1 / n₁) Var(Y₂))`; for the same standardized trait (`σ₁₂ = σ₁²`,
  `Var(Y₂) = 1`) `R² = h⁴ / (h² + m / n₁) = h² · n₁ h² / (n₁ h² + m)`, which is `h²` times the
  squared accuracy `PRSModel.accuracySq` of the first trait's model
  (`PRSModel.accuracySq_eq_of_s2`); `R²`, and with it the power of the association test
  (`associationPower`), is unchanged when every estimate is multiplied by one nonzero factor `A`;
  and the mean squared error `M(A) = ∫ (A β̂ k - β k)²` satisfies
  `M(A) - M(1) = (A - 1) ((A + 1) (σ₁² + 1 / n₁) - 2 σ₁²)`, is below `M(1)` exactly for
  `(σ₁² - 1 / n₁) / (σ₁² + 1 / n₁) < A < 1`, is smallest at `A = σ₁² / (σ₁² + 1 / n₁)` with
  value `σ₁² (1 / n₁) / (σ₁² + 1 / n₁)`, and `M(2) - M(1) = σ₁² + 3 / n₁`.

## Implementation notes

`variance_polygenicScore` and `covariance_polygenicScore` compute the moments for any
square-integrable mean-zero weights: by Fubini's theorem and
`GenomicPrediction.integral_score_mul_score`, the inner integral over the target sample is the
dot product of the weights, so `Var(Ŝ)` is `𝔼[β̂ᵀ β̂]`, given by `PRSModel.integral_betaHat_sq`.
The cross term of the error vanishes because `𝔼[β̂ k] = 0`. Under the product law the moment
formulas hold exactly; the cited paper states them as approximations for finitely many markers
that become equalities as the number of markers grows. The power of the association test
(`associationPower`) depends on the score only through `R²`. The cited paper states the unchanged
power and correlation for its posterior-mean factor; for every nonzero factor `R²` and the power
are unchanged, while the correlation changes sign when the factor is negative. The factor
`σ₁² / (σ₁² + 1 / n₁)` minimizes the mean squared error; that it is the posterior-mean factor under
a normal prior, as in the cited paper, is not treated here.

## References

* [F. Dudbridge, *Power and Predictive Accuracy of Polygenic Risk Scores*][dudbridge2013power]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open MathlibExt.Biology.StatisticalGenetics.GenomicPrediction (PRSModel integral_score_mul_score)
open MathlibExt.Biology.StatisticalGenetics.LDScoreLiability (corrSq)

namespace Domains.Biology.StatisticalGenetics.CrossTraitPolygenicScore

variable {Ω Ξ : Type*} {mΩ : MeasurableSpace Ω} {mΞ : MeasurableSpace Ξ} {m : ℕ}

/-! ### The model -/

/-- **Cross-trait effect-estimate model.** Let $(\Omega, \mu)$ be a measure space and $m$ a
natural number (the number of markers). The model consists of an effect-estimate model of a first
trait, that is, real numbers $h^2$ and $s^2$ and square-integrable real functions
$\beta_1, \dots, \beta_m$ (the effects) and $e_1, \dots, e_m$ (the estimation errors) on
$\Omega$ with $\int \beta_k \beta_l \, d\mu = h^2/m$ if $k = l$ and $0$ otherwise,
$\int e_k e_l \, d\mu = s^2$ if $k = l$ and $0$ otherwise, and $\int \beta_k e_l \, d\mu = 0$
for all $k, l$, the estimates being $\hat\beta_k = \beta_k + e_k$; together with a real number
$\sigma_{12}$ and square-integrable real functions $\beta_{2,1}, \dots, \beta_{2,m}$ on $\Omega$
(the effects on a second trait) with $\int \beta_k \beta_{2,k} \, d\mu = \sigma_{12}$ and
$\int e_k \beta_{2,k} \, d\mu = 0$ for every $k$. When $\mu$ is a probability measure and the
effects and errors have mean zero, these integrals are variances and covariances.

Source: introduced here, for the quantitative model of
[F. Dudbridge, *Power and Predictive Accuracy of Polygenic Risk Scores* (Methods, Quantitative
model and Linear regression)][dudbridge2013power], in which the effects of each marker on the two
traits are random over markers with mean zero, variances $\sigma_1^2$, $\sigma_2^2$ and covariance
$\sigma_{12}$, and their estimates on the first trait have sampling errors of variance
approximately $1/n_1$ that are uncorrelated with the effects. -/
structure CrossTraitPRSModel (μ : Measure Ω) (m : ℕ) extends PRSModel μ m where
  /-- The cross moment `σ₁₂` of the effects of one marker on the two traits. -/
  sigma12 : ℝ
  /-- Random per-marker effects on the second trait. -/
  beta2 : Fin m → Ω → ℝ
  /-- The effects on the second trait are square integrable. -/
  memLp_beta2 : ∀ k, MemLp (beta2 k) 2 μ
  /-- `∫ β k β₂ k = σ₁₂`. -/
  integral_beta_mul_beta2 : ∀ k, ∫ ω, beta k ω * beta2 k ω ∂μ = sigma12
  /-- Each marker's estimation error is orthogonal to its effect on the second trait:
  `∫ e k β₂ k = 0`. -/
  integral_err_mul_beta2 : ∀ k, ∫ ω, err k ω * beta2 k ω ∂μ = 0

/-- **Polygenic score of a target individual.** For real functions $w_1, \dots, w_m$ on a set
$\Omega$ (the weights) and $x_1, \dots, x_m$ on a set $\Xi$ (the genotypes of a target
individual), the function $(\omega, \xi) \mapsto \sum_{k=1}^m w_k(\omega)\, x_k(\xi)$ on
$\Omega \times \Xi$.

Source: introduced here, for the polygenic score $\sum_i \hat\beta_{i1} G_i$ of
[F. Dudbridge, *Power and Predictive Accuracy of Polygenic Risk Scores* (Methods, Quantitative
model)][dudbridge2013power], whose weights are the effects estimated in the training sample. -/
def polygenicScore (w : Fin m → Ω → ℝ) (x : Fin m → Ξ → ℝ) (z : Ω × Ξ) : ℝ :=
  ∑ k, w k z.1 * x k z.2

/-- **Asymptotic power of the association test of a score.** For a natural number $n_2$ (the size
of the target sample) and real numbers $\alpha$ (the significance level) and $R^2$ (the
coefficient of determination of the score on the trait), the value
$1 - \Phi(\Phi^{-1}(1 - \alpha/2) - \sqrt{\lambda}) + \Phi(\Phi^{-1}(\alpha/2) - \sqrt{\lambda})$
with $\lambda = n_2 R^2/(1 - R^2)$, where $\Phi$ is the standard normal distribution function and
$\Phi^{-1}(u)$ is its quantile $\inf \lbrace x : u \le \Phi(x) \rbrace$ for $0 < u < 1$ and $0$
otherwise; $x/0$ is read as $0$ and the square root of a negative number as $0$.

Source: [F. Dudbridge, *Power and Predictive Accuracy of Polygenic Risk Scores* (Results,
Analytic power and accuracy, (4) and (5))][dudbridge2013power], where $\lambda$ is the
noncentrality of the one-degree-of-freedom chi-squared test of association of the score with the
trait in a target sample of size $n_2$ and the value is the power of its two-tailed test at level
$\alpha$. -/
noncomputable def associationPower (n₂ : ℕ) (α R2 : ℝ) : ℝ :=
  1 - cdf (gaussianReal 0 1) (cdfQuantile (gaussianReal 0 1) (1 - α / 2) - √(n₂ * R2 / (1 - R2))) +
    cdf (gaussianReal 0 1) (cdfQuantile (gaussianReal 0 1) (α / 2) - √(n₂ * R2 / (1 - R2)))

/-! ### Moments of a score under the product law -/

section Moments

variable {μ : Measure Ω} {ν : Measure Ξ}

private theorem memLp_fst_mul_snd [IsFiniteMeasure μ] [IsFiniteMeasure ν] {f : Ω → ℝ}
    {g : Ξ → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 ν) :
    MemLp (fun z : Ω × Ξ => f z.1 * g z.2) 2 (μ.prod ν) := by
  have hm : AEStronglyMeasurable (fun z : Ω × Ξ => f z.1 * g z.2) (μ.prod ν) :=
    (hf.comp_fst ν).aestronglyMeasurable.mul (hg.comp_snd μ).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq hm).2 ?_
  simpa only [mul_pow] using hf.integrable_sq.mul_prod hg.integrable_sq

theorem memLp_polygenicScore [IsFiniteMeasure μ] [IsFiniteMeasure ν] {w : Fin m → Ω → ℝ}
    {x : Fin m → Ξ → ℝ} (hw : ∀ k, MemLp (w k) 2 μ) (hx : ∀ k, MemLp (x k) 2 ν) :
    MemLp (polygenicScore w x) 2 (μ.prod ν) :=
  memLp_finsetSum Finset.univ fun k _ => memLp_fst_mul_snd (hw k) (hx k)

theorem integral_polygenicScore [IsFiniteMeasure μ] [IsFiniteMeasure ν] {w : Fin m → Ω → ℝ}
    {x : Fin m → Ξ → ℝ} (hw : ∀ k, MemLp (w k) 2 μ) (hx : ∀ k, MemLp (x k) 2 ν) :
    ∫ z, polygenicScore w x z ∂(μ.prod ν) = ∑ k, (∫ ω, w k ω ∂μ) * ∫ ξ, x k ξ ∂ν := by
  unfold polygenicScore
  rw [integral_finsetSum _ fun k _ =>
    ((hw k).integrable one_le_two).mul_prod ((hx k).integrable one_le_two)]
  exact Finset.sum_congr rfl fun k _ => integral_prod_mul (w k) (x k)

-- For square-integrable mean-zero weights and target genotypes with `∫ x j x k = [j = k]`, the
-- variance of the score under the product law is `∫ ∑ k, w k ²`.
theorem variance_polygenicScore [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {w : Fin m → Ω → ℝ} {x : Fin m → Ξ → ℝ} (hw : ∀ k, MemLp (w k) 2 μ)
    (hw0 : ∀ k, ∫ ω, w k ω ∂μ = 0) (hx : ∀ k, MemLp (x k) 2 ν)
    (hxx : ∀ j k, ∫ ξ, x j ξ * x k ξ ∂ν = if j = k then 1 else 0) :
    Var[polygenicScore w x; μ.prod ν] = ∫ ω, ∑ k, w k ω ^ 2 ∂μ := by
  have hS := memLp_polygenicScore hw hx
  have h0 : ∫ z, polygenicScore w x z ∂(μ.prod ν) = 0 := by
    simp [integral_polygenicScore hw hx, hw0]
  rw [variance_of_integral_eq_zero hS.aemeasurable h0, integral_prod _ hS.integrable_sq]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only [polygenicScore, sq]
  exact integral_score_mul_score x hx hxx (fun k => w k ω) (fun k => w k ω)

-- For square-integrable weights `w` with mean zero and `w'`, target genotypes with
-- `∫ x j x k = [j = k]` and a square-integrable target error `e`, the covariance under the
-- product law of the score of `w` and the trait `∑ k, w' k x k + e` is `∫ ∑ k, w k w' k`.
theorem covariance_polygenicScore [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {w w' : Fin m → Ω → ℝ} {x : Fin m → Ξ → ℝ} {e : Ξ → ℝ} (hw : ∀ k, MemLp (w k) 2 μ)
    (hw0 : ∀ k, ∫ ω, w k ω ∂μ = 0) (hw' : ∀ k, MemLp (w' k) 2 μ) (hx : ∀ k, MemLp (x k) 2 ν)
    (hxx : ∀ j k, ∫ ξ, x j ξ * x k ξ ∂ν = if j = k then 1 else 0) (he : MemLp e 2 ν) :
    cov[polygenicScore w x, fun z => polygenicScore w' x z + e z.2; μ.prod ν] =
      ∫ ω, ∑ k, w k ω * w' k ω ∂μ := by
  have hS := memLp_polygenicScore hw hx
  have hY : MemLp (fun z : Ω × Ξ => polygenicScore w' x z + e z.2) 2 (μ.prod ν) :=
    (memLp_polygenicScore hw' hx).add (he.comp_snd μ)
  have h0 : ∫ z, polygenicScore w x z ∂(μ.prod ν) = 0 := by
    simp [integral_polygenicScore hw hx, hw0]
  rw [covariance_eq_sub hS hY, h0, zero_mul, sub_zero, integral_prod _ (hS.integrable_mul hY)]
  have hin (ω : Ω) :
      ∫ ξ, (polygenicScore w x * fun z => polygenicScore w' x z + e z.2) (ω, ξ) ∂ν =
        ∑ k, w k ω * w' k ω + ∑ k, w k ω * ∫ ξ, x k ξ * e ξ ∂ν := by
    have h1 : Integrable (fun ξ => (∑ k, w k ω * x k ξ) * ∑ k, w' k ω * x k ξ) ν :=
      (memLp_finsetSum _ fun k _ => (hx k).const_mul (w k ω)).integrable_mul
        (memLp_finsetSum _ fun k _ => (hx k).const_mul (w' k ω))
    have h2 (k : Fin m) : Integrable (fun ξ => w k ω * (x k ξ * e ξ)) ν :=
      ((hx k).integrable_mul he).const_mul _
    have hsplit : (fun ξ => (polygenicScore w x * fun z => polygenicScore w' x z + e z.2) (ω, ξ)) =
        fun ξ => (∑ k, w k ω * x k ξ) * (∑ k, w' k ω * x k ξ) + ∑ k, w k ω * (x k ξ * e ξ) := by
      funext ξ
      simp only [Pi.mul_apply, polygenicScore]
      rw [mul_add]
      congr 1
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hsplit, integral_add h1 (integrable_finsetSum _ fun k _ => h2 k),
      integral_score_mul_score x hx hxx, integral_finsetSum _ fun k _ => h2 k]
    simp_rw [integral_const_mul]
  simp_rw [hin]
  have hA : Integrable (fun ω => ∑ k, w k ω * w' k ω) μ :=
    integrable_finsetSum _ fun k _ => (hw k).integrable_mul (hw' k)
  have hB (k : Fin m) : Integrable (fun ω => w k ω * ∫ ξ, x k ξ * e ξ ∂ν) μ :=
    ((hw k).integrable one_le_two).mul_const _
  rw [integral_add hA (integrable_finsetSum _ fun k _ => hB k),
    integral_finsetSum _ fun k _ => hB k]
  simp [integral_mul_const, hw0]

end Moments

/-! ### Shrinking the score by a common factor -/

private theorem polygenicScore_const_mul (A : ℝ) (w : Fin m → Ω → ℝ) (x : Fin m → Ξ → ℝ) :
    polygenicScore (fun k ω => A * w k ω) x = fun z => A * polygenicScore w x z := by
  funext z
  simp only [polygenicScore, Finset.mul_sum, mul_assoc]

private theorem corrSq_const_mul_left {α : Type*} {mα : MeasurableSpace α} (ρ : Measure α)
    {A : ℝ} (hA : A ≠ 0) (X Y : α → ℝ) :
    corrSq ρ (fun z => A * X z) Y = corrSq ρ X Y := by
  rw [corrSq, corrSq, covariance_const_mul_left, variance_const_mul, mul_pow, mul_assoc,
    mul_div_mul_left _ _ (pow_ne_zero 2 hA)]

-- For an effect-estimate model, a real factor `A` and a marker `k`,
-- `∫ (A β̂ k - β k)² = (A - 1)² (h² / m) + A² s²`.
theorem integral_mul_betaHat_sub_beta_sq {μ : Measure Ω} (P : PRSModel μ m) (A : ℝ)
    (k : Fin m) :
    ∫ ω, (A * P.betaHat k ω - P.beta k ω) ^ 2 ∂μ = (A - 1) ^ 2 * (P.h2 / m) + A ^ 2 * P.s2 := by
  have h1 : Integrable (fun ω => P.beta k ω * P.beta k ω) μ :=
    (P.memLp_beta k).integrable_mul (P.memLp_beta k)
  have h2 : Integrable (fun ω => P.beta k ω * P.err k ω) μ :=
    (P.memLp_beta k).integrable_mul (P.memLp_err k)
  have h3 : Integrable (fun ω => P.err k ω * P.err k ω) μ :=
    (P.memLp_err k).integrable_mul (P.memLp_err k)
  have hexp : (fun ω => (A * P.betaHat k ω - P.beta k ω) ^ 2) = fun ω =>
      (A - 1) ^ 2 * (P.beta k ω * P.beta k ω) + 2 * A * (A - 1) * (P.beta k ω * P.err k ω) +
        A ^ 2 * (P.err k ω * P.err k ω) := by
    funext ω
    simp only [PRSModel.betaHat]
    ring
  have i1 : Integrable (fun ω => (A - 1) ^ 2 * (P.beta k ω * P.beta k ω)) μ := h1.const_mul _
  have i2 : Integrable (fun ω => 2 * A * (A - 1) * (P.beta k ω * P.err k ω)) μ := h2.const_mul _
  have i3 : Integrable (fun ω => A ^ 2 * (P.err k ω * P.err k ω)) μ := h3.const_mul _
  have i12 : Integrable (fun ω => (A - 1) ^ 2 * (P.beta k ω * P.beta k ω) +
      2 * A * (A - 1) * (P.beta k ω * P.err k ω)) μ := i1.add i2
  rw [hexp, integral_add i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul,
    integral_const_mul, P.integral_beta_mul, P.integral_beta_mul_err, P.integral_err_mul]
  simp

namespace CrossTraitPRSModel

variable {μ : Measure Ω} {ν : Measure Ξ} (D : CrossTraitPRSModel μ m)

theorem variance_polygenicScore_betaHat [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hmean : ∀ k, ∫ ω, D.betaHat k ω ∂μ = 0) {x : Fin m → Ξ → ℝ} (hx : ∀ k, MemLp (x k) 2 ν)
    (hxx : ∀ j k, ∫ ξ, x j ξ * x k ξ ∂ν = if j = k then 1 else 0) :
    Var[polygenicScore D.betaHat x; μ.prod ν] = m * (D.h2 / m + D.s2) := by
  have hβh : ∀ k, MemLp (D.betaHat k) 2 μ := fun k => (D.memLp_beta k).add (D.memLp_err k)
  rw [variance_polygenicScore hβh hmean hx hxx]
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · rw [D.integral_betaHat_sq hm]
    have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    field_simp

theorem covariance_polygenicScore_betaHat [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hmean : ∀ k, ∫ ω, D.betaHat k ω ∂μ = 0) {x : Fin m → Ξ → ℝ} (hx : ∀ k, MemLp (x k) 2 ν)
    (hxx : ∀ j k, ∫ ξ, x j ξ * x k ξ ∂ν = if j = k then 1 else 0) {e : Ξ → ℝ}
    (he : MemLp e 2 ν) :
    cov[polygenicScore D.betaHat x, fun z => polygenicScore D.beta2 x z + e z.2; μ.prod ν] =
      m * D.sigma12 := by
  have hβh : ∀ k, MemLp (D.betaHat k) 2 μ := fun k => (D.memLp_beta k).add (D.memLp_err k)
  rw [covariance_polygenicScore hβh hmean D.memLp_beta2 hx hxx he]
  have h (k : Fin m) : ∫ ω, D.betaHat k ω * D.beta2 k ω ∂μ = D.sigma12 := by
    have hsplit : (fun ω => D.betaHat k ω * D.beta2 k ω) =
        fun ω => D.beta k ω * D.beta2 k ω + D.err k ω * D.beta2 k ω := by
      funext ω
      simp only [PRSModel.betaHat]
      ring
    have h1 : Integrable (fun ω => D.beta k ω * D.beta2 k ω) μ :=
      (D.memLp_beta k).integrable_mul (D.memLp_beta2 k)
    have h2 : Integrable (fun ω => D.err k ω * D.beta2 k ω) μ :=
      (D.memLp_err k).integrable_mul (D.memLp_beta2 k)
    rw [hsplit, integral_add h1 h2, D.integral_beta_mul_beta2, D.integral_err_mul_beta2,
      add_zero]
  have hi (k : Fin m) : Integrable (fun ω => D.betaHat k ω * D.beta2 k ω) μ :=
    (hβh k).integrable_mul (D.memLp_beta2 k)
  rw [integral_finsetSum _ fun k _ => hi k]
  simp [h]

theorem corrSq_polygenicScore_betaHat [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hmean : ∀ k, ∫ ω, D.betaHat k ω ∂μ = 0) {x : Fin m → Ξ → ℝ} (hx : ∀ k, MemLp (x k) 2 ν)
    (hxx : ∀ j k, ∫ ξ, x j ξ * x k ξ ∂ν = if j = k then 1 else 0) {e : Ξ → ℝ}
    (he : MemLp e 2 ν) :
    corrSq (μ.prod ν) (polygenicScore D.betaHat x) (fun z => polygenicScore D.beta2 x z + e z.2) =
      m * D.sigma12 ^ 2 /
        ((D.h2 / m + D.s2) * Var[fun z => polygenicScore D.beta2 x z + e z.2; μ.prod ν]) := by
  rw [corrSq, D.covariance_polygenicScore_betaHat hmean hx hxx he,
    D.variance_polygenicScore_betaHat hmean hx hxx]
  rcases eq_or_ne (m : ℝ) 0 with hm | hm
  · simp [hm]
  · have hnum : ((m : ℝ) * D.sigma12) ^ 2 = m * (m * D.sigma12 ^ 2) := by ring
    rw [hnum, mul_assoc, mul_div_mul_left _ _ hm]

/-- **Cross-trait polygenic-score R², the same-trait case and common shrinkage.** Let
$(\Omega, \mu)$ and $(\Xi, \nu)$ be probability spaces and $m \ge 1$ a natural number. Let $D$
be a cross-trait effect-estimate model on $(\Omega, \mu)$ with $m$ markers: real numbers $h^2$,
$s^2$ and $\sigma_{12}$ and square-integrable real functions $\beta_k$, $e_k$ and $\beta_{2,k}$
($k = 1, \dots, m$) on $\Omega$ with $\int \beta_k \beta_l \, d\mu = h^2/m$ if $k = l$ and $0$
otherwise, $\int e_k e_l \, d\mu = s^2$ if $k = l$ and $0$ otherwise,
$\int \beta_k e_l \, d\mu = 0$, $\int \beta_k \beta_{2,k} \, d\mu = \sigma_{12}$ and
$\int e_k \beta_{2,k} \, d\mu = 0$, with estimates $\hat\beta_k = \beta_k + e_k$; write
$\sigma_1^2 = h^2/m$. Let $n_1 \ge 1$ be a natural
number with $s^2 = 1/n_1$, and suppose $\int \hat\beta_k \, d\mu = 0$ for every $k$. Let
$x_1, \dots, x_m$ and $E_2$ be square-integrable real functions on $\Xi$ with
$\int x_j x_k \, d\nu = 1$ if $j = k$ and $0$ otherwise. On $\Omega \times \Xi$, under the product
measure $\mu \otimes \nu$, let $\hat S(\omega, \xi) = \sum_k \hat\beta_k(\omega) x_k(\xi)$ and
$Y_2(\omega, \xi) = \sum_k \beta_{2,k}(\omega) x_k(\xi) + E_2(\xi)$, and for functions $S$, $Y$
let $R^2(S, Y) = \operatorname{cov}(S, Y)^2 / (\operatorname{Var}(S) \operatorname{Var}(Y))$. Here
and below, a quotient is read as $0$ when its denominator is $0$. Then:

1. $\operatorname{Var}(\hat S) = m(\sigma_1^2 + 1/n_1)$,
   $\operatorname{cov}(\hat S, Y_2) = m\sigma_{12}$ and
   $R^2(\hat S, Y_2) = m\sigma_{12}^2 / ((\sigma_1^2 + 1/n_1)\operatorname{Var}(Y_2))$;
2. if $\sigma_{12} = \sigma_1^2$ and $\operatorname{Var}(Y_2) = 1$, then $R^2(\hat S, Y_2)$ equals
   $h^4/(h^2 + m/n_1)$, equals $h^2 \cdot n_1 h^2/(n_1 h^2 + m)$, and equals $h^2 r_g^2$, where
   $r_g^2 = a^2/(b c)$ is the squared accuracy of the first trait's effect-estimate model, with
   $a = \int \sum_k \beta_k \hat\beta_k \, d\mu$, $b = \int \sum_k \beta_k^2 \, d\mu$ and
   $c = \int \sum_k \hat\beta_k^2 \, d\mu$;
3. for every real $A \ne 0$, the score $\sum_k A\hat\beta_k(\omega) x_k(\xi)$ has the same $R^2$
   with $Y_2$ as $\hat S$, and the same asymptotic power
   $1 - \Phi(c_+ - \sqrt{\lambda}) + \Phi(c_- - \sqrt{\lambda})$ of the association test for every
   target sample size $n_2$ and level $\alpha$, where $c_+ = \Phi^{-1}(1 - \alpha/2)$,
   $c_- = \Phi^{-1}(\alpha/2)$ and $\lambda = n_2 R^2/(1 - R^2)$ ($\Phi$ the standard normal
   distribution function, $\Phi^{-1}(u)$ its quantile for $0 < u < 1$ and $0$ otherwise, and the
   square root of a negative number read as $0$);
4. for every $k$, writing $M(A) = \int (A\hat\beta_k - \beta_k)^2 \, d\mu$ for real $A$ and
   $A^* = \sigma_1^2/(\sigma_1^2 + 1/n_1)$:
   $M(A) - M(1) = (A - 1)((A + 1)(\sigma_1^2 + 1/n_1) - 2\sigma_1^2)$ for every $A$;
   $M(A) < M(1)$ if and only if
   $(\sigma_1^2 - 1/n_1)/(\sigma_1^2 + 1/n_1) < A < 1$; $M(A^*) \le M(A)$ for every $A$;
   $M(A^*) = \sigma_1^2 (1/n_1)/(\sigma_1^2 + 1/n_1)$; and $M(2) - M(1) = \sigma_1^2 + 3/n_1$.

Source: [F. Dudbridge, *Power and Predictive Accuracy of Polygenic Risk Scores* (Results, (2),
(4) and (5); Methods, Quantitative model, (7), Linear regression and Shrinkage
estimation)][dudbridge2013power], where the markers are independent and standardised, the errors
of the traits are independent of the markers, the effects are random over markers with mean zero,
the estimation errors have variance approximately $1/n_1$, the moment formulas of (7) are stated
as approximations for finitely many markers that become equalities as the number of markers
grows, and the unchanged power and correlation of claim 3 are stated for the posterior-mean factor
$\sigma_1^2/(\sigma_1^2 + 1/n_1)$ of a normal prior; claim 3 for every other factor and the
per-marker mean squared errors of claim 4 are derived here. -/
theorem corrSq_polygenicScore_of_s2 [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hm : m ≠ 0) {n₁ : ℕ} (hn₁ : n₁ ≠ 0) (hs : D.s2 = 1 / n₁)
    (hmean : ∀ k, ∫ ω, D.betaHat k ω ∂μ = 0) {x : Fin m → Ξ → ℝ} (hx : ∀ k, MemLp (x k) 2 ν)
    (hxx : ∀ j k, ∫ ξ, x j ξ * x k ξ ∂ν = if j = k then 1 else 0) {e : Ξ → ℝ}
    (he : MemLp e 2 ν) :
    Var[polygenicScore D.betaHat x; μ.prod ν] = m * (D.h2 / m + 1 / n₁) ∧
    cov[polygenicScore D.betaHat x, fun z => polygenicScore D.beta2 x z + e z.2; μ.prod ν] =
      m * D.sigma12 ∧
    corrSq (μ.prod ν) (polygenicScore D.betaHat x) (fun z => polygenicScore D.beta2 x z + e z.2) =
      m * D.sigma12 ^ 2 /
        ((D.h2 / m + 1 / n₁) * Var[fun z => polygenicScore D.beta2 x z + e z.2; μ.prod ν]) ∧
    (D.sigma12 = D.h2 / m → Var[fun z => polygenicScore D.beta2 x z + e z.2; μ.prod ν] = 1 →
      corrSq (μ.prod ν) (polygenicScore D.betaHat x)
          (fun z => polygenicScore D.beta2 x z + e z.2) = D.h2 ^ 2 / (D.h2 + m / n₁) ∧
        corrSq (μ.prod ν) (polygenicScore D.betaHat x)
          (fun z => polygenicScore D.beta2 x z + e z.2) = D.h2 * (n₁ * D.h2 / (n₁ * D.h2 + m)) ∧
        corrSq (μ.prod ν) (polygenicScore D.betaHat x)
          (fun z => polygenicScore D.beta2 x z + e z.2) = D.h2 * D.accuracySq) ∧
    (∀ A : ℝ, A ≠ 0 →
      corrSq (μ.prod ν) (polygenicScore (fun k ω => A * D.betaHat k ω) x)
          (fun z => polygenicScore D.beta2 x z + e z.2) =
        corrSq (μ.prod ν) (polygenicScore D.betaHat x)
          (fun z => polygenicScore D.beta2 x z + e z.2) ∧
      ∀ (n₂ : ℕ) (α : ℝ), associationPower n₂ α (corrSq (μ.prod ν)
          (polygenicScore (fun k ω => A * D.betaHat k ω) x)
          (fun z => polygenicScore D.beta2 x z + e z.2)) =
        associationPower n₂ α (corrSq (μ.prod ν) (polygenicScore D.betaHat x)
          (fun z => polygenicScore D.beta2 x z + e z.2))) ∧
    ∀ k : Fin m,
      (∀ A : ℝ, ∫ ω, (A * D.betaHat k ω - D.beta k ω) ^ 2 ∂μ -
          ∫ ω, (D.betaHat k ω - D.beta k ω) ^ 2 ∂μ =
        (A - 1) * ((A + 1) * (D.h2 / m + 1 / n₁) - 2 * (D.h2 / m))) ∧
      (∀ A : ℝ, ∫ ω, (A * D.betaHat k ω - D.beta k ω) ^ 2 ∂μ <
          ∫ ω, (D.betaHat k ω - D.beta k ω) ^ 2 ∂μ ↔
        (D.h2 / m - 1 / n₁) / (D.h2 / m + 1 / n₁) < A ∧ A < 1) ∧
      (∀ A : ℝ, ∫ ω, (D.h2 / m / (D.h2 / m + 1 / n₁) * D.betaHat k ω - D.beta k ω) ^ 2 ∂μ ≤
        ∫ ω, (A * D.betaHat k ω - D.beta k ω) ^ 2 ∂μ) ∧
      ∫ ω, (D.h2 / m / (D.h2 / m + 1 / n₁) * D.betaHat k ω - D.beta k ω) ^ 2 ∂μ =
        D.h2 / m * (1 / n₁) / (D.h2 / m + 1 / n₁) ∧
      ∫ ω, (2 * D.betaHat k ω - D.beta k ω) ^ 2 ∂μ - ∫ ω, (D.betaHat k ω - D.beta k ω) ^ 2 ∂μ =
        D.h2 / m + 3 / n₁ := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hn' : (0 : ℝ) < n₁ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn₁)
  have hσ : 0 ≤ D.h2 / m := div_nonneg (D.h2_nonneg (Nat.pos_of_ne_zero hm)) (Nat.cast_nonneg m)
  have hs' : (0 : ℝ) < 1 / n₁ := one_div_pos.mpr hn'
  have hv : 0 < D.h2 / m + 1 / n₁ := by linarith
  have hden : D.h2 * n₁ + m ≠ 0 := by
    have := D.h2_nonneg (Nat.pos_of_ne_zero hm)
    have : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    positivity
  have hR := D.corrSq_polygenicScore_betaHat hmean hx hxx he
  rw [hs] at hR
  -- the mean squared errors, from `integral_mul_betaHat_sub_beta_sq`
  have hM (A : ℝ) (k : Fin m) : ∫ ω, (A * D.betaHat k ω - D.beta k ω) ^ 2 ∂μ =
      (A - 1) ^ 2 * (D.h2 / m) + A ^ 2 * (1 / n₁) := by
    rw [integral_mul_betaHat_sub_beta_sq D.toPRSModel A k, hs]
  have hM1 (k : Fin m) : ∫ ω, (D.betaHat k ω - D.beta k ω) ^ 2 ∂μ = 1 / n₁ := by
    simpa using hM 1 k
  refine ⟨by rw [D.variance_polygenicScore_betaHat hmean hx hxx, hs],
    D.covariance_polygenicScore_betaHat hmean hx hxx he, hR, ?_, ?_, ?_⟩
  · intro h12 hV
    have hacc := D.accuracySq_eq_of_s2 (N := n₁) hm hn₁ hs
    have hpos : 0 < (n₁ : ℝ) * D.h2 + m := by
      have := D.h2_nonneg (Nat.pos_of_ne_zero hm)
      have : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
      positivity
    have hpos' : 0 < D.h2 + m / n₁ := by
      have := D.h2_nonneg (Nat.pos_of_ne_zero hm)
      have : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
      positivity
    have h1 : m * D.sigma12 ^ 2 /
        ((D.h2 / m + 1 / n₁) * Var[fun z => polygenicScore D.beta2 x z + e z.2; μ.prod ν]) =
        D.h2 ^ 2 / (D.h2 + m / n₁) := by
      rw [h12, hV, mul_one]
      field_simp
    refine ⟨hR.trans h1, ?_, ?_⟩
    · rw [hR, h1]
      field_simp
    · rw [hR, h1, hacc]
      field_simp
  · intro A hA
    have h := corrSq_const_mul_left (μ.prod ν) hA (polygenicScore D.betaHat x)
      (fun z => polygenicScore D.beta2 x z + e z.2)
    rw [← polygenicScore_const_mul] at h
    exact ⟨h, fun n₂ α => by rw [h]⟩
  · intro k
    refine ⟨fun A => ?_, fun A => ?_, fun A => ?_, ?_, ?_⟩
    · rw [hM, hM1]
      ring
    · rw [hM, hM1, div_lt_iff₀ hv]
      have hid : (A - 1) ^ 2 * (D.h2 / m) + A ^ 2 * (1 / n₁) - 1 / n₁ =
          (A - 1) * (A * (D.h2 / m + 1 / n₁) - (D.h2 / m - 1 / n₁)) := by ring
      constructor
      · intro h
        have hA1 : A < 1 := by
          by_contra hA
          push Not at hA
          have h1 : 0 ≤ (A - 1) ^ 2 * (D.h2 / m) := mul_nonneg (sq_nonneg _) hσ
          have h2 : 0 ≤ (A ^ 2 - 1) * (1 / n₁) := mul_nonneg (by nlinarith) hs'.le
          nlinarith
        refine ⟨?_, hA1⟩
        by_contra hle
        push Not at hle
        have : 0 ≤ (A - 1) * (A * (D.h2 / m + 1 / n₁) - (D.h2 / m - 1 / n₁)) :=
          mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
        linarith
      · rintro ⟨h1, h2⟩
        have : (A - 1) * (A * (D.h2 / m + 1 / n₁) - (D.h2 / m - 1 / n₁)) < 0 :=
          mul_neg_of_neg_of_pos (by linarith) (by linarith)
        linarith
    · rw [hM, hM]
      have key : (A - 1) ^ 2 * (D.h2 / m) + A ^ 2 * (1 / n₁) -
          ((D.h2 / m / (D.h2 / m + 1 / n₁) - 1) ^ 2 * (D.h2 / m) +
            (D.h2 / m / (D.h2 / m + 1 / n₁)) ^ 2 * (1 / n₁)) =
          (D.h2 / m + 1 / n₁) * (A - D.h2 / m / (D.h2 / m + 1 / n₁)) ^ 2 := by
        field_simp
        ring
      nlinarith [mul_nonneg hv.le (sq_nonneg (A - D.h2 / m / (D.h2 / m + 1 / n₁)))]
    · rw [hM]
      field_simp
      ring
    · rw [hM, hM1]
      ring

end CrossTraitPRSModel

end Domains.Biology.StatisticalGenetics.CrossTraitPolygenicScore
