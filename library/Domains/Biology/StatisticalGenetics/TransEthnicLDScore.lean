/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.StratifiedLDScore
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Ring

/-!
# Trans-ethnic LD score regression of z-score products

The two marginal GWAS models share an index for the SNPs. The causal effects are on the
per-allele scale; genotype standard deviations convert them to effects per standardized
allele count. The expectation identity is exact for the displayed marginal-score
approximation, not a claim about the accuracy of that approximation for actual GWAS statistics.

## Reference

* H. Shi, S. Gazal, M. Kanai, E. M. Koch et al., *Population-specific causal disease effect sizes
  in functionally important regions impacted by selection*, Nature Communications 12 (2021),
  [doi:10.1038/s41467-021-21286-1](https://doi.org/10.1038/s41467-021-21286-1), Results, Eq. (1),
  and Methods, “S-LDXR method”, Eqs. (7)–(8).
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal ProbabilityTheory

namespace Domains.Biology.StatisticalGenetics.TransEthnicLDScore

open MathlibExt.Biology.StatisticalGenetics.StratifiedLDScore (Model)

variable {Ω C : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {N₁ N₂ M : ℕ}

/-- On a common probability space, the two single-population models supply square-integrable
per-allele effects whose distinct-SNP second moments vanish within each population. Both effect
families are centred; cross-population covariance at SNP `k` is `∑ c, a k c * θ c`, and it vanishes
between distinct SNPs. SNP-level errors are integrable and centred, jointly independent of the
effects, and independent between populations, as assumed for the non-overlapping samples. These
SNP-level errors are not the individual-level residual fields of the single-population models.
Source: Shi et al. (2021), model underlying the S-LDXR regression. -/
structure CrossPopulationModel [Fintype C] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (N₁ N₂ M : ℕ) (a : Fin M → C → ℝ) (θ : C → ℝ) where
  /-- The first population's marginal effect model. -/
  first : Model μ N₁ M
  /-- The second population's marginal effect model. -/
  second : Model μ N₂ M
  /-- SNP-level sampling errors of population one. -/
  error₁ : Fin M → Ω → ℝ
  /-- SNP-level sampling errors of population two. -/
  error₂ : Fin M → Ω → ℝ
  /-- Each first-population effect is centred. -/
  mean_beta₁ : ∀ k, ∫ ω, first.beta k ω ∂μ = 0
  /-- Each second-population effect is centred. -/
  mean_beta₂ : ∀ k, ∫ ω, second.beta k ω ∂μ = 0
  /-- The first-population sampling errors have finite first moments. -/
  integrable_error₁ : ∀ j, Integrable (error₁ j) μ
  /-- The second-population sampling errors have finite first moments. -/
  integrable_error₂ : ∀ j, Integrable (error₂ j) μ
  /-- Each first-population sampling error is centred. -/
  mean_error₁ : ∀ j, ∫ ω, error₁ j ω ∂μ = 0
  /-- Each second-population sampling error is centred. -/
  mean_error₂ : ∀ j, ∫ ω, error₂ j ω ∂μ = 0
  /-- Independent samples give independent vectors of sampling errors. -/
  indep_errors :
    (fun ω => fun j => error₁ j ω) ⟂ᵢ[μ] (fun ω => fun j => error₂ j ω)
  /-- The joint causal-effect vector is independent of the joint sampling-error vector. -/
  indep_effects_errors :
    (fun ω => ((fun k => first.beta k ω), fun k => second.beta k ω)) ⟂ᵢ[μ]
      (fun ω => ((fun j => error₁ j ω), fun j => error₂ j ω))
  /-- The diagonal cross-population covariance is linear in annotations; off-diagonal
  cross-SNP covariances are zero. -/
  covariance_beta : ∀ k l,
    cov[first.beta k, second.beta l; μ] = if k = l then ∑ c, a k c * θ c else 0

/-- The marginal-score approximation `√N ∑ k, r(j,k) σ(k) β(k) + e(j)` uses the genotype
standard deviation of the causal SNP `k`. Here `r` and `σ` are supplied from the matching
population's reference panel; no sampling accuracy is claimed. Source: Shi et al. (2021),
S-LDXR regression model. -/
def marginalZ (N : ℕ) (r : Fin M → Fin M → ℝ) (σ : Fin M → ℝ)
    (β e : Fin M → Ω → ℝ) (j : Fin M) (ω : Ω) : ℝ :=
  (∑ k, (Real.sqrt N * r j k * σ k) * β k ω) + e j ω

/-- The trans-ethnic annotation LD score is the sum over causal SNPs `k` of
`r₁(j,k) r₂(j,k) σ₁(k) σ₂(k) a(k,c)`. The weighting by the causal index is derived here from
the page's marginal-score approximation to the regression of Shi et al. (2021), Eq. (1). -/
def crossLDScore (r₁ r₂ : Fin M → Fin M → ℝ) (σ₁ σ₂ : Fin M → ℝ)
    (a : Fin M → C → ℝ) (j : Fin M) (c : C) : ℝ :=
  ∑ k, r₁ j k * r₂ j k * σ₁ k * σ₂ k * a k c

variable [Fintype C]

private theorem integral_weighted_product {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : ι → Ω → ℝ) (g : κ → Ω → ℝ) (u : ι → ℝ) (v : κ → ℝ)
    (hfg : ∀ k l, Integrable (fun ω => f k ω * g l ω) μ) :
    ∫ ω, (∑ k, u k * f k ω) * (∑ l, v l * g l ω) ∂μ =
      ∑ k, ∑ l, (u k * v l) * ∫ ω, f k ω * g l ω ∂μ := by
  have hp (k : ι) (l : κ) : Integrable (fun ω => (u k * v l) * (f k ω * g l ω)) μ :=
    (hfg k l).const_mul _
  have he (ω : Ω) : (∑ k, u k * f k ω) * (∑ l, v l * g l ω) =
      ∑ k, ∑ l, (u k * v l) * (f k ω * g l ω) := by
    rw [sum_mul_sum]
    exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
  simp_rw [he]
  rw [integral_finsetSum univ (fun k _ => integrable_finsetSum univ (fun l _ => hp k l))]
  simp_rw [integral_finsetSum univ (fun l _ => hp _ l), integral_const_mul]

/-- Under the centred cross-population model with independent sampling errors, the expected
product of the *approximated* marginal z-scores is `√(N₁ N₂) * ∑ c, ℓ×(j,c) * θ c`. Shi et al.
(2021), Eq. (1) and Methods Eq. (7), give the regression form; the exact finite-moment identity
with genotype standard deviations indexed by the causal SNP is derived here from `marginalZ`.
-/
theorem integral_marginalZ_mul [IsProbabilityMeasure μ] {a : Fin M → C → ℝ} {θ : C → ℝ}
    (D : CrossPopulationModel μ N₁ N₂ M a θ)
    (r₁ r₂ : Fin M → Fin M → ℝ) (σ₁ σ₂ : Fin M → ℝ) (j : Fin M) :
    ∫ ω, marginalZ N₁ r₁ σ₁ D.first.beta D.error₁ j ω *
        marginalZ N₂ r₂ σ₂ D.second.beta D.error₂ j ω ∂μ =
      Real.sqrt ((N₁ : ℝ) * N₂) * ∑ c, crossLDScore r₁ r₂ σ₁ σ₂ a j c * θ c := by
  classical
  let f : Option (Fin M) → Ω → ℝ := fun k => k.elim (D.error₁ j) D.first.beta
  let g : Option (Fin M) → Ω → ℝ := fun l => l.elim (D.error₂ j) D.second.beta
  let u : Option (Fin M) → ℝ := fun k => k.elim 1 (fun k => Real.sqrt N₁ * r₁ j k * σ₁ k)
  let v : Option (Fin M) → ℝ := fun l => l.elim 1 (fun l => Real.sqrt N₂ * r₂ j l * σ₂ l)
  have h₁ (k : Fin M) : D.first.beta k ⟂ᵢ[μ] D.error₂ j :=
    D.indep_effects_errors.comp ((measurable_pi_apply k).comp measurable_fst)
      ((measurable_pi_apply j).comp measurable_snd)
  have h₂ (l : Fin M) : D.error₁ j ⟂ᵢ[μ] D.second.beta l :=
    (D.indep_effects_errors.comp ((measurable_pi_apply l).comp measurable_snd)
      ((measurable_pi_apply j).comp measurable_fst)).symm
  have he : D.error₁ j ⟂ᵢ[μ] D.error₂ j :=
    D.indep_errors.comp (measurable_pi_apply j) (measurable_pi_apply j)
  have hb₁ (k : Fin M) : Integrable (D.first.beta k) μ :=
    (D.first.memLp_beta k).integrable (by simp)
  have hb₂ (l : Fin M) : Integrable (D.second.beta l) μ :=
    (D.second.memLp_beta l).integrable (by simp)
  have hf (k l : Option (Fin M)) : Integrable (fun ω => f k ω * g l ω) μ := by
    cases k with
    | none =>
      cases l with
      | none => exact he.integrable_mul (D.integrable_error₁ j) (D.integrable_error₂ j)
      | some l => exact (h₂ l).integrable_mul (D.integrable_error₁ j) (hb₂ l)
    | some k =>
      cases l with
      | none => exact (h₁ k).integrable_mul (hb₁ k) (D.integrable_error₂ j)
      | some l => exact (D.first.memLp_beta k).integrable_mul (D.second.memLp_beta l)
  have hf₁ (ω : Ω) : (∑ k, u k * f k ω) = marginalZ N₁ r₁ σ₁ D.first.beta D.error₁ j ω := by
    simp [Fintype.sum_option, f, u, marginalZ, add_comm]
  have hf₂ (ω : Ω) : (∑ l, v l * g l ω) = marginalZ N₂ r₂ σ₂ D.second.beta D.error₂ j ω := by
    simp [Fintype.sum_option, g, v, marginalZ, add_comm]
  have hm₁ (k : Fin M) : (∫ ω, D.first.beta k ω * D.error₂ j ω ∂μ) = 0 := by
    rw [(h₁ k).integral_fun_mul_eq_mul_integral (hb₁ k).aestronglyMeasurable
      (D.integrable_error₂ j).aestronglyMeasurable, D.mean_error₂, mul_zero]
  have hm₂ (l : Fin M) : (∫ ω, D.error₁ j ω * D.second.beta l ω ∂μ) = 0 := by
    rw [(h₂ l).integral_fun_mul_eq_mul_integral (D.integrable_error₁ j).aestronglyMeasurable
      (hb₂ l).aestronglyMeasurable, D.mean_error₁, zero_mul]
  have hm₀ : (∫ ω, D.error₁ j ω * D.error₂ j ω ∂μ) = 0 := by
    rw [he.integral_fun_mul_eq_mul_integral (D.integrable_error₁ j).aestronglyMeasurable
      (D.integrable_error₂ j).aestronglyMeasurable, D.mean_error₁, zero_mul]
  have hm (k l : Fin M) : (∫ ω, D.first.beta k ω * D.second.beta l ω ∂μ) =
      if k = l then ∑ c, a k c * θ c else 0 := by
    simpa only [covariance, D.mean_beta₁, D.mean_beta₂, sub_zero] using D.covariance_beta k l
  rw [Real.sqrt_mul (Nat.cast_nonneg N₁)]
  calc
    _ = ∑ k, ∑ l, (u k * v l) * ∫ ω, f k ω * g l ω ∂μ := by
      simpa only [hf₁, hf₂] using integral_weighted_product f g u v hf
    _ = ∑ k : Fin M, (u (some k) * v (some k)) * (∑ c, a k c * θ c) := by
      simp only [Fintype.sum_option, f, g, Option.elim_none, Option.elim_some, hm₀, hm₁, hm₂,
        hm, mul_zero, sum_const_zero, zero_add, mul_ite, sum_ite_eq]
      simp
    _ = Real.sqrt N₁ * Real.sqrt N₂ * ∑ c, crossLDScore r₁ r₂ σ₁ σ₂ a j c * θ c := by
      simp only [u, v, Option.elim_some, crossLDScore, sum_mul, mul_sum]
      rw [sum_comm (γ := C)]
      exact sum_congr rfl fun c _ => sum_congr rfl fun k _ => by ring

/-- A weighted least-squares fit of observed z-score products is a minimizer over the annotation
coefficients of the sum of nonnegatively weighted squared residuals. The prediction uses
`√(N₁ N₂)` times the cross-LD-score row, so the coefficient is on the covariance scale. No
existence, uniqueness or statistical accuracy is part of this predicate. Source: Shi et al.
(2021), Methods, “S-LDXR method”, weighted regression following Eq. (7). -/
def IsWeightedFit (N₁ N₂ : ℕ) (J : Finset (Fin M)) (w : Fin M → ℝ≥0)
    (z₁ z₂ : Fin M → ℝ) (ell : Fin M → C → ℝ) (θ : C → ℝ) : Prop :=
  IsMinOn (fun b => ∑ j ∈ J, (w j : ℝ) *
    (z₁ j * z₂ j - Real.sqrt ((N₁ : ℝ) * N₂) * ∑ c, ell j c * b c) ^ 2) univ θ

/-- For the SNP set of a binary category, sum the fitted per-SNP quantity over that set,
using coefficients of all annotations in the model. With cross-population coefficients this
is the category covariance; with a single-population fit it is the corresponding allelic-scale
category heritability. Source: Shi et al. (2021), Eq. (8). -/
def categoryTotal (S : Finset (Fin M)) (a : Fin M → C → ℝ) (b : C → ℝ) : ℝ :=
  ∑ k ∈ S, ∑ c, a k c * b c

end Domains.Biology.StatisticalGenetics.TransEthnicLDScore
