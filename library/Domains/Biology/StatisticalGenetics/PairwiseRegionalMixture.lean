/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.FineMapping
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.Extr

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Pairwise regional mixtures

The definitions
`WantedExt.Biology.PairwiseRegionalMixtureWanted.regionalMixtureLikelihood`,
`WantedExt.Biology.PairwiseRegionalMixtureWanted.genomeMixtureLikelihood`,
`WantedExt.Biology.PairwiseRegionalMixtureWanted.regionalBayesFactor`,
`WantedExt.Biology.PairwiseRegionalMixtureWanted.relativeLogLikelihood`,
`WantedExt.Biology.PairwiseRegionalMixtureWanted.supportedPriors`, and
`WantedExt.Biology.PairwiseRegionalMixtureWanted.expectedSharedBlockFraction`
describe regional model priors, independent latent block assignments, and their likelihoods.

## Main results

`WantedExt.Biology.PairwiseRegionalMixtureWanted.pairwise_regional_mixture` proves the
regional and genome likelihood identities, posterior normalization, optimizer transfer, and
latent shared-block fraction. It assumes a positive block count, nonnegative densities,
positive null densities, supported evaluated and fitted priors, and a global maximizer of
the hyperprior-weighted genome density. Alternative densities and prior coordinates may vanish.

## References

J. K. Pickrell et al., "Detection and interpretation of shared genetic influences
on 42 human traits", Nature Genetics 48 (2016), 709–717,
doi:10.1038/ng.3570, section "Identification of genetic variants that influence pairs of
traits" and Figure 1.
-/

@[expose] public section

set_option autoImplicit false

namespace WantedExt.Biology.PairwiseRegionalMixtureWanted

open MathlibExt.Biology.StatisticalGenetics.FineMapping
open Convexity
open scoped BigOperators

/-- Marginal density of one block under the five-model mixture. -/
noncomputable def regionalMixtureLikelihood {M : ℕ}
    (L : Fin M → ColocHypothesis → ℝ) (Θ : ColocHypothesis → ℝ) (i : Fin M) : ℝ :=
  ∑ j, Θ j * L i j

/-- Genome density obtained by marginalizing the independent latent block models.
`L i j` is the model-`j` density at the observed, overlap-corrected two-trait statistics. -/
noncomputable def genomeMixtureLikelihood {M : ℕ}
    (L : Fin M → ColocHypothesis → ℝ) (Θ : ColocHypothesis → ℝ) : ℝ :=
  ∑ z : Fin M → ColocHypothesis, ∏ i, Θ (z i) * L i (z i)

/-- Regional Bayes factor against the model affecting neither trait. -/
noncomputable def regionalBayesFactor {M : ℕ}
    (L : Fin M → ColocHypothesis → ℝ) (i : Fin M) (j : ColocHypothesis) : ℝ :=
  L i j / L i .h0

/-- Log density relative to the genome-wide null density. -/
noncomputable def relativeLogLikelihood {M : ℕ}
    (L : Fin M → ColocHypothesis → ℝ) (Θ : ColocHypothesis → ℝ) : ℝ :=
  Real.log (genomeMixtureLikelihood L Θ / ∏ i, L i .h0)

/-- Regional model priors for which the observed data have positive mixture density. -/
def supportedPriors {M : ℕ} (L : Fin M → ColocHypothesis → ℝ) :
    Set (StdSimplex ℝ ColocHypothesis) :=
  {Θ | ∀ i, 0 < regionalMixtureLikelihood L Θ.weights i}

/-- Expected fraction of blocks with one shared causal variant under the latent-model prior. -/
noncomputable def expectedSharedBlockFraction (M : ℕ) (Θ : ColocHypothesis → ℝ) : ℝ :=
  (∑ z : Fin M → ColocHypothesis,
    (∏ i, Θ (z i)) * ∑ i, if z i = .h4 then (1 : ℝ) else 0) / M

private theorem genome_factor {M : ℕ} (L : Fin M → ColocHypothesis → ℝ)
    (Θ : ColocHypothesis → ℝ) :
    genomeMixtureLikelihood L Θ = ∏ i, regionalMixtureLikelihood L Θ i := by
  classical
  exact (Fintype.prod_sum (fun i j => Θ j * L i j)).symm

private theorem regional_relative {M : ℕ} (L : Fin M → ColocHypothesis → ℝ)
    (hnull : ∀ i, 0 < L i .h0) (Θ : ColocHypothesis → ℝ) (i : Fin M) :
    regionalMixtureLikelihood L Θ i / L i .h0 =
      Θ .h0 + ∑ j ∈ Finset.univ.erase ColocHypothesis.h0,
        Θ j * regionalBayesFactor L i j := by
  classical
  unfold regionalMixtureLikelihood regionalBayesFactor
  rw [Finset.sum_div]
  simp_rw [mul_div_assoc]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ ColocHypothesis.h0)]
  simp [ne_of_gt (hnull i), add_comm]

private theorem supported_log {M : ℕ} (L : Fin M → ColocHypothesis → ℝ)
    (hnull : ∀ i, 0 < L i .h0) (Θ : StdSimplex ℝ ColocHypothesis)
    (hΘ : Θ ∈ supportedPriors L) :
    relativeLogLikelihood L Θ.weights =
      ∑ i, Real.log (Θ.weights .h0 + ∑ j ∈ Finset.univ.erase ColocHypothesis.h0,
        Θ.weights j * regionalBayesFactor L i j) := by
  classical
  unfold relativeLogLikelihood
  rw [genome_factor, ← Finset.prod_div_distrib]
  rw [Real.log_prod (fun i _ => ne_of_gt (div_pos (hΘ i) (hnull i)))]
  exact Finset.sum_congr rfl (fun i _ => congrArg Real.log (regional_relative L hnull _ i))

private theorem shared_marginal (M : ℕ) (Θ : StdSimplex ℝ ColocHypothesis) (i : Fin M) :
    (∑ z : Fin M → ColocHypothesis,
      (∏ k, Θ.weights (z k)) * (if z i = .h4 then (1 : ℝ) else 0)) =
      Θ.weights .h4 := by
  classical
  calc
    _ = ∑ z : Fin M → ColocHypothesis,
        ∏ k, Θ.weights (z k) *
          (if k = i then (if z k = .h4 then (1 : ℝ) else 0) else 1) := by
      apply Finset.sum_congr rfl
      intro z _
      rw [Finset.prod_mul_distrib]
      simp only [Finset.prod_ite_eq', Finset.mem_univ, ite_true]
    _ = ∏ k : Fin M, ∑ j : ColocHypothesis,
        Θ.weights j * (if k = i then (if j = .h4 then (1 : ℝ) else 0) else 1) :=
      (Fintype.prod_sum (fun (k : Fin M) (j : ColocHypothesis) =>
        Θ.weights j * (if k = i then (if j = .h4 then (1 : ℝ) else 0) else 1))).symm
    _ = ∏ k : Fin M, if k = i then Θ.weights .h4 else 1 := by
      apply Finset.prod_congr rfl
      intro k _
      by_cases h : k = i
      · simp only [h, ite_true, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      · simp only [h, ite_false, mul_one, Θ.total_of_fintype]
    _ = Θ.weights .h4 := by
      simp only [Finset.prod_ite_eq', Finset.mem_univ, ite_true]

private theorem shared_fraction (M : ℕ) (hM : 0 < M)
    (Θ : StdSimplex ℝ ColocHypothesis) :
    expectedSharedBlockFraction M Θ.weights = Θ.weights .h4 := by
  classical
  unfold expectedSharedBlockFraction
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [shared_marginal M Θ]
  simp [ne_of_gt hM]

/-- **Likelihood, posterior and shared-fraction identities of the pairwise regional mixture**
As defined by Pickrell et al. (2016), for a nonempty finite partition of the genome, `L i j` is the
marginal likelihood of the observed GWAS effect estimates and standard errors for two traits in
block `i`, under model `j`, including the correction for correlation caused by overlapping samples.
No independence of the two traits' statistics is assumed. The product model in
`genomeMixtureLikelihood` implements the source's approximation that genomic blocks are independent.

The five models reuse `ColocHypothesis`: `.h0` affects neither trait, `.h1` only trait 1,
`.h2` only trait 2, `.h4` has one shared causal variant, and `.h3` has two distinct causal
variants. Thus the source's model 3 is `.h4` here. The regional priors lie in `StdSimplex`;
they are probabilities of block models, rather than per-variant configuration weights.

On the support of the data, the regional density relative to the null is prior times Bayes
factor summed over the five models, the relative log-likelihood is the sum of its block
logarithms, and Bayes' normalization gives the displayed posterior model probabilities.
Nonnegative densities and positive null density are the likelihood/Bayes-factor domain;
positive mixture density is required only for the data whose log-likelihood and posterior
are evaluated. Alternative densities and individual prior probabilities may vanish.

`penalty` is the log hyperprior, up to an additive constant. A fitted prior maximizing the
hyperprior-weighted genome density also maximizes the penalized relative log-likelihood on
its support. Its `.h4` coordinate estimates the shared-block proportion: the expected
fraction of blocks assigned one shared causal variant under the fitted mixture is precisely
this coordinate. This is the mixture interpretation of detectable shared influences.

The source's displayed likelihood omits a data-dependent null factor; it is expressed here
as a relative likelihood. No particular overlap-correction or penalty formula is specified.

Source: J. K. Pickrell et al., "Detection and interpretation of shared genetic influences
on 42 human traits", Nature Genetics 48 (2016), 709–717,
doi:10.1038/ng.3570, section "Identification of genetic variants that influence pairs of
traits" and Figure 1. -/
public theorem pairwise_regional_mixture (M : ℕ) (hM : 0 < M)
    (L : Fin M → ColocHypothesis → ℝ) (hL : ∀ i j, 0 ≤ L i j)
    (hnull : ∀ i, 0 < L i .h0)
    (Θ : StdSimplex ℝ ColocHypothesis) (hΘ : Θ ∈ supportedPriors L)
    (penalty : StdSimplex ℝ ColocHypothesis → ℝ)
    (fitted : StdSimplex ℝ ColocHypothesis) (hfitted : fitted ∈ supportedPriors L)
    (hfit : IsMaxOn (fun prior =>
      Real.exp (penalty prior) * genomeMixtureLikelihood L prior.weights) Set.univ fitted) :
    (∀ i, regionalBayesFactor L i .h0 = 1 ∧
      regionalMixtureLikelihood L Θ.weights i / L i .h0 =
        Θ.weights .h0 + ∑ j ∈ Finset.univ.erase ColocHypothesis.h0,
          Θ.weights j * regionalBayesFactor L i j) ∧
    relativeLogLikelihood L Θ.weights =
      ∑ i, Real.log (Θ.weights .h0 + ∑ j ∈ Finset.univ.erase ColocHypothesis.h0,
        Θ.weights j * regionalBayesFactor L i j) ∧
    (∀ i,
      (∀ j, normalizedWeightedEvidence Θ.weights (L i) j =
        Θ.weights j * regionalBayesFactor L i j /
          (Θ.weights .h0 + ∑ k ∈ Finset.univ.erase ColocHypothesis.h0,
            Θ.weights k * regionalBayesFactor L i k) ∧
        0 ≤ normalizedWeightedEvidence Θ.weights (L i) j) ∧
      ∑ j, normalizedWeightedEvidence Θ.weights (L i) j = 1) ∧
    IsMaxOn (fun prior => penalty prior +
      ∑ i, Real.log (prior.weights .h0 + ∑ j ∈ Finset.univ.erase ColocHypothesis.h0,
        prior.weights j * regionalBayesFactor L i j)) (supportedPriors L) fitted ∧
    expectedSharedBlockFraction M fitted.weights = fitted.weights .h4
    := by
  classical
  have hregion := regional_relative L hnull Θ.weights
  have hlog := supported_log L hnull Θ hΘ
  have hgenome : ∀ prior ∈ supportedPriors L,
      0 < genomeMixtureLikelihood L prior.weights := by
    intro prior hp
    rw [genome_factor]
    exact Finset.prod_pos (fun i _ => hp i)
  refine ⟨?_, hlog, ?_, ?_, shared_fraction M hM fitted⟩
  · intro i
    exact ⟨div_self (ne_of_gt (hnull i)), hregion i⟩
  · intro i
    refine ⟨?_, ?_⟩
    · intro j
      refine ⟨?_, div_nonneg (mul_nonneg (Θ.weights_nonneg j) (hL i j)) (hΘ i).le⟩
      rw [← hregion i]
      unfold normalizedWeightedEvidence regionalBayesFactor regionalMixtureLikelihood
      rw [← mul_div_assoc (Θ.weights j) (L i j) (L i .h0),
        div_div_div_cancel_right₀ (ne_of_gt (hnull i))]
    · unfold normalizedWeightedEvidence
      rw [← Finset.sum_div]
      exact div_self (ne_of_gt (hΘ i))
  · rw [isMaxOn_iff]
    intro prior hp
    have hle := (isMaxOn_univ_iff.mp hfit) prior
    have hpositive := hgenome prior hp
    have hpositiveFit := hgenome fitted hfitted
    have hlogs := Real.log_le_log (mul_pos (Real.exp_pos _) hpositive) hle
    rw [Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt hpositive),
      Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt hpositiveFit),
      Real.log_exp, Real.log_exp] at hlogs
    have hnullprod : 0 < ∏ i, L i .h0 := Finset.prod_pos (fun i _ => hnull i)
    rw [← supported_log L hnull prior hp, ← supported_log L hnull fitted hfitted]
    unfold relativeLogLikelihood
    rw [Real.log_div (ne_of_gt hpositive) (ne_of_gt hnullprod),
      Real.log_div (ne_of_gt hpositiveFit) (ne_of_gt hnullprod)]
    simpa only [add_sub_assoc] using sub_le_sub_right hlogs (Real.log (∏ i, L i .h0))

end WantedExt.Biology.PairwiseRegionalMixtureWanted
