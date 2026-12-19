/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.PairwiseRegionalMixture
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Pairwise regional mixture tests

Two blocks have unequal null densities, reversed shared-model densities, and zero densities
for the other models. A uniform evaluated prior exercises all posterior coordinates; the
fitted prior assigns equal weights to the null and shared models.

## Main results

The private theorems in `DomainsTest.Biology.StatisticalGenetics.PairwiseRegionalMixture`
apply `WantedExt.Biology.PairwiseRegionalMixtureWanted.pairwise_regional_mixture` to check
regional identities, the relative log-likelihood, the fitted optimizer, posterior values
and normalization, and a shared-block fraction of one half.
-/

@[expose] public section

set_option autoImplicit false
namespace DomainsTest.Biology.StatisticalGenetics.PairwiseRegionalMixture
open MathlibExt.Biology.StatisticalGenetics.FineMapping
open WantedExt.Biology.PairwiseRegionalMixtureWanted
open Convexity
open scoped BigOperators

private def density (i : Fin 2) : ColocHypothesis → ℝ
  | .h0 => if i = 0 then 1 else 3
  | .h4 => if i = 0 then 3 else 1
  | _ => 0

private noncomputable def uniformPrior : StdSimplex ℝ ColocHypothesis where
  weights := Finsupp.equivFunOnFinite.symm (fun _ => 1 / 5)
  nonneg := by intro j; change 0 ≤ (1 / 5 : ℝ); norm_num
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    norm_num [Finset.univ, Fintype.elems]

private noncomputable def fittedPrior : StdSimplex ℝ ColocHypothesis where
  weights := Finsupp.equivFunOnFinite.symm
    (fun j => if j = .h0 ∨ j = .h4 then 1 / 2 else 0)
  nonneg := by
    intro j
    change 0 ≤ if j = .h0 ∨ j = .h4 then (1 / 2 : ℝ) else 0
    split <;> norm_num
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    norm_num [Finset.univ, Fintype.elems]

private theorem density_nonneg (i : Fin 2) (j : ColocHypothesis) :
    0 ≤ density i j := by
  fin_cases i <;> cases j <;> norm_num [density]

private theorem null_pos (i : Fin 2) : 0 < density i .h0 := by
  fin_cases i <;> norm_num [density]

private theorem uniform_supported : uniformPrior ∈ supportedPriors density := by
  intro i
  fin_cases i <;>
    norm_num [regionalMixtureLikelihood, uniformPrior, density, Finset.univ, Fintype.elems]

private theorem fitted_supported : fittedPrior ∈ supportedPriors density := by
  intro i
  fin_cases i <;>
    norm_num [regionalMixtureLikelihood, fittedPrior, density, Finset.univ, Fintype.elems]

private theorem density_product (p : StdSimplex ℝ ColocHypothesis) :
    genomeMixtureLikelihood density p.weights =
      (p.weights .h0 + 3 * p.weights .h4) *
        (3 * p.weights .h0 + p.weights .h4) := by
  unfold genomeMixtureLikelihood
  rw [← Fintype.prod_sum (fun (i : Fin 2) (j : ColocHypothesis) =>
    p.weights j * density i j), Fin.prod_univ_two]
  simp [density, mul_comm, Finset.univ, Fintype.elems]

private theorem fitted_max :
    IsMaxOn (fun p : StdSimplex ℝ ColocHypothesis =>
      Real.exp (0 : ℝ) * genomeMixtureLikelihood density p.weights) Set.univ fittedPrior := by
  rw [isMaxOn_univ_iff]
  intro p
  simp only [Real.exp_zero, one_mul, density_product]
  have htotal := p.total_of_fintype
  simp [Finset.univ, Fintype.elems] at htotal
  have h0 := p.weights_nonneg ColocHypothesis.h0
  have h1 := p.weights_nonneg ColocHypothesis.h1
  have h2 := p.weights_nonneg ColocHypothesis.h2
  have h3 := p.weights_nonneg ColocHypothesis.h3
  have h4 := p.weights_nonneg ColocHypothesis.h4
  have hsum : p.weights .h0 + p.weights .h4 ≤ 1 := by linarith
  have hsquare : (p.weights .h0 + p.weights .h4) ^ 2 ≤ 1 := by nlinarith
  norm_num [fittedPrior]
  nlinarith [sq_nonneg (p.weights .h0 - p.weights .h4)]

private theorem posteriors_sum (i : Fin 2) :
    ∑ j, normalizedWeightedEvidence uniformPrior.weights (density i) j = 1 := by
  exact ((pairwise_regional_mixture 2 (by norm_num) density density_nonneg null_pos
    uniformPrior uniform_supported (fun _ => 0) fittedPrior fitted_supported fitted_max).2.2.1 i).2

private theorem regional_identities (i : Fin 2) :
    regionalBayesFactor density i .h0 = 1 ∧
    regionalMixtureLikelihood density uniformPrior.weights i / density i .h0 =
      uniformPrior.weights .h0 + ∑ j ∈ Finset.univ.erase ColocHypothesis.h0,
        uniformPrior.weights j * regionalBayesFactor density i j := by
  exact (pairwise_regional_mixture 2 (by norm_num) density density_nonneg null_pos
    uniformPrior uniform_supported (fun _ => 0) fittedPrior fitted_supported fitted_max).1 i

private theorem log_identity :
    relativeLogLikelihood density uniformPrior.weights =
      Real.log (4 / 5) + Real.log (4 / 15) := by
  have h := (pairwise_regional_mixture 2 (by norm_num) density density_nonneg null_pos
    uniformPrior uniform_supported (fun _ => 0) fittedPrior fitted_supported fitted_max).2.1
  rw [Fin.sum_univ_two] at h
  convert h using 1;
    norm_num [uniformPrior, regionalBayesFactor, density, Finset.univ, Fintype.elems]

private theorem optimizer_identity :
    IsMaxOn (fun p : StdSimplex ℝ ColocHypothesis =>
      ∑ i, Real.log (p.weights .h0 + ∑ j ∈ Finset.univ.erase ColocHypothesis.h0,
        p.weights j * regionalBayesFactor density i j)) (supportedPriors density) fittedPrior := by
  simpa only [zero_add] using
    (pairwise_regional_mixture 2 (by norm_num) density density_nonneg null_pos
      uniformPrior uniform_supported (fun _ => 0) fittedPrior fitted_supported fitted_max).2.2.2.1

private theorem posterior_values :
    normalizedWeightedEvidence uniformPrior.weights (density 0) .h0 = 1 / 4 ∧
    normalizedWeightedEvidence uniformPrior.weights (density 0) .h4 = 3 / 4 ∧
    normalizedWeightedEvidence uniformPrior.weights (density 1) .h0 = 3 / 4 ∧
    normalizedWeightedEvidence uniformPrior.weights (density 1) .h4 = 1 / 4 := by
  have h := (pairwise_regional_mixture 2 (by norm_num) density density_nonneg null_pos
    uniformPrior uniform_supported (fun _ => 0) fittedPrior fitted_supported fitted_max).2.2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [((h 0).1 .h0).1]
    norm_num [uniformPrior, regionalBayesFactor, density, Finset.univ, Fintype.elems]
  · rw [((h 0).1 .h4).1]
    norm_num [uniformPrior, regionalBayesFactor, density, Finset.univ, Fintype.elems]
  · rw [((h 1).1 .h0).1]
    norm_num [uniformPrior, regionalBayesFactor, density, Finset.univ, Fintype.elems]
  · rw [((h 1).1 .h4).1]
    norm_num [uniformPrior, regionalBayesFactor, density, Finset.univ, Fintype.elems]

private theorem zero_posteriors (i : Fin 2) :
    normalizedWeightedEvidence uniformPrior.weights (density i) .h1 = 0 ∧
    normalizedWeightedEvidence uniformPrior.weights (density i) .h2 = 0 ∧
    normalizedWeightedEvidence uniformPrior.weights (density i) .h3 = 0 ∧
    ∑ j, normalizedWeightedEvidence uniformPrior.weights (density i) j = 1 := by
  have h := ((pairwise_regional_mixture 2 (by norm_num) density density_nonneg null_pos
    uniformPrior uniform_supported (fun _ => 0) fittedPrior fitted_supported fitted_max).2.2.1 i).1
  refine ⟨?_, ?_, ?_, posteriors_sum i⟩
  · rw [(h .h1).1]
    simp [regionalBayesFactor, density]
  · rw [(h .h2).1]
    simp [regionalBayesFactor, density]
  · rw [(h .h3).1]
    simp [regionalBayesFactor, density]

private theorem shared_fraction_value : expectedSharedBlockFraction 2 fittedPrior.weights = 1 / 2 := by
  have h := (pairwise_regional_mixture 2 (by norm_num) density density_nonneg null_pos
    uniformPrior uniform_supported (fun _ => 0) fittedPrior fitted_supported fitted_max).2.2.2.2
  simpa [fittedPrior] using h

end DomainsTest.Biology.StatisticalGenetics.PairwiseRegionalMixture
