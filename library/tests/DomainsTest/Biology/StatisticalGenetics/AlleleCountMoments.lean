/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.AlleleCountMoments

/-!
# A heterogeneous mutation-rate prior

`DomainsTest.Biology.StatisticalGenetics.AlleleCountMoments.two_point_prior_moments` specializes
`WantedExt.Biology.AlleleCountMomentsWanted.allele_count_moments_mutation_rate_inflation`
to two equally likely mutation rates, zero and two. With two sampled chromosomes,
effective population size and selection coefficient one, and inflation factor
three, the baseline mean and variance are two and seven, and the inflated mean
and variance are six and forty-five.

## Main results

`DomainsTest.Biology.StatisticalGenetics.AlleleCountMoments.two_point_prior_moments` checks both
count laws and finite second moments with positive mutation-rate heterogeneity.

## References

V. Seplyarskiy et al., "Hotspots of human mutation point to clonal
expansions in spermatogonia", Nature (2025), Methods, equations (7)–(9),
https://doi.org/10.1038/s41586-025-09579-7.
-/

namespace DomainsTest.Biology.StatisticalGenetics.AlleleCountMoments

open MeasureTheory ProbabilityTheory
open WantedExt.Biology.AlleleCountMomentsWanted
open MathlibExt.Biology.StatisticalGenetics.ShetPosterior
open scoped NNReal ENNReal

private noncomputable def mutationPrior : Measure ℝ≥0 :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 2

private instance : IsProbabilityMeasure mutationPrior := by
  constructor
  norm_num [mutationPrior, add_apply, smul_apply]
  rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]

private lemma integrable_prior (f : ℝ≥0 → ℝ) : Integrable f mutationPrior := by
  apply integrable_add_measure.mpr
  constructor <;> exact (integrable_dirac (by simp)).smul_measure (by norm_num)

private lemma mutation_prior_mean : (∫ u, (u : ℝ) ∂mutationPrior) = 1 := by
  unfold mutationPrior
  rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure (by norm_num))
    ((integrable_dirac (by simp)).smul_measure (by norm_num))]
  norm_num [integral_smul_measure, integral_dirac]

private lemma mutation_prior_variance : variance (fun u : ℝ≥0 => (u : ℝ)) mutationPrior = 1 := by
  have hlp : MemLp (fun u : ℝ≥0 => (u : ℝ)) 2 mutationPrior :=
    (memLp_two_iff_integrable_sq (by fun_prop)).2 (integrable_prior _)
  rw [variance_eq_sub hlp]
  simp only [Pi.pow_apply]
  rw [mutation_prior_mean]
  unfold mutationPrior
  rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure (by norm_num))
    ((integrable_dirac (by simp)).smul_measure (by norm_num))]
  norm_num [integral_smul_measure, integral_dirac]

private theorem two_point_prior_moments
    (P Pκ : Measure ℕ) [IsProbabilityMeasure P] [IsProbabilityMeasure Pκ]
    (hP : ∀ k, P.real {k} = poissonMixtureMass (alleleCountRateLaw mutationPrior 2 1 1 1) k)
    (hPκ : ∀ k, Pκ.real {k} = poissonMixtureMass (alleleCountRateLaw mutationPrior 2 1 1 3) k) :
    (MemLp (fun k : ℕ => (k : ℝ)) 2 P ∧ (∫ k, (k : ℝ) ∂P) = 2 ∧
      variance (fun k : ℕ => (k : ℝ)) P = 7) ∧
    (MemLp (fun k : ℕ => (k : ℝ)) 2 Pκ ∧ (∫ k, (k : ℝ) ∂Pκ) = 6 ∧
      variance (fun k : ℕ => (k : ℝ)) Pκ = 45) := by
  have hg : MemLp (fun u : ℝ≥0 => (u : ℝ)) 2 mutationPrior :=
    (memLp_two_iff_integrable_sq (by fun_prop)).2 (integrable_prior _)
  have h := allele_count_moments_mutation_rate_inflation mutationPrior hg 2 1 1 3
    (by norm_num) (by norm_num) (by norm_num) P Pκ hP hPκ
  norm_num [mutation_prior_mean, mutation_prior_variance, balanceMean] at h
  exact h

end DomainsTest.Biology.StatisticalGenetics.AlleleCountMoments
