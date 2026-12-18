/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.ComputationalBiology.TruncatedPoissonBinomialTail
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for truncated Poisson-binomial tails

These tests apply
`WantedExt.Biology.TruncatedPoissonBinomialTailWanted.truncated_poisson_binomial_tail_recursion`
to three unequal probabilities at cutoffs one and two. They check both retained-mass
updates, a positive tail
increment, the full mass table, exact arithmetic costs, monotonicity and early stopping.
The inputs are `DomainsTest.Biology.TruncatedPoissonBinomialTail.probabilities`, with
validity proved by `DomainsTest.Biology.TruncatedPoissonBinomialTail.probabilities_valid`.

## Main results

* `DomainsTest.Biology.TruncatedPoissonBinomialTail.cutoff_one`: a nontrivial
  single-mass run has the canonical tail and exactly twelve arithmetic operations.

## Reference

A. Wilm et al., "LoFreq: a sequence-quality aware, ultra-sensitive variant caller
for uncovering cell-population heterogeneity from high-throughput sequencing datasets",
Nucleic Acids Research 40 (2012), 11189–11201, Materials and Methods,
"Runtime optimization", Equation (2), https://doi.org/10.1093/nar/gks918.
-/

public section

namespace DomainsTest.Biology.TruncatedPoissonBinomialTail

open ProbabilityTheory WantedExt.Biology.TruncatedPoissonBinomialTailWanted

private noncomputable def probabilities : Fin 3 → ℝ := ![1 / 2, 1 / 4, 3 / 4]

private theorem probabilities_valid : ∀ i, probabilities i ∈ Set.Icc (0 : ℝ) 1 := by
  intro i
  fin_cases i <;> norm_num [probabilities]

example : poissonBinomialTail (trialPrefix probabilities 0 (by decide)) 2 = 0 := by
  exact (truncated_poisson_binomial_tail_recursion 3 probabilities probabilities_valid 2
    (by decide)).1

example : poissonBinomialTail (trialPrefix probabilities 3 (by decide)) 2 =
    poissonBinomialTail (trialPrefix probabilities 2 (by decide)) 2 +
      (3 / 4) * poissonBinomialPMF (trialPrefix probabilities 2 (by decide)) 1 := by
  have h := (truncated_poisson_binomial_tail_recursion 3 probabilities probabilities_valid 2
    (by decide)).2.1 2 (by decide)
  simpa [probabilities] using h

example :
    (truncatedRun 2 (by decide) probabilities).mass 0 = 3 / 32 ∧
    (truncatedRun 2 (by decide) probabilities).mass 1 = 13 / 32 ∧
    poissonBinomialPMF probabilities 0 = 3 / 32 ∧
    poissonBinomialPMF probabilities 1 = 13 / 32 ∧
    poissonBinomialTail probabilities 2 = 1 / 2 ∧
    (truncatedRun 2 (by decide) probabilities).operations = 21 ∧
    (truncatedRun 2 (by decide) probabilities).operations ≤ 24 := by
  have h := (truncated_poisson_binomial_tail_recursion 3 probabilities probabilities_valid 2
    (by decide)).2.2.1 3 (by decide)
  have he : trialPrefix probabilities 3 (by decide) = probabilities := by
    funext i
    rfl
  rw [he] at h
  have hm0 : (truncatedRun 2 (by decide) probabilities).mass 0 = (3 / 32 : ℝ) := by
    norm_num [truncatedRun, truncatedStep, probabilities, Fin.init]
  have hm1 : (truncatedRun 2 (by decide) probabilities).mass 1 = (13 / 32 : ℝ) := by
    norm_num [truncatedRun, truncatedStep, probabilities, Fin.init]
  have ht : (truncatedRun 2 (by decide) probabilities).tail = (1 / 2 : ℝ) := by
    norm_num [truncatedRun, truncatedStep, probabilities, Fin.init]
  exact ⟨hm0, hm1, (h.1 0).symm.trans hm0, (h.1 1).symm.trans hm1,
    h.2.1.symm.trans ht, h.2.2.1, h.2.2.2⟩

example :
    poissonBinomialPMF probabilities 2 = 13 / 32 ∧
    poissonBinomialPMF probabilities 3 = 3 / 32 ∧
    (truncatedRun 4 (by decide) probabilities).operations = 39 ∧
    (truncatedRun 4 (by decide) probabilities).operations ≤ 63 := by
  have h := (truncated_poisson_binomial_tail_recursion 3 probabilities probabilities_valid 2
    (by decide)).2.2.2.1
  have hm2 : (truncatedRun 4 (by decide) probabilities).mass 2 = (13 / 32 : ℝ) := by
    norm_num [truncatedRun, truncatedStep, probabilities, Fin.init]
  have hm3 : (truncatedRun 4 (by decide) probabilities).mass 3 = (3 / 32 : ℝ) := by
    norm_num [truncatedRun, truncatedStep, probabilities, Fin.init]
  exact ⟨(h.1 2).symm.trans hm2, (h.1 3).symm.trans hm3, h.2.1, h.2.2⟩

example : (3 / 4 : ℝ) *
    poissonBinomialPMF (trialPrefix probabilities 2 (by decide)) 1 = 3 / 8 := by
  have h := (truncated_poisson_binomial_tail_recursion 3 probabilities probabilities_valid 2
    (by decide)).2.2.1 2 (by decide)
  have hm : (truncatedRun 2 (by decide) (trialPrefix probabilities 2 (by decide))).mass 1 =
      (1 / 2 : ℝ) := by
    norm_num [truncatedRun, truncatedStep, trialPrefix, probabilities, Fin.init]
  have he : poissonBinomialPMF (trialPrefix probabilities 2 (by decide)) 1 = (1 / 2 : ℝ) :=
    (h.1 1).symm.trans hm
  rw [he]
  norm_num

example : 0 ≤ probabilities 2 *
    poissonBinomialPMF (trialPrefix probabilities 2 (by decide)) 1 := by
  exact (truncated_poisson_binomial_tail_recursion 3 probabilities probabilities_valid 2
    (by decide)).2.2.2.2.1 2 (by decide)

example : poissonBinomialTail (trialPrefix probabilities 2 (by decide)) 2 ≤
    poissonBinomialTail probabilities 2 := by
  have h := (truncated_poisson_binomial_tail_recursion 3 probabilities probabilities_valid 2
    (by decide)).2.2.2.2.2.1 2 3 (by decide) (by decide) (by decide)
  exact h

example : poissonBinomialTail probabilities 2 > (1 / 10 : ℝ) := by
  have h := (truncated_poisson_binomial_tail_recursion 3 probabilities probabilities_valid 2
    (by decide)).2.2.1 2 (by decide)
  have ht : (truncatedRun 2 (by decide) (trialPrefix probabilities 2 (by decide))).tail =
      (1 / 8 : ℝ) := by
    norm_num [truncatedRun, truncatedStep, trialPrefix, probabilities, Fin.init]
  have hp : poissonBinomialTail (trialPrefix probabilities 2 (by decide)) 2 > (1 / 10 : ℝ) := by
    have he : poissonBinomialTail (trialPrefix probabilities 2 (by decide)) 2 =
        (truncatedRun 2 (by decide) (trialPrefix probabilities 2 (by decide))).tail := h.2.1.symm
    rw [he, ht]
    norm_num
  exact (truncated_poisson_binomial_tail_recursion 3 probabilities probabilities_valid 2
    (by decide)).2.2.2.2.2.2 (1 / 10) 2 (by decide) hp

/-- `DomainsTest.Biology.TruncatedPoissonBinomialTail.cutoff_one` checks the
single retained-mass branch on three unequal probabilities. -/
public theorem cutoff_one :
    poissonBinomialTail (![1 / 2, 1 / 4, 3 / 4] : Fin 3 → ℝ) 1 = 29 / 32 ∧
    (truncatedRun 1 (by decide) (![1 / 2, 1 / 4, 3 / 4] : Fin 3 → ℝ)).operations = 12 ∧
    (truncatedRun 1 (by decide) (![1 / 2, 1 / 4, 3 / 4] : Fin 3 → ℝ)).operations ≤ 12 := by
  have h := (truncated_poisson_binomial_tail_recursion 3 probabilities probabilities_valid 1
    (by decide)).2.2.1 3 (by decide)
  have he : trialPrefix probabilities 3 (by decide) = probabilities := by
    funext i
    rfl
  rw [he] at h
  have ht : (truncatedRun 1 (by decide) probabilities).tail = (29 / 32 : ℝ) := by
    norm_num [truncatedRun, truncatedStep, probabilities, Fin.init]
  exact ⟨h.2.1.symm.trans ht, h.2.2.1, h.2.2.2⟩

end DomainsTest.Biology.TruncatedPoissonBinomialTail
