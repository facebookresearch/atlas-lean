/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.SiteAlleleFrequency
import Mathlib.Tactic.NormNum

/-!
# Tests of the site allele frequency likelihood and its EM iteration

The first component of the realization is the site likelihood. For one haploid sample without
reads, every dosage explains the (empty) reads with probability one, so the site likelihood is
one and the EM step returns the current allele frequency.
-/

namespace DomainsTest.Biology.SiteAlleleFrequency

open WantedExt.Biology.SiteAlleleFrequencyWanted WantedExt.Biology.GenotypeLikelihoodWanted
open MeasureTheory ProbabilityTheory
open scoped unitInterval

-- The first component of the realization is the site likelihood.
example (n : ℕ) (m k l : Fin n → ℕ) (ε : (i : Fin n) → Fin (k i) → unitInterval)
    (hm : ∀ i, 1 ≤ m i) (hl : ∀ i, l i ≤ k i) :
    (site_allele_frequency_likelihood_em n m k l ε hm hl).1.1 = siteLikelihood n m k l ε :=
  funext fun ψ => ((site_allele_frequency_likelihood_em n m k l ε hm hl).2.1 ψ).1.symm

-- Without reads, a haploid sample's read likelihood is one at both dosages.
private lemma readLaw_noReads (e : Fin 0 → unitInterval) (g : ℕ) (hg : g ≤ 1) :
    (readLaw 1 g 0 e).real {orderedReads 0 0} = 1 := by
  have h := (genotype_likelihood 1 (fun _ => 1) (fun _ => g) (fun _ => 0) (fun _ => 0)
    (fun _ => e) (fun _ => le_rfl) (fun _ => hg) (fun _ => le_rfl)).1 0
  simpa [likelihoodFormula] using h

-- One haploid sample without reads: the site likelihood is one.
example (ε : (i : Fin 1) → Fin 0 → unitInterval) (ψ : unitInterval) :
    siteLikelihood 1 (fun _ => 1) (fun _ => 0) (fun _ => 0) ε ψ = 1 := by
  rw [siteLikelihood_eq_prod_sum 1 _ _ _ ε (fun _ => le_rfl) ψ]
  simp [Finset.sum_range_succ, readLaw_noReads (ε 0) 0 (by norm_num),
    readLaw_noReads (ε 0) 1 le_rfl]

-- One haploid sample without reads: the EM step returns the current allele frequency.
example (ε : (i : Fin 1) → Fin 0 → unitInterval) (ψ : unitInterval) :
    emStep 1 (fun _ => 1) (fun _ => 0) (fun _ => 0) ε ψ = ψ := by
  rw [emStep_eq_sum_div 1 _ _ _ ε (fun _ => le_rfl) ψ (by
    simp [Finset.sum_range_succ, readLaw_noReads (ε 0) 0 (by norm_num),
      readLaw_noReads (ε 0) 1 le_rfl])]
  simp [Finset.sum_range_succ, readLaw_noReads (ε 0) 0 (by norm_num),
    readLaw_noReads (ε 0) 1 le_rfl]

end DomainsTest.Biology.SiteAlleleFrequency
