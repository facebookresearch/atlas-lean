/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationGenetics.PooledSequencingGaussianLikelihood

/-!
# Tests for the pooled-sequencing time-series model

The pairwise recombination fraction of a locus with itself, the coverage scale of a
two-coordinate design, the fitness of a homozygote, and the likelihood-ratio statistic of
a parameter with itself.
-/

public section

namespace DomainsTest.Biology.PooledSequencingGaussianLikelihood

open Domains.Biology.PopulationGenetics.PooledSequencingGaussianLikelihood

/-- A locus does not recombine with itself. -/
example {L : ℕ} (θ : Parameters L) (j : Fin L) : pairRecombination θ j j = 0 := by
  unfold pairRecombination
  rw [Finset.prod_eq_one]
  · ring
  · intro k _
    simp only [min_self, max_self]
    split_ifs with h
    · exact absurd (lt_of_le_of_lt h.1 h.2) (lt_irrefl _)
    · rfl

/-- Two coordinates of coverage `2` each give the coverage scale `3 * 3`. -/
example : coverageScale (T := 1) (L := 1) (R := 2) (fun _ => 2) = 9 := by
  norm_num [coverageScale, Finset.prod_const, Finset.card_univ, Fintype.card_prod]

/-- A homozygote carrying the selected allele at the candidate locus has fitness `1 + s`. -/
example {L : ℕ} (θ : Parameters L) (c : Fin L) (a : Haplotype L) (ha : a c = true) :
    fitness θ c a a = 1 + θ.selection := by
  simp [fitness, ha]

/-- The likelihood-ratio statistic of a parameter against itself is `0`. -/
example {Θ : Type*} (ℓ : Θ → ℝ) (θ : Θ) : likelihoodRatioStatistic ℓ θ θ = 0 := by
  by_cases h : ℓ θ = 0 <;> simp [likelihoodRatioStatistic, h]

end DomainsTest.Biology.PooledSequencingGaussianLikelihood
