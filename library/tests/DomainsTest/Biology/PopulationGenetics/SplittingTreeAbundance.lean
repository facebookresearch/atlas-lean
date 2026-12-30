/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.SplittingTreeAbundance

/-!
# Tests for the immigrant species spectrum
-/

open ProbabilityTheory
open Domains.Biology.PopulationGenetics.SplittingTree
open Domains.Biology.PopulationGenetics.SplittingTreeImmigration

namespace DomainsTest.Biology.PopulationGenetics.SplittingTreeAbundance

variable {Ω : Type*} (T : ℕ → Ω → ℝ) (F : ℕ → Ω → Sample) (t : ℝ) (ω : Ω)

-- Before the first arrival, even the extinct class is empty.
example (h : PoissonProcess.count T t.toNNReal ω = 0) (k : ℕ) :
    abundance T F t k ω = 0 := by
  simp [abundance, h]

-- One extinct family contributes to class zero but not to the population.
example (h : PoissonProcess.count T t.toNNReal ω = 1)
    (he : popSize (F 0 ω) (t - T 0 ω) = 0) :
    abundance T F t 0 ω = 1 ∧ immTotal T F t ω = 0 := by
  simp only [abundance, Finset.card_filter, h]
  simp [immTotal, h, PoissonProcess.arrivalTime, he]

-- Two distinct founders of the same current size contribute twice to that class.
example (h : PoissonProcess.count T t.toNNReal ω = 2) (k : ℕ)
    (h₀ : popSize (F 0 ω) (t - T 0 ω) = k)
    (h₁ : popSize (F 1 ω) (t - (T 0 ω + T 1 ω)) = k) :
    abundance T F t k ω = 2 := by
  simp only [abundance, h, Finset.card_filter, Finset.sum_range_succ]
  simp [PoissonProcess.arrivalTime, Finset.sum_range_succ, h₀, h₁]

example : ∑' k, k * abundance T F t k ω = immTotal T F t ω :=
  (hasSum_mul_abundance T F t ω).tsum_eq

end DomainsTest.Biology.PopulationGenetics.SplittingTreeAbundance
