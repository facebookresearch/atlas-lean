/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.KruskalWallisDistributionFree
import MathlibExt.Probability.Statistics.KruskalWallisMean
import Mathlib.Tactic.NormNum

open MeasureTheory
open MathlibExt.Probability.Statistics.KruskalWallis
open WantedExt.Probability.Statistics.KruskalWallisWanted

-- The statement includes the empty input; its existing model value is -3.
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {C : ℕ} (g : Fin 0 → Fin C) :
    μ.real {_ω | ∃ σ : Equiv.Perm (Fin 0), kruskalWallis g σ = -3} = 1 := by
  simp [kruskalWallis]

-- Two singleton samples give the constant statistic 1, for either ranking.
example (σ : Equiv.Perm (Fin 2)) : kruskalWallis (fun i : Fin 2 => i) σ = 1 := by
  have h0 : (σ 0 : ℕ) = 0 ∨ (σ 0 : ℕ) = 1 := by omega
  have h1 : (σ 1 : ℕ) = 0 ∨ (σ 1 : ℕ) = 1 := by omega
  have hne : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  · exact (hne (Fin.ext (h0.trans h1.symm))).elim
  · norm_num [kruskalWallis, rankSum, sampleSize, Finset.sum_filter, Fin.sum_univ_two,
      Finset.card_filter, h0, h1]
  · norm_num [kruskalWallis, rankSum, sampleSize, Finset.sum_filter, Fin.sum_univ_two,
      Finset.card_filter, h0, h1]
  · exact (hne (Fin.ext (h0.trans h1.symm))).elim

#print axioms kruskalWallis_distributionFree
#print axioms MathlibExt.Probability.Statistics.KruskalWallis.kruskalWallis_mean
