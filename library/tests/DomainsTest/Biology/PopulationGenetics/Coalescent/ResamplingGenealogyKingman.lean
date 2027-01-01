/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.Coalescent.ResamplingGenealogyKingman

/-! # Observation times for weighted resampling genealogies -/

namespace DomainsTest.Biology.PopulationGenetics.Coalescent.ResamplingGenealogyKingman

open MeasureTheory Filter Topology
open scoped ENNReal
open MathlibExt.Biology.PopulationGenetics.Coalescent.PartitionCoalescent
open MathlibExt.Biology.PopulationGenetics.Coalescent.CanningsKingman
open Domains.Biology.PopulationGenetics.Coalescent.ResamplingGenealogy
open WantedExt.Biology.PopulationGenetics.Coalescent.ResamplingGenealogyKingmanWanted

/-- At times `0, u, u`, the first observation is generation one, not generation zero.
The other two states must agree, in which case the limit is the one-time law at `u`. -/
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : (N : ℕ) → Ω → ℕ → Fin N → Fin N) (hA : ∀ N, Measurable (A N))
    (hRA : ∀ N, RandomAssignment μ (A N))
    (hD : ∀ s t : ℝ, 0 ≤ s → s < t → Tendsto (fun N => ∫⁻ ω,
      windowSum (fun r => ENNReal.ofReal (multipleMergerBound (A N ω r)))
        (timeChange (A N ω) s) (timeChange (A N ω) t) ∂μ) atTop (𝓝 0))
    (hc : ∀ r : ℕ, Tendsto (fun N => ∫⁻ ω, ENNReal.ofReal (pairMergerProb (A N ω r)) ∂μ)
      atTop (𝓝 0))
    (hc2 : ∀ s t : ℝ, 0 ≤ s → s < t → Tendsto (fun N => ∫⁻ ω,
      windowSum (fun r => ENNReal.ofReal (pairMergerProb (A N ω r) ^ 2))
        (timeChange (A N ω) s) (timeChange (A N ω) t) ∂μ) atTop (𝓝 0))
    (hτ : ∀ s t : ℝ, 0 ≤ s → s < t → ∃ C > 0, ∀ᶠ N in atTop,
      ∫⁻ ω, ((timeChange (A N ω) t - timeChange (A N ω) s : ℕ∞) : ℝ≥0∞) ∂μ ≤
        ENNReal.ofReal (C * N))
    (n : ℕ) (u : ℝ) (hu : 0 ≤ u) (ξ η : SamplePartition n) :
    Tendsto (fun N => μ.real {ω | genealogy n (A N ω) 1 = ⊥ ∧
      genealogy n (A N ω) (timeChange (A N ω) u).toNat = ξ ∧
      genealogy n (A N ω) (timeChange (A N ω) u).toNat = η}) atTop
      (𝓝 (if ξ = η then timeLaw n u ξ else 0)) := by
  have ht : Monotone (![0, u, u] : Fin 3 → ℝ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have h := tendsto_fdd_genealogy_timeChange μ A hA hRA hD hc hc2 hτ n (k := 2)
    ![0, u, u] le_rfl ht ![⊥, ξ, η]
  simpa [Fin.forall_fin_succ, timeChange_of_nonpos _ le_rfl, kingmanFDD, timeLaw,
    Fin.prod_univ_succ, Matrix.one_apply, mul_ite] using h

end DomainsTest.Biology.PopulationGenetics.Coalescent.ResamplingGenealogyKingman
