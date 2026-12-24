/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.LambdaPartitionSFS
public import DomainsTest.Biology.PopulationGenetics.Coalescent.LambdaPartitionCoalescent

/-!
# Tests for the family lengths and the site frequency spectrum of the Λ-coalescent

For two Bolthausen–Sznitman genes driven by `rootSteps`, which merge after time `1` and stay at
the root: `ℓ_{2,1} = 2`, `ℓ_{2,2} = 0` and `ℓ_{2,0} = 0`, which add up to the total length `2`;
given these steps the number of singleton mutations is Poisson with mean `2 μ`, for a mutation rate
`μ` per lineage per unit time, and no mutation is carried by both genes. In general `ℓ_{n,1}` is
the external length, the genealogy keeps its law when the mutations are added, and a zero mutation
rate puts no mutation anywhere.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset unitInterval
open scoped ENNReal NNReal

namespace DomainsTest.Biology.PopulationGenetics.Coalescent.LambdaPartitionSFS

open MathlibExt.Biology.PopulationGenetics.Coalescent
open MathlibExt.Biology.PopulationGenetics.Coalescent.PartitionCoalescent
open MathlibExt.Biology.PopulationGenetics.Coalescent.LambdaPartitionCoalescent
open Domains.Biology.PopulationGenetics.Coalescent.LambdaPartitionSFS
open DomainsTest.Biology.PopulationGenetics.Coalescent.LambdaPartitionCoalescent

/-! ### Family lengths -/

/-- The branches that subtend one gene are the external branches. -/
example (Λ : Measure I) [IsFiniteMeasure Λ] (n : ℕ) :
    familyLength Λ n 1 = externalLength Λ n :=
  familyLength_one Λ n

/-- The family lengths add up to the total length. -/
example (Λ : Measure I) [IsFiniteMeasure Λ] (n : ℕ) (ω) :
    ∑ b ∈ range (n + 1), familyLength Λ n b ω = totalLength Λ n ω :=
  sum_familyLength Λ n ω

/-- Bolthausen–Sznitman, two genes, `rootSteps`: both branches subtend one gene and last for time
`1`, so `ℓ_{2,1} = 2`. -/
theorem familyLength_rootSteps_one : familyLength volume 2 1 rootSteps = 2 := by
  rw [familyLength, tsum_eq_single 0]
  · have h0 : #(ctmcJumpChain ⊥ rootSteps 0).parts = 2 := by
      change #(⊥ : SamplePartition 2).parts = 2
      rw [Finpartition.card_bot, card_univ, Fintype.card_fin]
    have h1 : #{B ∈ (ctmcJumpChain ⊥ rootSteps 0).parts | #B = 1} = 2 := by
      change #{B ∈ (⊥ : SamplePartition 2).parts | #B = 1} = 2
      decide
    rw [ite_eq_left (by omega), h1, ctmcHoldingTime_rootSteps_zero]
    norm_num
  · intro k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [ctmcJumpChain_rootSteps_succ, ite_eq_right (by simp [oneBlock])]

/-- No branch below the root subtends both of two genes: `ℓ_{2,2} = 0`. -/
example : familyLength volume 2 2 rootSteps = 0 :=
  familyLength_eq_zero_of_le volume le_rfl rootSteps

/-- No branch subtends no gene: `ℓ_{2,0} = 0`. -/
example : familyLength volume 2 0 rootSteps = 0 :=
  familyLength_zero volume 2 rootSteps

/-! ### The site frequency spectrum -/

/-- Adding the mutations leaves the law of the genealogy unchanged. -/
example (Λ : Measure I) [IsFiniteMeasure Λ] (n : ℕ) (μ : ℝ≥0) :
    (sfsMeasure Λ n μ).fst = inputMeasure Λ n :=
  Measure.fst_compProd _ _

/-- Bolthausen–Sznitman, two genes, `rootSteps`: given these steps, the number of mutations carried
by exactly one gene is Poisson with mean `μ ℓ_{2,1} = 2 μ`. -/
example (μ : ℝ≥0) :
    (familySFSKernel volume 2 μ rootSteps).map (fun N => N 1) = poissonMeasure (μ * 2) := by
  rw [map_familySFSKernel_apply, familyLength_rootSteps_one]
  rfl

/-- Bolthausen–Sznitman, two genes, `rootSteps`: no mutation is carried by both genes. -/
example (μ : ℝ≥0) :
    (familySFSKernel volume 2 μ rootSteps).map (fun N => N 2) = Measure.dirac 0 := by
  rw [map_familySFSKernel_apply, familyLength_eq_zero_of_le volume le_rfl rootSteps,
    ENNReal.toNNReal_zero, mul_zero, poissonMeasure_zero]

/-- With mutation rate `0`, given any genealogy, no mutation is carried by any number of genes. -/
example (Λ : Measure I) [IsFiniteMeasure Λ] (n : ℕ) (ω) (b : ℕ) :
    (familySFSKernel Λ n 0 ω).map (fun N => N b) = Measure.dirac 0 := by
  rw [map_familySFSKernel_apply, zero_mul, poissonMeasure_zero]

end DomainsTest.Biology.PopulationGenetics.Coalescent.LambdaPartitionSFS
