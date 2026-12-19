/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.HaploidTwoLocusMutation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for two-locus haploid selection with uniform mutation

* With the fitnesses `W = [[2, 1], [1, 2]]` on two alleles and `τ = 1/4`, the uniform frequencies
  satisfy the equilibrium equations, both sides being `3`, so they are a fixed point.
* With the same `W` and `τ = 0`, the point where both loci carry only the first allele is a fixed
  point at which `(W q)₂ = 1` differs from the mean fitness `2`; it satisfies the first form of the
  equilibrium equations, from which the theorem also gives that it is fixed.
* With `τ = 1/2 = 1/n`, one step maps every pair of vectors to the uniform frequencies.
* With `τ = 1/4`, the potential strictly increases from `((1/4, 3/4), (1/2, 1/2))`, which is not
  fixed.
-/

namespace DomainsTest.Biology.PopulationGenetics.HaploidTwoLocusMutation

open Domains.Biology.PopulationGenetics.HaploidTwoLocusMutation
open MathlibExt.GameTheory.CoordinationReplicator
open scoped Matrix

/-- The haplotype fitnesses `[[2, 1], [1, 2]]` on two alleles. -/
def W : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]

theorem W_pos (i j : Fin 2) : 0 < W i j := by
  fin_cases i <;> fin_cases j <;> norm_num [W]

/-- The uniform allele frequencies at both loci. -/
noncomputable def uniform : (Fin 2 → ℝ) × (Fin 2 → ℝ) := (fun _ => 1 / 2, fun _ => 1 / 2)

theorem uniform_mem : uniform ∈ Set.range (profileVec (M := Fin 2) (N := Fin 2)) := by
  rw [mem_range_profileVec_iff]
  refine ⟨fun _ => by norm_num [uniform], ?_, fun _ => by norm_num [uniform], ?_⟩ <;>
    norm_num [uniform, Fin.sum_univ_two]

theorem payoff_uniform : payoff W uniform = 3 / 2 := by
  norm_num [payoff, uniform, W, dotProduct, Matrix.mulVec, Fin.sum_univ_two]

example : mutationMap W (1 / 4) uniform = uniform := by
  have h := (potential_mutationMap W_pos (τ := 1 / 4) (by norm_num) (by norm_num)).2.2.2.2.1
    (by norm_num) (by norm_num) uniform uniform_mem
  rw [h, payoff_uniform]
  constructor <;> intro i <;> fin_cases i <;>
    norm_num [uniform, W, Matrix.mulVec, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

/-- Both loci carry only their first allele. -/
noncomputable def first : (Fin 2 → ℝ) × (Fin 2 → ℝ) := (![1, 0], ![1, 0])

example : mutationMap W 0 first = first ∧ (W *ᵥ first.2) 1 = 1 ∧ payoff W first = 2 := by
  have hS : payoff W first = 2 := by
    norm_num [payoff, first, W, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  refine ⟨?_, by norm_num [first, W, Matrix.mulVec, dotProduct, Fin.sum_univ_two], hS⟩
  ext i <;> fin_cases i <;> simp only [mutationMap, replicatorMap, hS] <;>
    norm_num [first, W, Matrix.mulVec, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

example : mutationMap W 0 first = first := by
  have hmem : first ∈ Set.range (profileVec (M := Fin 2) (N := Fin 2)) := by
    rw [mem_range_profileVec_iff]
    refine ⟨fun i => ?_, ?_, fun j => ?_, ?_⟩
    · fin_cases i <;> norm_num [first]
    · norm_num [first, Fin.sum_univ_two]
    · fin_cases j <;> norm_num [first]
    · norm_num [first, Fin.sum_univ_two]
  rw [(potential_mutationMap W_pos (τ := 0) le_rfl (by norm_num)).2.2.2.1 first hmem]
  constructor <;> intro i <;> fin_cases i <;>
    norm_num [first, W, payoff, Matrix.mulVec, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

example (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : mutationMap W (1 / 2) z = uniform := by
  ext i <;> norm_num [mutationMap, uniform]

/-- A pair of allele-frequency vectors that is not fixed at `τ = 1/4`. -/
noncomputable def start : (Fin 2 → ℝ) × (Fin 2 → ℝ) := (![1 / 4, 3 / 4], ![1 / 2, 1 / 2])

example : potential W (1 / 4) start < potential W (1 / 4) (mutationMap W (1 / 4) start) := by
  have hmem : start ∈ Set.range (profileVec (M := Fin 2) (N := Fin 2)) := by
    rw [mem_range_profileVec_iff]
    refine ⟨fun i => ?_, ?_, fun j => ?_, ?_⟩
    · fin_cases i <;> norm_num [start]
    · norm_num [start, Fin.sum_univ_two]
    · fin_cases j <;> norm_num [start]
    · norm_num [start, Fin.sum_univ_two]
  have hS : payoff W start = 3 / 2 := by
    norm_num [payoff, start, W, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have hne : mutationMap W (1 / 4) start ≠ start := by
    intro h
    have h0 := congrFun (congrArg Prod.fst h) 0
    simp only [mutationMap, replicatorMap, hS] at h0
    norm_num [start, W, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
  exact (potential_mutationMap W_pos (τ := 1 / 4) (by norm_num) (by norm_num)).2.1 start hmem hne

end DomainsTest.Biology.PopulationGenetics.HaploidTwoLocusMutation
