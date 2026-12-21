/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.Coalescent.PiecewiseSpectraAttainedBoundaryFourTwo

/-!
# Attained boundary tests

## Main results

The tests
`DomainsTest.Biology.PopulationGenetics.Coalescent.PiecewiseSpectraAttainedBoundaryFourTwo.constant_size_boundary`,
`DomainsTest.Biology.PopulationGenetics.Coalescent.PiecewiseSpectraAttainedBoundaryFourTwo.positive_size_jump`,
and
`DomainsTest.Biology.PopulationGenetics.Coalescent.PiecewiseSpectraAttainedBoundaryFourTwo.negative_size_jump`
apply the boundary characterization to a constant history and to two positive-size,
two-epoch histories with factor one half and opposite nonzero size jumps.
-/

open Domains.Biology.PopulationGenetics.Coalescent
open PiecewiseSpectra (coalSet epochSum mem_coalSet_iff_epochSum attained_boundary_four_two)
open Set

namespace DomainsTest.Biology.PopulationGenetics.Coalescent.PiecewiseSpectraAttainedBoundaryFourTwo

private theorem constant_size_boundary :
    (![2 / 3, 2 / 9, 1 / 9] : Fin 3 → ℝ) ∈
      (PiecewiseSpectra.normalize '' coalSet 4 2) ∩
        intrinsicFrontier ℝ (PiecewiseSpectra.normalize '' coalSet 4 2) := by
  rw [attained_boundary_four_two]
  exact mem_singleton _

private theorem positive_size_jump :
    (![576 / 785, 144 / 785, 65 / 785] : Fin 3 → ℝ) ∈ PiecewiseSpectra.normalize '' coalSet 4 2 ∧
      (![576 / 785, 144 / 785, 65 / 785] : Fin 3 → ℝ) ∉
        intrinsicFrontier ℝ (PiecewiseSpectra.normalize '' coalSet 4 2) := by
  let c : Fin 3 → ℝ := ![3 / 2, 3 / 8, 65 / 384]
  have hc : c ∈ coalSet 4 2 := by
    refine (mem_coalSet_iff_epochSum (n := 4) (k := 2) (by decide) c).mpr
      ⟨(fun j => if j = 0 then (1 / 2 : ℝ) else 0),
        (fun j => if j = 0 then (1 : ℝ) else 2), ?_, ?_, ?_, ?_⟩
    · intro j hj
      have : j = 0 := by omega
      subst j
      norm_num
    · norm_num
    · intro j _
      dsimp only
      split <;> norm_num
    · intro i
      fin_cases i <;> norm_num [c, epochSum, Finset.sum_range_succ, Nat.choose]
  have hz : (![576 / 785, 144 / 785, 65 / 785] : Fin 3 → ℝ) ∈
      PiecewiseSpectra.normalize '' coalSet 4 2 := by
    refine ⟨c, hc, ?_⟩
    ext i
    fin_cases i <;> norm_num [PiecewiseSpectra.normalize, c, Fin.sum_univ_succ]
  refine ⟨hz, fun hf => ?_⟩
  have he : (![576 / 785, 144 / 785, 65 / 785] : Fin 3 → ℝ) ∈
      (PiecewiseSpectra.normalize '' coalSet 4 2) ∩
        intrinsicFrontier ℝ (PiecewiseSpectra.normalize '' coalSet 4 2) := ⟨hz, hf⟩
  rw [attained_boundary_four_two, mem_singleton_iff] at he
  have h0 := congrFun he 0
  norm_num at h0

private theorem negative_size_jump :
    (![576 / 943, 240 / 943, 127 / 943] : Fin 3 → ℝ) ∈ PiecewiseSpectra.normalize '' coalSet 4 2 ∧
      (![576 / 943, 240 / 943, 127 / 943] : Fin 3 → ℝ) ∉
        intrinsicFrontier ℝ (PiecewiseSpectra.normalize '' coalSet 4 2) := by
  let c : Fin 3 → ℝ := ![3 / 2, 5 / 8, 127 / 384]
  have hc : c ∈ coalSet 4 2 := by
    refine (mem_coalSet_iff_epochSum (n := 4) (k := 2) (by decide) c).mpr
      ⟨(fun j => if j = 0 then (1 / 2 : ℝ) else 0),
        (fun j => if j = 0 then (2 : ℝ) else 1), ?_, ?_, ?_, ?_⟩
    · intro j hj
      have : j = 0 := by omega
      subst j
      norm_num
    · norm_num
    · intro j _
      dsimp only
      split <;> norm_num
    · intro i
      fin_cases i <;> norm_num [c, epochSum, Finset.sum_range_succ, Nat.choose]
  have hz : (![576 / 943, 240 / 943, 127 / 943] : Fin 3 → ℝ) ∈
      PiecewiseSpectra.normalize '' coalSet 4 2 := by
    refine ⟨c, hc, ?_⟩
    ext i
    fin_cases i <;> norm_num [PiecewiseSpectra.normalize, c, Fin.sum_univ_succ]
  refine ⟨hz, fun hf => ?_⟩
  have he : (![576 / 943, 240 / 943, 127 / 943] : Fin 3 → ℝ) ∈
      (PiecewiseSpectra.normalize '' coalSet 4 2) ∩
        intrinsicFrontier ℝ (PiecewiseSpectra.normalize '' coalSet 4 2) := ⟨hz, hf⟩
  rw [attained_boundary_four_two, mem_singleton_iff] at he
  have h0 := congrFun he 0
  norm_num at h0

end DomainsTest.Biology.PopulationGenetics.Coalescent.PiecewiseSpectraAttainedBoundaryFourTwo
