/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.InformationRetrieval.PageRankConvergence
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Two-state tests for the PageRank contraction and its stationary vector -/

open Matrix Cslib.InformationRetrieval.PageRank

namespace CSLibExtTest.InformationRetrieval.PageRankConvergence

private abbrev swapMatrix : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
private abbrev start : Fin 2 → ℝ := ![1, 0]
private noncomputable abbrev stationary : Fin 2 → ℝ := ![2 / 3, 1 / 3]

private theorem swap_stochastic : swapMatrix ∈ colStochastic ℝ (Fin 2) := by
  rw [mem_colStochastic_iff_sum]
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [swapMatrix]
  · intro j
    fin_cases j <;> norm_num [swapMatrix, Fin.sum_univ_two]

private theorem start_prob : IsProbVec start := by
  constructor
  · intro i
    fin_cases i <;> norm_num [start]
  · norm_num [start, Fin.sum_univ_two]

private theorem stationary_prob : IsProbVec stationary := by
  constructor
  · intro i
    fin_cases i <;> norm_num [stationary]
  · norm_num [stationary, Fin.sum_univ_two]

private theorem stationary_fixed : googleMatrix swapMatrix start (1 / 2) *ᵥ stationary =
    stationary := by
  funext i
  fin_cases i <;> norm_num [mulVec_apply_eq_sum, googleMatrix, swapMatrix, start,
    stationary, Fin.sum_univ_two]

-- The same stationary witness controls every iterate from the nonstationary start `(1, 0)`.
example (k : ℕ) : l1Norm (googleMatrix swapMatrix start (1 / 2) ^ k *ᵥ start - stationary) ≤
    (1 / 2 : ℝ) ^ k * (2 / 3) := by
  obtain ⟨_, _, π, _, _, hunique, _, hrate⟩ := googleMatrix_contraction_and_stationary_rate
    (α := (1 / 2 : ℝ)) swap_stochastic start_prob (by norm_num) (by norm_num)
  have hπ := hunique stationary stationary_prob stationary_fixed
  rw [← hπ] at hrate
  have hd : l1Norm (start - stationary) = 2 / 3 := by
    norm_num [l1Norm, start, stationary, Fin.sum_univ_two]
  simpa only [hd] using hrate start start_prob k

-- The two-start estimate is not limited to probability vectors or to stochastic teleportation.
example (k : ℕ) :
    let G := googleMatrix swapMatrix ![-3, 4] 2
    l1Norm (G ^ k *ᵥ ![-1, 2] - G ^ k *ᵥ ![2, -1]) ≤ (2 : ℝ) ^ k * 6 := by
  have hd : l1Norm ((![-1, 2] : Fin 2 → ℝ) - ![2, -1]) = 6 := by
    norm_num [l1Norm, Fin.sum_univ_two]
  simpa only [hd] using googleMatrix_pow_l1_sub_le (α := (2 : ℝ))
    (x := ![-1, 2]) (y := ![2, -1]) swap_stochastic ![-3, 4] (by norm_num)
    (by norm_num [Fin.sum_univ_two]) k

-- At one step the factor is sharp for the two distinct point masses.
example : l1Norm (googleMatrix swapMatrix start (1 / 2) *ᵥ start -
    googleMatrix swapMatrix start (1 / 2) *ᵥ ![0, 1]) =
    (1 / 2 : ℝ) * l1Norm (start - ![0, 1]) := by
  norm_num [l1Norm, start, swapMatrix, googleMatrix, mulVec_apply_eq_sum, Fin.sum_univ_two,
    vecHead, vecTail]

-- Dropping the equal-mass hypothesis would make the strict factor false: the positive-mass
-- stationary vector has norm one before and after the step.
example : (1 / 2 : ℝ) * l1Norm stationary <
    l1Norm (googleMatrix swapMatrix start (1 / 2) *ᵥ stationary) := by
  rw [stationary_fixed]
  norm_num [l1Norm, stationary, Fin.sum_univ_two]

end CSLibExtTest.InformationRetrieval.PageRankConvergence
