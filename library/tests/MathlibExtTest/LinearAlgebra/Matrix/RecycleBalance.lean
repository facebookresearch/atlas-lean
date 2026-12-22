/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.RecycleBalance
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for nonnegative recycle balances -/

open Matrix
open scoped ENNReal NNReal

-- The obstruction applies at the boundary, even with a reducible matrix.
example (f : Fin 2 → ℝ) (hf : ∀ i, 0 < f i) :
    ¬ ∃ x : Fin 2 → ℝ, (∀ i, 0 ≤ x i) ∧ x = f + diagonal ![0, 1] *ᵥ x := by
  refine Matrix.no_nonnegative_recycle_balance_of_spectralRadius_ge_one ?_ hf ?_
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [diagonal_apply]
  · have hspec : (1 : ℂ) ∈ spectrum ℂ ((diagonal ![0, 1]).map (algebraMap ℝ ℂ)) := by
      rw [diagonal_map (map_zero _), spectrum_diagonal]
      exact ⟨1, by norm_num⟩
    rw [spectralRadius_eq_of_unital]
    exact le_iSup₂_of_le (1 : ℂ) hspec (by simp)

-- If the second input is zero, the same matrix admits a nonnegative balance.
example :
    ∃ x : Fin 2 → ℝ, (∀ i, 0 ≤ x i) ∧ x = ![1, 0] + diagonal ![0, 1] *ᵥ x := by
  refine ⟨![1, 0], ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num
  · ext i
    fin_cases i <;> norm_num [mulVec_diagonal]
