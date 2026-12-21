/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.RankMetricStability

/-! # Tests for the normalized rank -/

-- `diag (1, 0)` in dimension two has normalized rank `1 / 2`.
example : Matrix.normalizedRank (Matrix.diagonal (![1, 0] : Fin 2 → ℂ)) = 1 / 2 := by
  have hcard : Fintype.card {i : Fin 2 // (![1, 0] : Fin 2 → ℂ) i ≠ 0} = 1 := by
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨0, by simp⟩, fun ⟨i, hi⟩ => ?_⟩
    fin_cases i
    · rfl
    · simp at hi
  show ((Matrix.diagonal (![1, 0] : Fin 2 → ℂ)).rank : ℝ) / (2 : ℝ) = 1 / 2
  rw [Matrix.rank_diagonal, hcard]
  norm_num

-- The empty identity has normalized rank zero.
example : Matrix.normalizedRank (1 : Matrix (Fin 0) (Fin 0) ℂ) = 0 := by
  simp [Matrix.normalizedRank]
