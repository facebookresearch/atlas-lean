/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.SketchPseudoinverseRecovery
import MathlibExt.LinearAlgebra.Matrix.RankManifold
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A rectangular rank-one matrix with arbitrary one-column sketches -/

open Matrix

namespace SketchRecoveryTests

private abbrev A : Matrix (Fin 2) (Fin 3) ℝ := vecMulVec ![1, 2] ![1, 3, 0]

private lemma rank_one_iff_ne {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (h : M.rank ≤ 1) :
    M.rank = 1 ↔ M ≠ 0 := by
  exact (show M.rank = 1 ↔ M.rank ≠ 0 by omega).trans (Matrix.rank_eq_zero_iff M).not

-- A left or a right sketch can separately lose the one signal direction. When neither does,
-- the 1×3 and 2×1 sketches reconstruct the whole 3×2 pseudoinverse from their scalar core.
example (a b c d e : ℝ) : let P : Matrix (Fin 2) (Fin 1) ℝ := !![a; b]
    let Q : Matrix (Fin 3) (Fin 1) ℝ := !![c; d; e]
    (Pᵀ * A).moorePenrose * (Pᵀ * A * Q) * (A * Q).moorePenrose = A.moorePenrose ↔
      a + 2 * b ≠ 0 ∧ c + 3 * d ≠ 0 := by
  intro P Q
  have ha : A.rank = 1 := (rank_one_iff_ne A (rank_vecMulVec_le _ _)).mpr (by
    intro h; have v := congrArg (fun M : Matrix (Fin 2) (Fin 3) ℝ ↦ M 0 0) h
    norm_num [A, vecMulVec] at v)
  rw [sketch_moorePenrose_eq_iff_rank, ha, rank_one_iff_ne _ (rank_le_height _),
    rank_one_iff_ne _ (rank_le_width _)]
  have l : Pᵀ * A = !![a + 2 * b, 3 * (a + 2 * b), 0] := by
    ext i j; fin_cases i; fin_cases j <;>
      simp [P, A, vecMulVec, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have r : A * Q = !![c + 3 * d; 2 * (c + 3 * d)] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Q, A, vecMulVec, Matrix.mul_apply, Fin.sum_univ_three]; ring
  rw [l, r]; apply and_congr <;> apply not_congr
  · constructor
    · intro h; exact congrArg (fun M : Matrix (Fin 1) (Fin 3) ℝ ↦ M 0 0) h
    · intro h; ext i j; fin_cases i; fin_cases j <;> simp [h]
  · constructor
    · intro h; exact congrArg (fun M : Matrix (Fin 2) (Fin 1) ℝ ↦ M 0 0) h
    · intro h; ext i j; fin_cases i <;> fin_cases j <;> simp [h]

end SketchRecoveryTests
