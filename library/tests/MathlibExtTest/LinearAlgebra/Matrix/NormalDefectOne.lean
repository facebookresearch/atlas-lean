/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.NormalDefectOne
import Mathlib.LinearAlgebra.Matrix.Notation

open Matrix Matrix.NormalDefect

namespace MathlibExtTest.LinearAlgebra.Matrix.NormalDefectOne

-- The truncated shift completes to a cyclic permutation by adding just one coordinate.
private def shift : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]

example : HasNormalDefectOne shift := by
  refine ⟨fun h ↦ ?_, fromBlocks shift (of fun i (_ : Unit) ↦ ![0, 1] i)
    (of fun (_ : Unit) j ↦ ![1, 0] j) 0, rfl, ?_⟩
  · have e := congrFun (congrFun h 0) 0
    norm_num [shift, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply] at e
  · ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j
    all_goals norm_num [fromBlocks, shift, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
      conjTranspose_apply]

-- Rank two alone does not suffice. The cyclic shift below has consecutive edge weights 2,2,1,1,1.
-- The fourth-index component of the projected equation forces its first scalar to vanish.
private def weighted : Matrix (Fin 5) (Fin 5) ℂ :=
  !![0, 0, 0, 0, 1; 2, 0, 0, 0, 0; 0, 2, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0]
private def delta : Fin 5 → ℂ := ![3, 0, -3, 0, 0]

private lemma self_comm : weightedᴴ * weighted - weighted * weightedᴴ = diagonal delta := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [weighted, delta, Matrix.mul_apply, vecMul, dotProduct, Fin.sum_univ_succ,
      diagonal_apply, show (starRingEnd ℂ) 2 = 2 by simpa using map_ofNat (starRingEnd ℂ) 2]

example : (weightedᴴ * weighted - weighted * weightedᴴ).rank = 2 ∧
    ¬ HasNormalDefectOne weighted := by
  classical
  constructor
  · rw [self_comm, rank_diagonal, Fintype.card_subtype, Finset.card_filter, Fin.sum_univ_succ]
    norm_num [delta, Fin.sum_univ_succ]
  · intro h
    let u : Fin 5 → ℂ := Pi.single 0 1
    let v : Fin 5 → ℂ := Pi.single 2 1
    have eu : (weightedᴴ * weighted - weighted * weightedᴴ) *ᵥ u = (3 : ℂ) • u := by
      rw [self_comm]; ext i; fin_cases i <;> norm_num [u, mulVec_diagonal, delta, Pi.single_apply]
    have ev : (weightedᴴ * weighted - weighted * weightedᴴ) *ᵥ v = (-3 : ℂ) • v := by
      rw [self_comm]; ext i; fin_cases i <;> norm_num [v, mulVec_diagonal, delta, Pi.single_apply]
    obtain ⟨a, b, diff, proj⟩ := ((hasNormalDefectOne_iff_projected weighted).mp h).2 3 u v
      (by norm_num) (by simp [u]) (by simp [v]) eu ev
    have e := congrFun proj 4
    norm_num [weighted, u, v, Matrix.one_apply, vecMulVec_apply, mulVec, dotProduct,
      Fin.sum_univ_succ, Pi.single_apply] at e
    rw [e] at diff; norm_num at diff; nlinarith [sq_nonneg ‖b‖]

end MathlibExtTest.LinearAlgebra.Matrix.NormalDefectOne
