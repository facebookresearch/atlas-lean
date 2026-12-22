/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.ParallelSumRange
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Parallel sums with singular sums and noncommuting projections -/

open Matrix LinearMap WithLp

namespace ParallelImageTests

-- Unequal singular matrices with a common kernel have a parallel sum whose range is
-- the whole first axis, not merely a subspace of it.
example (a b : ℝ) : let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 0]
    let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![3, 0]
    ![a, b] ∈ range (A * (A + B).moorePenrose * B).mulVecLin ↔ b = 0 := by
  intro A B
  have hA : A.PosSemidef := posSemidef_diagonal_iff.mpr (by intro i; fin_cases i <;> norm_num)
  have hB : B.PosSemidef := posSemidef_diagonal_iff.mpr (by intro i; fin_cases i <;> norm_num)
  rw [range_parallelSum_eq_inf hA hB]; constructor
  · rintro ⟨⟨u, h⟩, _⟩; have hb := congrFun h 1
    simpa [A, mulVec_diagonal] using hb.symm
  · rintro rfl; constructor
    · refine ⟨![a / 2, 0], ?_⟩; funext i; fin_cases i <;> norm_num [A, mulVec_diagonal]; ring
    · refine ⟨![a / 3, 0], ?_⟩; funext i; fin_cases i <;> norm_num [B, mulVec_diagonal]; ring

private abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ
private abbrev P : Mat := diagonal ![1, 1, 0]
private noncomputable abbrev Q : Mat := !![1, 0, 0; 0, 1 / 2, 1 / 2; 0, 1 / 2, 1 / 2]

-- These two plane projections do not commute, and their intersection is the first axis.
example (x : EuclideanSpace ℝ (Fin 3)) :
    (((2 : ℝ) • (P * (P + Q).moorePenrose * Q)).toEuclideanLin x) =
      EuclideanSpace.single 0 (x 0) ∧ P * Q ≠ Q * P := by
  have p₁ : P.IsSymm := isSymm_diagonal _
  have p₂ : P * P = P := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [P, diagonal, Matrix.mul_apply, Fin.sum_univ_three]
  have q₁ : Q.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have q₂ : Q * Q = Q := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Q, Matrix.mul_apply, Fin.sum_univ_three]
  constructor
  · rw [twice_parallelSum_eq_starProjection_inf p₁ p₂ q₁ q₂]
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · constructor
      · refine ⟨EuclideanSpace.single 0 (x 0), ?_⟩
        ext i; fin_cases i <;> simp [toLpLin_apply, P]
      · refine ⟨EuclideanSpace.single 0 (x 0), ?_⟩
        ext i; fin_cases i <;> simp [toLpLin_apply, Q, mulVec_single]
    · rintro w ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
      have hz : w 2 = 0 := by
        simpa [toLpLin_apply, P, mulVec_diagonal] using congrArg (fun z ↦ z 2) hu.symm
      have eq : w 1 = w 2 := by rw [← hv]; rfl
      rw [inner_sub_left, EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_single_left]
      simp [star_trivial, dotProduct, Fin.sum_univ_three, eq, hz]; ring
  · intro e
    have h := congrArg (fun T : Mat ↦ T 1 2) e
    norm_num [P, Q, diagonal, Matrix.mul_apply, Fin.sum_univ_three] at h

end ParallelImageTests
