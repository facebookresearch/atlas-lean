/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.ParallelSumEnergy
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Singular parallel-sum energy tests -/

open Matrix

namespace ParallelSumTests

private abbrev M := Matrix (Fin 2) (Fin 2) ℝ
private abbrev P : M := diagonal ![2, 0]
private abbrev Q : M := diagonal ![6, 0]
private noncomputable abbrev G : M := diagonal ![1 / 8, 0]

private lemma pinv_sum : (P + Q).moorePenrose = G := by
  symm; apply IsMoorePenroseInverse.eq_moorePenrose
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [P, Q, G, diagonal, Matrix.mul_apply, Fin.sum_univ_two, transpose_apply]

-- Both summands and their sum kill the second coordinate. The explicit split has
-- second coordinate zero, but every split with first coordinate 3a/4 minimizes.
example (a b : ℝ) : let x := ![a, b]
    let energy := fun u : Fin 2 → ℝ ↦ u ⬝ᵥ P *ᵥ u + (x - u) ⬝ᵥ Q *ᵥ (x - u)
    IsLeast (Set.range energy) (3 * a ^ 2 / 2) ∧ energy ![3 * a / 4, 0] = 3 * a ^ 2 / 2 ∧
      ∀ u, energy u = 3 * a ^ 2 / 2 ↔ u 0 = 3 * a / 4 := by
  intro x energy
  have hp : P.PosSemidef := posSemidef_diagonal_iff.mpr (by intro i; fin_cases i <;> norm_num)
  have hq : Q.PosSemidef := posSemidef_diagonal_iff.mpr (by intro i; fin_cases i <;> norm_num)
  obtain ⟨least, att, all⟩ := isLeast_parallelSum_energy hp hq x
  have value : x ⬝ᵥ (P * (P + Q).moorePenrose * Q) *ᵥ x = 3 * a ^ 2 / 2 := by
    rw [pinv_sum]; simp [P, Q, G, x, diagonal, Matrix.mul_apply, mulVec, dotProduct,
      Fin.sum_univ_two]; ring
  have split : (P + Q).moorePenrose *ᵥ (Q *ᵥ x) = ![3 * a / 4, 0] := by
    rw [pinv_sum]; funext i; fin_cases i <;> simp [Q, G, x, mulVec_diagonal]; ring
  rw [value] at least all att; rw [split] at att
  refine ⟨least, att, fun u ↦ ?_⟩
  rw [show energy u = _ from rfl, all]
  constructor
  · intro h; have h₀ := congrFun h 0; simp [P, Q, x, mulVec_diagonal, vecHead] at h₀; linarith
  · intro h; funext i; fin_cases i <;> simp [P, Q, x, h, mulVec_diagonal, vecHead]; ring

-- Noncommuting rank-one PSD matrices need not share a positive direction in their
-- ranges. Here a zero-cost split exists for every x, even though neither matrix is zero.
example (a b : ℝ) : let A : M := diagonal ![1, 0]
    let B := gram ℝ (fun _ : Fin 2 ↦ (1 : ℝ))
    let x := ![a, b]
    x ⬝ᵥ (A * (A + B).moorePenrose * B) *ᵥ x = 0 := by
  intro A B x
  have hA : A.PosSemidef := posSemidef_diagonal_iff.mpr (by intro i; fin_cases i <;> norm_num)
  have hB : B.PosSemidef := posSemidef_gram ℝ _
  let u := ![0, a + b]
  have au : A *ᵥ u = 0 := by funext i; fin_cases i <;> simp [A, u, mulVec_diagonal]
  have bv : B *ᵥ (x - u) = 0 := by
    funext i; simp [B, x, u, mulVec, dotProduct, Fin.sum_univ_two]
  have eq := ((isLeast_parallelSum_energy hA hB x).2.2 u).mpr (au.trans bv.symm)
  simpa only [au, bv, dotProduct_zero, add_zero] using eq.symm

end ParallelSumTests
