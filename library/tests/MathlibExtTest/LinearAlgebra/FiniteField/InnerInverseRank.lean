/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.FiniteField.InnerInverseRank
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.LinearMap.DivisionRing
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Matrix

namespace InnerInverseTest

private abbrev K := ZMod 3
private def A : Matrix (Fin 2) (Fin 2) K := diagonal ![1, 0]

private lemma rankA : A.rank = 1 := by
  rw [A, rank_diagonal]; decide

-- A one-by-one residual over the ternary field has two nonzero choices.
private lemma residual_card : Nat.card {Z : Matrix (Fin 1) (Fin 1) K // Z.rank = 1} = 2 := by
  have h (Z : Matrix (Fin 1) (Fin 1) K) : Z.rank = 1 ↔ Z 0 0 ≠ 0 := by
    have hh : Z = diagonal (fun _ : Fin 1 => Z 0 0) := by
      ext i j; fin_cases i; fin_cases j; simp
    conv_lhs => rw [hh, rank_diagonal]
    by_cases hz : Z 0 0 = 0 <;> simp [hz]
  rw [Nat.card_congr (Equiv.subtypeEquivRight h), Nat.card_eq_fintype_card]
  decide +kernel

-- Nine inner inverses are reflexive, and eighteen more have rank two.
example : Nat.card {G // A * G * A = A ∧ G * A * G = G} = 9 ∧
    Nat.card {G // A * G * A = A ∧ G.rank = 2} = 18 := by
  constructor
  · rw [A.natCard_reflexiveInverse, rankA]; decide
  · have hc := A.natCard_innerInverse_rank 1
    dsimp only at hc
    rw [rankA] at hc
    change Nat.card {G // A * G * A = A ∧ G.rank = 2} =
      Fintype.card K ^ 2 * Nat.card {Z : Matrix (Fin 1) (Fin 1) K // Z.rank = 1} at hc
    rw [residual_card] at hc
    exact hc.trans (by decide)

-- Over an infinite field the rank criterion still applies, independently of any count.
example : let P := diagonal (![1, 0] : Fin 2 → ℚ)
    let G := (1 : Matrix (Fin 2) (Fin 2) ℚ)
    P * G * P = P ∧ G * P * G ≠ G := by
  dsimp only
  have hP : diagonal (![1, 0] : Fin 2 → ℚ) * 1 * diagonal ![1, 0] = diagonal ![1, 0] := by
    rw [mul_one, diagonal_mul_diagonal]; congr 1; funext i; fin_cases i <;> norm_num
  refine ⟨hP, fun h => ?_⟩
  have hr := (reflexive_iff_rank_eq_of_innerInverse _ _ hP).mp h
  rw [rank_one, rank_diagonal] at hr
  have hone : Fintype.card {i : Fin 2 // (![1, 0] : Fin 2 → ℚ) i ≠ 0} = 1 := by decide
  rw [hone, Fintype.card_fin] at hr; omega

-- The rank-one binary 2-by-3 matrix has eight reflexive inverses of the transposed shape.
private abbrev F := ZMod 2
private def rect : Matrix (Fin 2) (Fin 3) F := !![1, 0, 0; 0, 0, 0]

example : Nat.card {G : Matrix (Fin 3) (Fin 2) F // rect * G * rect = rect ∧ G * rect * G = G} =
    8 := by
  let v : Fin 2 → F := ![1, 0]
  have h : rect.mulVecLin = (LinearMap.proj (0 : Fin 3)).smulRight v := by
    ext x i
    fin_cases i <;> simp [rect, v, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hs : Function.Surjective (LinearMap.proj 0 : (Fin 3 → F) →ₗ[F] F) := fun a =>
    ⟨fun _ => a, rfl⟩
  have hv : v ≠ 0 := by intro hz; have hh := congrFun hz 0; simp [v] at hh
  have hr : rect.rank = 1 := by
    change Module.finrank F (LinearMap.range rect.mulVecLin) = 1
    rw [h, LinearMap.range_smulRight_apply_of_surjective hs, finrank_span_singleton hv]
  rw [rect.natCard_reflexiveInverse, hr]; decide

-- Even if one dimension is zero, there is exactly one reflexive inverse.
example (m : ℕ) : let B : Matrix (Fin m) (Fin 0) K := 0
    Nat.card {G : Matrix (Fin 0) (Fin m) K // B * G * B = B ∧ G * B * G = G} = 1 := by
  simpa only [rank_zero, zero_mul, pow_zero] using
    (natCard_reflexiveInverse (0 : Matrix (Fin m) (Fin 0) K))

end InnerInverseTest
