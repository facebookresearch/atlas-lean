/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.HermitianInterpolationExtremalRanks
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Attained ranks in a prescribed two-row system

The free lower-right block can change the rank. In particular, setting it to zero need not
minimize rank. An invertible coefficient matrix, by contrast, leaves only one solution.
-/

namespace Matrix.HermitianInterpolation.Examples

private abbrev Rect (m n : ℕ) := Matrix (Fin m) (Fin n) ℂ
private def A : Rect 2 4 := !![1, 0, 0, 0; 0, 1, 0, 0]
private def C : Rect 2 4 := !![1, 0, 0, 1; 0, 0, 1, 0]
private def Y (t : ℂ) : Rect 4 4 := !![1, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, t]
private def data := C + A

private lemma right_inverse_rank {m n : ℕ} {S : Rect m n} {R : Rect n m} (h : S * R = 1) :
    S.rank = m := by
  have k := rank_mul_le_left S R; rw [h, rank_one, Fintype.card_fin] at k
  exact le_antisymm S.rank_le_height k

private lemma fixed_ranks : A.rank = 2 ∧ C.rank = 2 ∧ (C * Aᴴ).rank = 1 := by
  have a : A * Aᴴ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_succ, conjTranspose_apply, A, Matrix.one_apply]
  let R : Rect 4 2 := !![1, 0; 0, 0; 0, 1; 0, 0]
  have c : C * R = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_succ, C, R, Matrix.one_apply]
  refine ⟨right_inverse_rank a, right_inverse_rank c, ?_⟩
  have f : C * Aᴴ = diagonal (Pi.single 0 (1 : ℂ)) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [C, A, Matrix.mul_apply, Fin.sum_univ_succ, conjTranspose_apply, diagonal_apply,
        Pi.single_apply]
  rw [f, rank_diagonal]; simp [Pi.single_apply]

private lemma feasible (t : ℝ) : (Y t + 1).IsHermitian ∧ A * (Y t + 1) = data := by
  constructor
  · apply IsHermitian.add _ isHermitian_one
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Y, conjTranspose_apply]
  · rw [Matrix.mul_add, Matrix.mul_one]; apply congrArg (· + A)
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Y, A, C, Matrix.mul_apply, Fin.sum_univ_succ]

private abbrev ranks := {r : ℕ | ∃ X : Rect 4 4, X.IsHermitian ∧ A * X = data ∧ (X - 1).rank = r}

private lemma endpoints : IsLeast ranks 3 ∧ IsGreatest ranks 4 := by
  obtain ⟨ha, hc, hf⟩ := fixed_ranks
  have h := extremal_ranks A data 1 isHermitian_one ⟨_, feasible 0⟩
  simpa only [ranks, data, Matrix.mul_one, add_sub_cancel_right, hc, hf, ha, Nat.reduceMul,
    Nat.reduceSub, Nat.reduceAdd] using h

private lemma explicit : (Y 1).rank = 3 ∧ (Y 0).rank = 4 := by
  let E : Rect 4 3 := !![1, 0, 0; 0, 1, 0; 0, 0, 1; 1, 0, 0]
  let F : Rect 3 4 := !![1, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0]
  have fact : Y 1 = E * F := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [E, F, Y, Matrix.mul_apply, Fin.sum_univ_succ]
  let R : Rect 4 4 := !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, -1]
  have inv : Y 0 * R = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [R, Y, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]
  refine ⟨le_antisymm ?_ (endpoints.1.2 ?_), right_inverse_rank inv⟩
  · rw [fact]; exact (rank_mul_le_right E F).trans F.rank_le_height
  · exact ⟨Y 1 + 1, (feasible 1).1, (feasible 1).2, by rw [add_sub_cancel_right]⟩

example : IsLeast ranks 3 ∧ IsGreatest ranks 4 ∧ (Y 1).rank = 3 ∧ (Y 0).rank = 4 :=
  ⟨endpoints.1, endpoints.2, explicit⟩

example {n : ℕ} (S B P : Rect n n) (hs : IsUnit S) (hp : P.IsHermitian)
    (h : ∃ X : Rect n n, X.IsHermitian ∧ S * X = B) :
    let ranks := {r : ℕ | ∃ X : Rect n n, X.IsHermitian ∧ S * X = B ∧ (X - P).rank = r}
    IsLeast ranks (S⁻¹ * B - P).rank ∧ IsGreatest ranks (S⁻¹ * B - P).rank := by
  obtain ⟨X, hx, rfl⟩ := h
  have det := (isUnit_iff_isUnit_det S).mp hs
  rw [nonsing_inv_mul_cancel_left S X det]
  have e := extremal_ranks S (S * X) P hp ⟨X, hx, rfl⟩
  have d : IsUnit Sᴴ.det := by rw [det_conjTranspose]; exact det.map (starRingEnd ℂ)
  have c : S * X - S * P = S * (X - P) := (Matrix.mul_sub ..).symm
  simp only [c, rank_mul_eq_left_of_isUnit_det _ _ d, rank_mul_eq_right_of_isUnit_det _ _ det,
    rank_of_isUnit _ hs, Fintype.card_fin] at e
  simpa [two_mul] using e

end Matrix.HermitianInterpolation.Examples
