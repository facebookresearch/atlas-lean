/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.StableImageMixedMinors
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace Matrix.StableMinorTests

open Polynomial

private abbrev Q3 := Matrix (Fin 3) (Fin 3) ℚ
private def D : Q3 := !![1, 0, 0; 0, 0, 1; 0, 0, 0]
private def swap : Q3 := !![1, 0, 0; 0, 0, 1; 0, 1, 0]

private theorem ordinary : D.rank = 2 := by
  have hs : swap.det ≠ 0 := by norm_num [swap, det_fin_three]
  have he : D * swap = diagonal ![1, 1, (0 : ℚ)] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [D, swap, mul_apply, Fin.sum_univ_three, diagonal]
  rw [← rank_mul_eq_left_of_det_ne_zero swap D hs, he, rank_diagonal]; decide

private theorem stable : (D ^ 3).rank = 1 := by
  have he : D ^ 3 = diagonal ![1, 0, (0 : ℚ)] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [D, pow_succ, mul_apply, Fin.sum_univ_three, diagonal]
  rw [he, rank_diagonal]; decide

private theorem poly : (1 + (X : ℚ[X]) • D.map C).det = 1 + X := by
  rw [det_fin_three]; simp [D, Matrix.add_apply, Matrix.smul_apply]

-- For F=I₃ and G=diag(1,J₂(0)), both ordinary ranks are 2, but the stable rank is 1.
-- The size-two mixed sum vanishes, while S₁ and the determinant on the stable image are one.
example : min (((1 : Q3)ᵀ * D).rank) (((1 : Q3) * Dᵀ).rank) = 2 ∧
    (D ^ 3).rank = 1 ∧ mixedMinorSum (1 : Q3) D 2 = 0 ∧ mixedMinorSum (1 : Q3) D 1 = 1 ∧
    D.stableImageEnd.det = 1 := by
  have h (k : ℕ) : mixedMinorSum (1 : Q3) D k = ((1 + X : ℚ[X]).coeff k) := by
    rw [← coeff_det_one_add_eq_mixedMinorSum]; simp only [transpose_one, one_mul, poly]
  have u := (mixedMinorSum_stableImage (1 : Q3) D).1
  have eq : (1 : Q3)ᵀ * D = D := by simp
  have hd := congrArg (fun M : Q3 => M.stableImageEnd.det) eq
  rw [hd, eq, stable, h] at u
  exact ⟨by simp [ordinary], stable, by simp [h, coeff_one, coeff_X],
    by simp [h, coeff_one, coeff_X], by simpa [coeff_one, coeff_X] using u.symm⟩

-- Rectangular factors give an invertible 2×2 product, with a genuinely negative top sum.
private def F : Matrix (Fin 3) (Fin 2) ℚ := !![1, 0; 0, 1; 1, 1]
private def G : Matrix (Fin 3) (Fin 2) ℚ := !![0, 2; 1, 0; 1, 0]
private def H : Matrix (Fin 2) (Fin 2) ℚ := !![1, 2; 2, 0]

example : Fᵀ * G = H ∧ (H ^ 2).rank = 2 ∧ mixedMinorSum F G 2 = -4 ∧
    H.stableImageEnd.det = -4 := by
  have he : Fᵀ * G = H := by
    ext i j; change (∑ k : Fin 3, F k i * G k j) = H i j
    fin_cases i <;> fin_cases j <;> norm_num [F, G, H, Fin.sum_univ_three]
  have hd : H.det = -4 := by norm_num [H, det_fin_two]
  have hu : IsUnit H := (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (by rw [hd]; decide))
  have hr : (H ^ 2).rank = 2 := by simpa using rank_of_isUnit (H ^ 2) (hu.pow 2)
  have hp : (1 + (X : ℚ[X]) • H.map C).det = 1 + X - C 4 * X ^ 2 := by
    rw [det_fin_two]; simp [H, Matrix.add_apply, Matrix.smul_apply, map_ofNat]; ring
  have hm := coeff_det_one_add_eq_mixedMinorSum F G 2
  rw [he, hp] at hm
  have hs : mixedMinorSum F G 2 = -4 := by
    rw [← hm]; norm_num [coeff_one, coeff_X, coeff_C_mul, coeff_X_pow]
  have htop := (mixedMinorSum_stableImage F G).1
  have hd' := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ => M.stableImageEnd.det) he
  rw [hd', he, hr, hs] at htop
  exact ⟨he, hr, hs, htop.symm⟩

-- The empty product is one, even though M and all its positive-size mixed sums vanish.
example (m n : ℕ) (F : Matrix (Fin m) (Fin n) ℚ) :
    mixedMinorSum F 0 0 = 1 ∧ (∀ k, mixedMinorSum F 0 (k + 1) = 0) ∧
      (0 : Matrix (Fin n) (Fin n) ℚ).stableImageEnd.det = 1 := by
  have h (k) : mixedMinorSum F 0 k = (1 : ℚ[X]).coeff k := by
    rw [← coeff_det_one_add_eq_mixedMinorSum]; simp
  have htop := (mixedMinorSum_stableImage F 0).1
  have he : Fᵀ * (0 : Matrix (Fin m) (Fin n) ℚ) = 0 := Matrix.mul_zero _
  have hd := congrArg (fun M : Matrix (Fin n) (Fin n) ℚ => M.stableImageEnd.det) he
  rw [hd, he] at htop
  have hr : ((0 : Matrix (Fin n) (Fin n) ℚ) ^ n).rank = 0 := by
    cases n with
    | zero => simp
    | succ n => simp
  rw [hr, h] at htop
  exact ⟨by simp [h], fun k => by simp [h, Polynomial.coeff_one], by simpa using htop.symm⟩

end Matrix.StableMinorTests
