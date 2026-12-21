/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.InverseRankOneInterlacing
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Positive rank-one inverse interlacing: strict and tied spectra -/

open Matrix Polynomial Finset

private abbrev A : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
private abbrev a : Fin 2 → ℝ := ![3, 1]
private abbrev b : Fin 2 → ℝ := ![4, 2]

-- The input is not diagonal. Checking the determinant forces the product of the two
-- coordinates of the update to be -1/2, not the product in a diagonal eigenbasis.
example : ∃ v : Fin 2 → ℝ, (A + vecMulVec v v).charpoly = ∏ i, (X - C (b i)) ∧
    v 0 ^ 2 + v 1 ^ 2 = 2 ∧ v 0 * v 1 = -(1 / 2) := by
  have hA : A.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have he : A.charpoly = ∏ i, (X - C (a i)) := by
    rw [charpoly, det_fin_two]; simp [A, a, Fin.prod_univ_two, map_ofNat]; ring
  obtain ⟨v, hp, hv⟩ := exists_vecMulVec_add_of_interlacing A hA a b he
    (by intro i; fin_cases i <;> norm_num [a, b])
    (by intro i j h; fin_cases i <;> fin_cases j <;> norm_num [a, b] at *)
  have norm : v 0 ^ 2 + v 1 ^ 2 = 2 := by norm_num [Fin.sum_univ_two, a, b] at hv; exact hv
  have eq := congrArg (Polynomial.eval 0) hp
  rw [charpoly, det_fin_two] at eq
  norm_num [A, b, Fin.prod_univ_two, vecMulVec_apply, Matrix.add_apply] at eq
  exact ⟨v, hp, norm, by nlinarith [eq]⟩

-- The repeated old eigenvalue 3 is also repeated in the prescribed spectrum.
example : let x : Fin 3 → ℝ := ![3, 3, 1]
    let y : Fin 3 → ℝ := ![5, 3, 3]
    ∃ v : Fin 3 → ℝ, (diagonal x + vecMulVec v v).charpoly = ∏ i, (X - C (y i)) ∧
      ∑ i, v i ^ 2 = 4 := by
  intro x y
  obtain ⟨v, hp, hv⟩ := exists_vecMulVec_add_of_interlacing (diagonal x) (isSymm_diagonal _) x y
    (charpoly_diagonal _) (by intro i; fin_cases i <;> norm_num [x, y])
    (by intro i j h; fin_cases i <;> fin_cases j <;> norm_num [x, y] at *)
  refine ⟨v, hp, ?_⟩
  rw [show (∑ i, y i) - ∑ i, x i = 4 by norm_num [x, y, Fin.sum_univ_three]] at hv
  exact hv

-- For unchanged eigenvalues, the trace constraint forces the witness to vanish.
example {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hs : A.IsSymm) (x : Fin n → ℝ)
    (hx : A.charpoly = ∏ i, (X - C (x i))) (h : Antitone x) :
    ∃ v : Fin n → ℝ, (A + vecMulVec v v).charpoly = A.charpoly ∧ v = 0 := by
  obtain ⟨v, hp, hv⟩ := exists_vecMulVec_add_of_interlacing A hs x x hx (fun _ ↦ le_rfl)
    (fun _ _ hij ↦ h hij.le)
  rw [sub_self] at hv
  refine ⟨v, hp.trans hx.symm, ?_⟩
  ext i
  have hz := (sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (v j))).mp hv i (mem_univ _)
  simpa using hz
