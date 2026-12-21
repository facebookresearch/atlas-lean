/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.UnitaryComplementaryMinors
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for complementary eigenvalue minors with ordered indices -/

open Matrix Polynomial

namespace ComplementaryMinorsTest

private noncomputable def V : Matrix (Fin 2) (Fin 2) ℂ := !![3 / 5, -4 / 5; 4 / 5, 3 / 5]
private noncomputable def A : Matrix (Fin 2) (Fin 2) ℂ := V * diagonal ![0, 1] * Vᴴ

private lemma unitary_V : V ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [V, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      map_ofNat]

-- Deleting row zero and column one gives the negative of the unsigned expression.
-- This directly compares the two determinants, without using the theorem being tested.
example : V ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
    ((A - scalar _ (0 : ℂ)).submatrix (0 : Fin 2).succAbove (1 : Fin 2).succAbove).det = -12 / 25 ∧
    star (V 0 0) * V 1 0 * ((1 : ℂ) - 0) = 12 / 25 := by
  refine ⟨unitary_V, ?_, ?_⟩ <;>
    norm_num [Matrix.det_fin_one, A, V, Matrix.submatrix_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.diagonal_apply, Matrix.conjTranspose_apply, Matrix.scalar_apply, Matrix.vecMul,
      dotProduct, diagonal_mul, map_ofNat]

-- Delete two (matching) rows and columns. The two shuffle signs always cancel, even
-- when the chosen subset does not start with the first index.
example (I J : Set.powersetCard (Fin 4) 2) (U : unitaryGroup (Fin 4) ℂ) (d : Fin 4 → ℂ)
    (B : Matrix (Fin 4) (Fin 4) ℂ) (hB : B = U.val * diagonal d * (star U).val) :
    let c := (Set.powersetCard.compl (show 2 + 2 = Fintype.card (Fin 4) by decide)).symm
    compound 2 (aeval B (∏ i ∈ I.val, (X - C (d i)))) (c J) (c J) =
      star (compound 2 U.val J I) * compound 2 U.val J I *
        ∏ j ∈ I.valᶜ, ∏ i ∈ I.val, (d j - d i) := by
  have h := unitary_eigenvalue_complementary_minor (m := 2) (l := 2) I J J U d B hB
  rcases Int.units_eq_one_or (Set.powersetCard.sign J) with s | s <;> simpa [s] using h

-- A repeated value across the spectral cut forces all the complementary minors to vanish;
-- no simplicity assumption and no spectral-gap division can be hidden in the proof.
example {m l : ℕ} (I J K : Set.powersetCard (Fin (m + l)) m) (U : unitaryGroup (Fin (m + l)) ℂ)
    (d : Fin (m + l) → ℂ) (B : Matrix (Fin (m + l)) (Fin (m + l)) ℂ)
    (hB : B = U.val * diagonal d * (star U).val) {i j : Fin (m + l)}
    (hi : i ∈ I.val) (hj : j ∉ I.val) (hd : d j = d i) :
    let c := (Set.powersetCard.compl (show m + l = Fintype.card (Fin (m + l)) by simp)).symm
    compound l (aeval B (∏ a ∈ I.val, (X - C (d a)))) (c J) (c K) = 0 := by
  have hz : ∏ b ∈ I.valᶜ, ∏ a ∈ I.val, (d b - d a) = (0 : ℂ) :=
    Finset.prod_eq_zero (Finset.mem_compl.mpr hj) (Finset.prod_eq_zero hi (sub_eq_zero.mpr hd))
  simpa only [hz, mul_zero] using unitary_eigenvalue_complementary_minor I J K U d B hB

end ComplementaryMinorsTest
