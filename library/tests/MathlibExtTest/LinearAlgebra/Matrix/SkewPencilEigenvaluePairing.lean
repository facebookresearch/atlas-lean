/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.SkewPencilEigenvaluePairing
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

namespace Matrix.SkewPairingTests

open Module Module.End Polynomial

private abbrev Mat (n : ℕ) (R : Type*) := Matrix (Fin n) (Fin n) R
private noncomputable abbrev realM {n : ℕ} (M : Mat n ℚ) := (Rat.castHom ℝ).mapMatrix M

private theorem real_skew {n : ℕ} {A : Mat n ℚ} (h : Aᵀ = -A) : (realM A)ᵀ = -realM A := by
  change (A.map (Rat.castHom ℝ))ᵀ = _
  rw [← transpose_map, h]; exact map_neg (Rat.castHom ℝ).mapMatrix A

private theorem real_square {n : ℕ} {B : Mat n ℚ} (h : B ^ 2 = -1) : (realM B) ^ 2 = -1 := by
  simpa only [map_pow, map_neg, map_one] using congrArg (Rat.castHom ℝ).mapMatrix h

-- Lawrence's eight-dimensional example (p. 14, b=1), displayed in scalar coordinates.
private def lawA : Mat 8 ℚ := !![
  0, -1, 1, 0, 1, 0, 1, 1; 1, 0, 0, -1, 0, -1, 1, -1;
  -1, 0, 0, -2, 1, 0, 1, 0; 0, 1, 2, 0, 0, -1, 0, -1;
  -1, 0, -1, 0, 0, -3, 0, 0; 0, 1, 0, 1, 3, 0, 0, 0;
  -1, -1, -1, 0, 0, 0, 0, -4; -1, 1, 0, 1, 0, 0, 4, 0]
private def lawB : Mat 8 ℚ := !![
  0, -1, 0, 0, 0, 0, 0, 0; 1, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, -1, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, -1, 0, 0; 0, 0, 0, 0, 1, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, -1; 0, 0, 0, 0, 0, 0, 1, 0]

private theorem law_square : lawB ^ 2 = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [pow_two, Matrix.mul_apply, Fin.sum_univ_succ, lawB, Matrix.one_apply]

example (x y : ℝ) : let A := realM lawA; let B := realM lawB
    ∃ p : ℝ[X], p.Monic ∧ (x • A ^ 2 + y • (A * B + B * A)).charpoly = p ^ 2 ∧
      p.natDegree = 4 := by
  obtain ⟨p, hm, he, hd⟩ := (skewPencil_even_eigenspaces_charpoly_square (realM lawA) (realM lawB)
    (real_skew (by decide)) (real_skew (by decide)) (real_square law_square) x y).2.2
  simp only [Fintype.card_fin] at hd; exact ⟨p, hm, he, by omega⟩

-- In the displayed basis this complex structure has *all* off-diagonal entries nonzero.
private def A : Mat 4 ℚ := !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]
private def rawB : Mat 4 ℚ := !![0, -1, -2, -2; 1, 0, -2, 2; 2, 2, 0, -1; 2, -2, 1, 0]
private def B : Mat 4 ℚ := (1 / 3 : ℚ) • rawB
private def K : Mat 4 ℚ := !![-2, 0, 2, -2; 0, -2, -2, -2; 2, -2, 0, 0; -2, -2, 0, 0]

private theorem scaled_props : Bᵀ = -B ∧ B ^ 2 = -1 ∧ (3 : ℚ) • (A * B + B * A) = K := by
  have ht : rawBᵀ = -rawB := by decide
  have hq : rawB * rawB = (-9 : ℚ) • (1 : Mat 4 ℚ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [rawB, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply]
  have hk : A * rawB + rawB * A = K := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [A, rawB, K, Matrix.mul_apply, Fin.sum_univ_four]
  constructor
  · rw [B, transpose_smul, ht, smul_neg]
  constructor
  · rw [B, pow_two, smul_mul_assoc, mul_smul_comm, hq, smul_smul, smul_smul]
    norm_num
  · rw [B, smul_mul_assoc, mul_smul_comm, ← smul_add, hk, smul_smul]; norm_num

example : (∀ i j : Fin 4, i ≠ j → B i j ≠ 0) ∧ A ^ 2 * K ≠ K * A ^ 2 := by
  constructor
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [B, rawB]
  · intro he; exact (by norm_num [A, K, pow_two, Matrix.mul_apply, Fin.sum_univ_four] :
      (A ^ 2 * K) 0 2 ≠ (K * A ^ 2) 0 2)
      (congrArg (fun T : Mat 4 ℚ => T 0 2) he)

example (x y t : ℝ) : let M := x • (realM A) ^ 2 + y • (realM A * realM B + realM B * realM A)
    Even (finrank ℝ (eigenspace M.toEuclideanLin t)) :=
  (skewPencil_even_eigenspaces_charpoly_square (realM A) (realM B) (real_skew (by decide))
    (real_skew scaled_props.1) (real_square scaled_props.2.1) x y).2.1 t

-- Compute the exceptional x=0 slice over ℚ before embedding into ℝ; it is not diagonal.
example : (3 : ℚ) • (A * B + B * A) = K ∧ K.charpoly = (X ^ 2 + 2 * X - 8) ^ 2 := by
  refine ⟨scaled_props.2.2, ?_⟩
  rw [charpoly, det_succ_row_zero]
  simp [det_fin_three, submatrix_apply, Fin.sum_univ_four, charmatrix_apply,
    diagonal_apply, K, Fin.succAbove, show C (2 : ℚ) = (2 : ℚ[X]) from map_ofNat C 2]; ring

end Matrix.SkewPairingTests
