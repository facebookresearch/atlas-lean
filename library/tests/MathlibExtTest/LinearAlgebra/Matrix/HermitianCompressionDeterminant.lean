/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.HermitianCompressionDeterminant
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! # Tests for the Hermitian compression determinant -/

open Matrix Complex Polynomial

namespace HermitianCompressionTest

private noncomputable def A : Matrix (Fin 2) (Fin 2) ℂ := !![16, 12 * I; -(12 * I), 9]
private noncomputable def B : Matrix (Fin 2) (Fin 1) ℂ := of fun i _ => ![1, I] i
private noncomputable def v : Fin 2 → ℂ := ![3 / 5, 4 * I / 5]

private lemma hA : A.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, conjTranspose_apply, map_ofNat]

private lemma hv : A *ᵥ v = 0 := by
  ext i; fin_cases i <;> norm_num [A, v, mulVec, dotProduct, Fin.sum_univ_two] <;> ring_nf
  norm_num [Complex.I_sq]

private lemma hunit : star v ⬝ᵥ v = 1 := by
  norm_num [v, dotProduct, Fin.sum_univ_two, map_ofNat]
  linear_combination (norm := ring_nf) (-16 / 25 : ℂ) * Complex.I_mul_I

-- The border has purely imaginary determinant i/5; its absolute square, not its square,
-- occurs in the identity. The non-orthonormal column (1,i) gives compression determinant 1.
example : A.charpoly.derivative.eval 0 = -25 := by
  have h := hA.det_compression_of_unit_null B v hv hunit
  have hp : (Bᴴ * A * B).det = 1 := by
    norm_num [B, A, det_fin_one, Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_two,
      Matrix.vecMul, dotProduct, map_ofNat]
    ring_nf
    norm_num [Complex.I_sq]
  have hs : (of fun i : Fin 2 => Fin.snoc (B i) (v i) : Matrix (Fin 2) (Fin 2) ℂ).det = I / 5 := by
    rw [det_fin_two]
    change 1 * (4 * I / 5) - (3 / 5) * I = I / 5
    ring
  have hn : (Complex.normSq (I / 5) : ℂ) = 1 / 25 := by
    rw [Complex.normSq_eq_conj_mul_self]; norm_num [map_ofNat]
    linear_combination (norm := ring_nf) (-1 / 25 : ℂ) * Complex.I_mul_I
  dsimp only at h
  rw [hp, hs, hn, pow_one] at h
  linear_combination 25 * h

-- With eigenvalues 7,0,0, every two-column compression has determinant zero,
-- without restricting B or choosing a full eigenbasis.
example (D : Matrix (Fin 3) (Fin 2) ℂ) :
    (Dᴴ * diagonal (![7, 0, 0] : Fin 3 → ℂ) * D).det = 0 := by
  let M : Matrix (Fin 3) (Fin 3) ℂ := diagonal ![7, 0, 0]
  let w : Fin 3 → ℂ := ![0, 1, 0]
  have hm : M.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [M, conjTranspose_apply, diagonal_apply, map_ofNat]
  have hw : M *ᵥ w = 0 := by
    ext i; fin_cases i <;> norm_num [M, w, mulVec, dotProduct, Fin.sum_univ_succ, diagonal_apply]
  have hu : star w ⬝ᵥ w = 1 := by norm_num [w, dotProduct, Fin.sum_univ_succ]
  have hz : M.charpoly.derivative.eval 0 = 0 := by
    simp [M, charpoly_diagonal, Fin.prod_univ_succ, derivative_mul]
  simpa only [hz, mul_zero, zero_mul] using hm.det_compression_of_unit_null D w hw hu

-- A dependent border is allowed even when zero is simple: take B's only column equal to v.
example : let D : Matrix (Fin 2) (Fin 1) ℂ := of fun i _ => v i
    (Dᴴ * A * D).det = 0 := by
  intro D
  have hz : (of fun i : Fin 2 => Fin.snoc (D i) (v i) : Matrix (Fin 2) (Fin 2) ℂ).det = 0 := by
    rw [det_fin_two]
    change v 0 * v 1 - v 0 * v 1 = 0
    exact sub_self _
  simpa only [hz, map_zero, Complex.ofReal_zero, mul_zero] using
    hA.det_compression_of_unit_null D v hv hunit

end HermitianCompressionTest
