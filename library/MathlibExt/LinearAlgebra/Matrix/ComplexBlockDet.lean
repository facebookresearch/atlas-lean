/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Tactic.LinearCombination

/-!
# The determinant of the real form of a complex matrix

For complex square matrices `M`, `B`, `det [[M, B], [-B, M]] = det (M + i B) · det (M - i B)`.

## Main declarations

* `Matrix.det_fromBlocks_neg_eq_det_add_I_smul_mul_det_sub_I_smul`
-/

@[expose] public section

open Matrix Complex

namespace Matrix

/-- `det (fromBlocks M B (-B) M) = det (M + I • B) * det (M - I • B)`. -/
theorem det_fromBlocks_neg_eq_det_add_I_smul_mul_det_sub_I_smul (n : ℕ)
    (M B : Matrix (Fin n) (Fin n) ℂ) :
    (fromBlocks M B (-B) M).det =
      (M + (Complex.I : ℂ) • B).det * (M - (Complex.I : ℂ) • B).det := by
  have h_main :
      (fromBlocks (1 : Matrix (Fin n) (Fin n) ℂ) (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) 0 1) *
      (fromBlocks M B (-B) M) *
      (fromBlocks (1 : Matrix (Fin n) (Fin n) ℂ) (-(Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ))) 0 1) =
      fromBlocks (M - Complex.I • B) 0 (-B) (M + Complex.I • B) := by
    simp only [fromBlocks_multiply]
    congr 1 <;> ext i j <;>
      simp only [zero_mul, one_mul, mul_neg, mul_one, mul_zero, zero_add, add_zero, Algebra.smul_mul_assoc,
        Algebra.mul_smul_comm, smul_add, smul_neg, neg_add_rev, neg_neg,
        Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, Matrix.zero_apply] <;>
      first
        | linear_combination B i j * Complex.I_mul_I
        | linear_combination (-(B i j)) * Complex.I_mul_I
        | linear_combination (2 * B i j) * Complex.I_mul_I
        | linear_combination (-(2 * B i j)) * Complex.I_mul_I
        | ring
  have h_det_P :
      (fromBlocks (1 : Matrix (Fin n) (Fin n) ℂ) (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) 0 1).det = 1 := by
    rw [det_fromBlocks_zero₂₁]
    simp
  have h_det_Q :
      (fromBlocks (1 : Matrix (Fin n) (Fin n) ℂ) (-(Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ))) 0 1).det =
        1 := by
    rw [det_fromBlocks_zero₂₁]
    simp
  have key :
      (fromBlocks M B (-B) M).det = (fromBlocks (M - Complex.I • B) 0 (-B) (M + Complex.I • B)).det := by
    have h := congr_arg Matrix.det h_main
    simp only [det_mul, h_det_P, h_det_Q, one_mul, mul_one] at h
    exact h
  rw [key, det_fromBlocks_zero₁₂]
  ring

end Matrix
