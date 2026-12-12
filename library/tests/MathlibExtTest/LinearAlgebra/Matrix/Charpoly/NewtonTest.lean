/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.Charpoly.Newton

open Matrix Polynomial

private def A : Matrix (Fin 2) (Fin 2) ℤ := !![1, 2; 3, 4]

-- Newton's recurrence recovers the determinant from the first two power traces.
private theorem coeff_charpolyRev_two_explicit : A.charpolyRev.coeff 2 = -2 := by
  have h₀ : A.charpolyRev.coeff 0 = 1 := by
    exact (coeff_zero_eq_eval_zero _).trans (eval_charpolyRev (M := A))
  have h₁ : A.trace = 5 := by decide
  have h₂ : (A ^ 2).trace = 29 := by decide
  have h := coeff_charpolyRev_succ_mul_eq_neg_sum A 1
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk
    (fun u => A.charpolyRev.coeff u.1 * trace (A ^ (u.2 + 1))) 1] at h
  norm_num [Finset.sum_range_succ, h₀, h₁, h₂] at h
  omega

-- The positive index may exceed the size of an identity matrix.
private theorem sum_trace_mul_charpoly_coeff_one_past_dimension :
    ∑ j ∈ Finset.Icc 1 3, trace ((1 : Matrix (Fin 2) (Fin 2) ℤ) ^ j) *
      (if 3 - j ≤ 2 then (1 : Matrix (Fin 2) (Fin 2) ℤ).charpoly.coeff (2 - (3 - j))
       else 0) = 0 := by
  norm_num [Finset.sum_Icc_succ_top, Matrix.charpoly_one, Matrix.trace_one]
  have e : (X - 1 : ℤ[X]) ^ 2 = X ^ 2 - 2 * X + 1 := by ring
  rw [e]
  norm_num [Polynomial.coeff_X, Polynomial.coeff_one]

private def N : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 0, 0]

-- Reversed Cayley–Hamilton detects the square-zero relation for a nonzero matrix.
private theorem nilpotent_example_ne_zero_and_sq_eq_zero : N ≠ 0 ∧ N ^ 2 = 0 := by
  constructor
  · intro h
    have hn := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℤ => A 0 1) h
    norm_num [N] at hn
  · have hpoly : N.charpolyRev = 1 := by
      simp [charpolyRev, det_fin_two, N]
    have h := sum_antidiagonal_coeff_charpolyRev_smul_pow_eq_zero N
    rw [hpoly, Fintype.card_fin, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk
      (fun u => (1 : ℤ[X]).coeff u.1 • N ^ u.2) 2] at h
    simpa [Finset.sum_range_succ, coeff_one] using h

-- Neither a nonempty index type nor a field assumption is needed.
private theorem coeff_charpolyRev_one_empty :
    (0 : Matrix (Fin 0) (Fin 0) ℤ).charpolyRev.coeff 1 = 0 := by
  have h := coeff_charpolyRev_succ_mul_eq_neg_sum (0 : Matrix (Fin 0) (Fin 0) ℤ) 0
  simpa only [Nat.cast_zero, zero_add, mul_one, pow_one, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton, trace, Finset.univ_eq_empty, Finset.sum_empty, mul_zero, neg_zero] using h
