/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.EulerFunctionLinearRecurrenceCardDivisorsSigmaGtExpSqrtLogLe
import Mathlib.Analysis.Complex.ExponentialBounds

namespace MathlibExtTest

open Finset Real MetaMathlibExt

example : ∃ C : ℝ, ∀ N : ℕ, 10 ≤ N →
    ((Icc 1 N).filter (fun n =>
      exp (sqrt (log N)) < ((ArithmeticFunction.sigma 1 n).divisors.card : ℝ))).card ≤
      C * N / log N ^ 2 := by
  obtain ⟨C, hC⟩ := card_divisors_sigma_gt_exp_sqrt_log_le
  refine ⟨C, fun N hN => ?_⟩
  simpa only [Nat.floor_natCast] using hC (N : ℝ) (by exact_mod_cast hN)

example : ∃ C : ℝ, 0 < C ∧
    ((Icc 1 20).filter (fun n =>
      exp (sqrt (log (41 / 2))) < ((ArithmeticFunction.sigma 1 n).divisors.card : ℝ))).card ≤
      C * (41 / 2) / log (41 / 2) ^ 2 := by
  obtain ⟨C, hC⟩ := card_divisors_sigma_gt_exp_sqrt_log_le
  have h := hC (41 / 2) (by norm_num)
  have hf : ⌊(41 / 2 : ℝ)⌋₊ = 20 := (Nat.floor_eq_iff (by norm_num)).mpr (by norm_num)
  rw [hf] at h
  have hcard : (ArithmeticFunction.sigma 1 20).divisors.card = 8 := by decide
  have h4 : (41 / 2 : ℝ) < exp 4 := by
    rw [show (4 : ℝ) = (4 : ℕ) * 1 by norm_num, exp_nat_mul]
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5 / 2)
      (show 5 / 2 ≤ exp 1 by linarith [Real.exp_one_gt_d9]) 4]
  have hl : log (41 / 2) < 4 := (log_lt_iff_lt_exp (by norm_num)).mpr h4
  have h2 : exp 2 < 8 := by
    rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, exp_nat_mul]
    nlinarith [pow_le_pow_left₀ (exp_pos 1).le
      (show exp 1 ≤ 14 / 5 by linarith [Real.exp_one_lt_d9]) 2]
  have hm : 20 ∈ (Icc 1 20).filter (fun n =>
      exp (sqrt (log (41 / 2))) < ((ArithmeticFunction.sigma 1 n).divisors.card : ℝ)) := by
    refine mem_filter.mpr ⟨by simp, ?_⟩
    rw [hcard]
    exact (exp_lt_exp.mpr ((sqrt_lt' (by norm_num : (0 : ℝ) < 2)).mpr
      (by linarith))).trans h2
  have hp := (Nat.cast_pos.mpr (card_pos.mpr ⟨20, hm⟩)).trans_le h
  refine ⟨C, ?_, h⟩
  by_contra! hc
  exact hp.not_ge (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg hc (by norm_num)) (sq_nonneg _))

end MathlibExtTest
