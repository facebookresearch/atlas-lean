/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.EvenPseudoprimeOrderOfTwoOddSmallCountLt
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for `orderOfTwo_odd_small_count_lt`
-/

open Finset

open scoped Classical in
private noncomputable def smallPrimes (x : ℝ) : Finset ℕ :=
  (Icc 1 ⌊x⌋₊).filter fun p => p.Prime ∧ 2 < p ∧ Odd (orderOf (2 : ZMod p)) ∧
    (1 : ℝ) < orderOf (2 : ZMod p) ∧ (orderOf (2 : ZMod p) : ℝ) ≤ (p : ℝ) ^ (2 / 5 : ℝ)

-- At zero the strict inequality fails, exactly as the positivity hypothesis predicts.
example : ¬ ((smallPrimes 0).card : ℝ) < 754 / 100000 * (0 : ℝ) ^ (4 / 5 : ℝ) := by
  rw [Real.zero_rpow (by norm_num), mul_zero]
  exact not_lt.mpr (Nat.cast_nonneg _)

-- At x = 32 the upper bound is less than one, so the theorem forces an empty set.
example : smallPrimes 32 = ∅ := by
  have h : ((smallPrimes 32).card : ℝ) < 754 / 100000 * (32 : ℝ) ^ (4 / 5 : ℝ) :=
    MetaMathlibExt.orderOfTwo_odd_small_count_lt (by norm_num)
  have hpow : (32 : ℝ) ^ (4 / 5 : ℝ) = 16 := by
    rw [show (32 : ℝ) = (2 : ℝ) ^ 5 by norm_num,
      ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [hpow] at h
  apply card_eq_zero.mp
  have hlt : ((smallPrimes 32).card : ℝ) < 1 := by linarith
  exact Nat.lt_one_iff.mp (by exact_mod_cast hlt)

-- The right endpoint is included: 8191 has odd order 13, within the small-order cutoff.
example : 8191 ∈ smallPrimes 8191 := by
  let primeThirteen : Fact (Nat.Prime 13) := ⟨by decide⟩
  have ho : orderOf (2 : ZMod 8191) = 13 := orderOf_eq_prime (by decide) (by decide)
  simp only [smallPrimes, mem_filter, mem_Icc, ho]
  refine ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, by decide, by norm_num, ?_⟩
  apply le_of_pow_le_pow_left₀ (n := 5) (by decide) (by positivity)
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num
