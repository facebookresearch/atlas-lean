/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LocallyNilpotentPolynomialsInfinitePrimesNotDvdMulPowSub
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Tests for primes avoiding an exponential sequence -/

namespace MathlibExtTest.NumberTheory.LocallyNilpotentPolynomialsInfinitePrimesNotDvdMulPowSub

open MetaMathlibExt

example : {p : ℕ | p.Prime ∧ ∀ n : ℕ, 0 < n → ¬ (p : ℤ) ∣ 5 * 2 ^ n - 3}.Infinite := by
  apply infinite_primes_not_dvd_mul_pow_sub 2 3 5 (by norm_num) (by norm_num) (by norm_num)
  intro k
  constructor
  · intro h
    have hd : (5 : ℤ) ∣ 3 := h.symm ▸ dvd_mul_right (5 : ℤ) (2 ^ k)
    norm_num at hd
  · intro h
    have hd : (3 : ℤ) ∣ 5 := h ▸ dvd_mul_right (3 : ℤ) (2 ^ k)
    norm_num at hd

example : {p : ℕ | p.Prime ∧ ∀ n : ℕ, 0 < n → ¬ (p : ℤ) ∣ 4 ^ n - 2}.Infinite := by
  have h := infinite_primes_not_dvd_mul_pow_sub 4 2 1 (by norm_num) (by norm_num) (by norm_num)
    (by
      intro k
      cases k with
      | zero => norm_num
      | succ k =>
        have hk : 0 < (4 : ℤ) ^ k := by positivity
        simp only [one_mul, pow_succ]
        omega)
  simpa only [one_mul] using h

example : {p : ℕ | p.Prime ∧ ∀ n : ℕ, 0 < n → ¬ (p : ℤ) ∣ 4 ^ n + 4}.Infinite := by
  have h := infinite_primes_not_dvd_mul_pow_sub 4 (-4) 1 (by norm_num) (by norm_num) (by norm_num)
    (by
      intro k
      have hk : 0 < (4 : ℤ) ^ k := by positivity
      simp only [one_mul]
      constructor <;> omega)
  simpa only [one_mul, sub_neg_eq_add] using h

example : {p : ℕ | p.Prime ∧ ∀ n : ℕ, 0 < n → ¬ (p : ℤ) ∣ (-1) ^ n - 2}.Infinite := by
  have h := infinite_primes_not_dvd_mul_pow_sub (-1) 2 1 (by norm_num) (by norm_num) (by norm_num)
    (by
      intro k
      rcases Nat.even_or_odd k with hk | hk
      · simp [hk.neg_one_pow]
      · simp [hk.neg_one_pow])
  simpa only [one_mul] using h

end MathlibExtTest.NumberTheory.LocallyNilpotentPolynomialsInfinitePrimesNotDvdMulPowSub
