/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.ThickBhSetsBhminlengthLtAndBhmaxcardGeExplicit
import Mathlib.Tactic.NormNum

/-! # Tests for `MathlibExt.Combinatorics.Additive.ThickBhSetsBhminlengthLtAndBhmaxcardGeExplicit`

The two halves of `bhMinLength_lt_and_bhMaxCard_ge_explicit` are evaluated at 155th powers, where
the real exponents disappear.
-/

namespace MathlibExtTest.Combinatorics.Additive.ThickBhSetsBhminlengthLtAndBhmaxcardGeExplicit

open MetaMathlibExt

-- `h = 2`, at the smallest admissible `k`.
example : (bhMinLength 2 4 : ℝ) < 4 ^ 2 + 3 ^ 310 * 4 ^ ((2 : ℝ) - 1 / 155) := by
  simpa using (bhMinLength_lt_and_bhMaxCard_ge_explicit (h := 2) le_rfl).1 4 le_rfl

-- At `k = m ^ 155` the upper bound is a natural number, and the inequality is still strict.
example {m : ℕ} (hm : 2 ≤ m) :
    bhMinLength 2 (m ^ 155) < m ^ 310 + 3 ^ 310 * m ^ 309 := by
  have hk : 4 ≤ m ^ 155 := calc
    4 ≤ 2 ^ 155 := by norm_num
    _ ≤ m ^ 155 := Nat.pow_le_pow_left hm 155
  have h := (bhMinLength_lt_and_bhMaxCard_ge_explicit (h := 2) le_rfl).1 (m ^ 155) hk
  have hexp : ((m ^ 155 : ℕ) : ℝ) ^ (((2 : ℕ) : ℝ) - 1 / 155) = (m : ℝ) ^ 309 := by
    rw [Nat.cast_pow, ← Real.rpow_natCast_mul m.cast_nonneg, ← Real.rpow_natCast]
    norm_num
  rw [hexp] at h
  have h' : (bhMinLength 2 (m ^ 155) : ℝ) < (m : ℝ) ^ 310 + 3 ^ 310 * (m : ℝ) ^ 309 := by
    simpa [← pow_mul] using h
  exact_mod_cast h'

-- The lower bound is positive for large `n`: if `m > 2 ^ 44`, then `{1, …, m ^ 310}` contains a
-- `B_2`-set with at least `m ^ 154` elements.
example {m n : ℕ} (hm : 2 ^ 44 < m) (hn : n = m ^ 310) : m ^ 154 ≤ bhMaxCard 2 n := by
  have hm₅ : 2 + 3 ≤ m := by omega
  have h := (bhMinLength_lt_and_bhMaxCard_ge_explicit (h := 2) le_rfl).2 n
    ((hm₅.trans (Nat.le_self_pow (by norm_num) m)).trans_eq hn.symm)
  have hnR : (n : ℝ) = (m : ℝ) ^ (310 : ℝ) := by
    rw [hn, Nat.cast_pow, ← Real.rpow_natCast, Nat.cast_ofNat]
  have h₁ : (n : ℝ) ^ (1 / ((2 : ℕ) : ℝ)) = (m : ℝ) ^ 155 := by
    rw [hnR, ← Real.rpow_mul m.cast_nonneg, ← Real.rpow_natCast]
    norm_num
  have h₂ : (n : ℝ) ^ ((154 : ℝ) / (155 * (2 : ℕ))) = (m : ℝ) ^ 154 := by
    rw [hnR, ← Real.rpow_mul m.cast_nonneg, ← Real.rpow_natCast]
    norm_num
  rw [h₁, h₂] at h
  have hm' : (2 : ℝ) ^ 44 + 1 ≤ m := by exact_mod_cast hm
  have h₃ : (m : ℝ) ^ 154 ≤ bhMaxCard 2 n := by
    calc (m : ℝ) ^ 154 = m ^ 154 * 1 := (mul_one _).symm
      _ ≤ m ^ 154 * (m - 2 ^ 44) := by gcongr; linarith
      _ = m ^ 155 - 2 ^ 44 * m ^ 154 := by ring
      _ ≤ bhMaxCard 2 n := h
  exact_mod_cast h₃

end MathlibExtTest.Combinatorics.Additive.ThickBhSetsBhminlengthLtAndBhmaxcardGeExplicit
