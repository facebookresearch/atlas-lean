/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TwoComplexityLogbLeComplexityLLe

open MathlibExt.NumberTheory.TwoComplexityWanted

-- At the smallest positive multiple of two, both inequalities are equalities.
example : complexityL 2 2 = 1 := by
  have h := logb_le_complexityL_le 2 2 (by decide) (by decide) (by decide)
  norm_num [Real.logb_self_eq_one] at h
  exact le_antisymm h.2 h.1

-- The quotient for 6 is smaller than the base.
example : (complexityL 3 6 : ℝ) ≤ 3 * Real.logb 3 6 - 1 := by
  simpa only [Nat.cast_ofNat] using
    (logb_le_complexityL_le 3 6 (by decide) (by decide) (by decide)).2

-- The quotient for 27 is divisible by the base.
example : 3 ≤ complexityL 3 27 ∧ complexityL 3 27 ≤ 8 := by
  have hlog : Real.logb 3 (27 : ℝ) = 3 := by
    rw [show (27 : ℝ) = 3 ^ (3 : ℕ) by norm_num, Real.logb_pow]
    norm_num [Real.logb_self_eq_one]
  have h := logb_le_complexityL_le 3 27 (by decide) (by decide) (by decide)
  simp only [Nat.cast_ofNat, hlog] at h
  norm_num at h
  exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

-- The quotient for 33 has remainder two in base three.
example : 4 ≤ complexityL 3 33 ∧
    (complexityL 3 33 : ℝ) ≤ 3 * Real.logb 3 33 - 1 := by
  have h := logb_le_complexityL_le 3 33 (by decide) (by decide) (by decide)
  have hlog : (3 : ℝ) < Real.logb 3 (33 : ℕ) := by
    calc
      (3 : ℝ) = Real.logb 3 ((3 : ℝ) ^ (3 : ℕ)) := by
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 3)]
        norm_num
      _ < Real.logb 3 (33 : ℕ) := Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
  have hlt : 3 < complexityL 3 33 := by
    exact_mod_cast hlog.trans_le h.1
  exact ⟨hlt, by simpa only [Nat.cast_ofNat] using h.2⟩
