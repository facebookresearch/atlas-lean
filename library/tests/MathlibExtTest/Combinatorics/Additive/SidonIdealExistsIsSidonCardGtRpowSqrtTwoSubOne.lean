/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.SidonIdealExistsIsSidonCardGtRpowSqrtTwoSubOne

/-! # Tests for dense infinite Sidon sets -/

namespace MathlibExtTest.Combinatorics.Additive.SidonIdealExistsIsSidonCardGtRpowSqrtTwoSubOne

open Filter MetaMathlibExt

/-- The same Sidon witness is infinite and eventually beats the cube-root bound. -/
example : ∃ A : Set ℕ, A.IsSidon ∧ A.Infinite ∧
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (1 / 3 : ℝ) < (A ∩ Set.Icc 1 n).ncard := by
  obtain ⟨A, hSidon, hGrowth⟩ := exists_isSidon_card_gt_rpow_sqrt_two_sub_one
  have hs : (4 / 3 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have he : 0 < Real.sqrt 2 - 1 - 1 / 3 := by linarith
  have hg : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (1 / 3 : ℝ) < (A ∩ Set.Icc 1 n).ncard := by
    simpa only [sub_sub_cancel] using hGrowth _ he
  refine ⟨A, hSidon, ?_, hg⟩
  intro hA
  obtain ⟨n, hn⟩ := eventually_atTop.1 hg
  let m := max n (A.ncard ^ 3)
  have hm := hn m (le_max_left _ _)
  have hle : (A ∩ Set.Icc 1 m).ncard ≤ A.ncard :=
    Set.ncard_le_ncard Set.inter_subset_left hA
  have hpow : (A.ncard : ℝ) ≤ (m : ℝ) ^ (1 / 3 : ℝ) := by
    have hbase : (A.ncard : ℝ) ^ (3 : ℝ) ≤ (m : ℝ) := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact_mod_cast le_max_right n (A.ncard ^ 3)
    have h := Real.rpow_le_rpow (by positivity) hbase (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rwa [← Real.rpow_mul (by positivity), show (3 : ℝ) * (1 / 3) = 1 by norm_num,
      Real.rpow_one] at h
  exact (hm.trans_le (by exact_mod_cast hle)).not_ge hpow

end MathlibExtTest.Combinatorics.Additive.SidonIdealExistsIsSidonCardGtRpowSqrtTwoSubOne
