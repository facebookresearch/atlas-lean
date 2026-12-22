/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LcmDenseSetsExistsDenseSetLargeLcm

/-! # Tests for dense sets with unusually large least common multiples -/

namespace MathlibExtTest.NumberTheory.LcmDenseSetsExistsDenseSetLargeLcm

open Filter MetaMathlibExt

example : ∃ (A : Set ℕ) (K : ℝ), 0 < K ∧ ∀ᶠ x in atTop,
    1 < recipSumUpTo A x ∧ lcmReciprocalSum A x ≤ K * recipSumUpTo A x ^ 2 := by
  obtain ⟨A, ⟨e, he, hformula⟩, K, hK, hlcm⟩ :=
    exists_dense_set_large_lcm 2 (by norm_num)
  have hsmall : ∀ᶠ x in atTop, -(1 / 2 : ℝ) < e x :=
    he.eventually (lt_mem_nhds (by norm_num))
  refine ⟨A, K, hK, ?_⟩
  filter_upwards [hformula, hsmall, hlcm] with x hformula hsmall hlcm
  refine ⟨?_, hlcm⟩
  rw [hformula, Real.one_lt_exp_iff]
  have h₂ : 0 < truncLog2 x := zero_lt_one.trans_le (one_le_truncLog _)
  have h₃ : 0 < truncLog3 x := zero_lt_one.trans_le (one_le_truncLog _)
  exact mul_pos (mul_pos (by linarith only [hsmall]) (Real.rpow_pos_of_pos h₂ _)) h₃

end MathlibExtTest.NumberTheory.LcmDenseSetsExistsDenseSetLargeLcm
