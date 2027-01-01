/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Geometry.ThinShellFleury2010

/-! # Fleury's thin-shell bound: finiteness and a weaker exponent in large dimensions -/

namespace MathlibExtTest.Probability.Geometry.ThinShellFleury2010

open MathlibExt.Probability.ThinShell

-- The thin-shell width is finite in every large dimension.
example : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → thinShellWidth n < ⊤ := by
  obtain ⟨C, -, N, -, h⟩ := fleury2010_width_bound
  exact ⟨N, fun n hn ↦ (h n hn).trans_lt ENNReal.ofReal_lt_top⟩

-- The exponent `1/2` also bounds it, from some dimension on.
example : ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    thinShellWidth n ≤ ENNReal.ofReal (C * Real.sqrt n) := by
  obtain ⟨C, hC, N, hN, h⟩ := fleury2010_width_bound
  refine ⟨C, hC, N, fun n hn ↦ (h n hn).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  rw [Real.sqrt_eq_rpow]
  simp only [Real.rpow_eq_pow]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)) hC.le

end MathlibExtTest.Probability.Geometry.ThinShellFleury2010
