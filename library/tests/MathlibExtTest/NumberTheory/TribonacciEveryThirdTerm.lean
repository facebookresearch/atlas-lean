/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TribonacciEveryThirdTerm
import Mathlib.Tactic.NormNum

/-! # Checks of the Tribonacci subsequence identity -/

namespace MetaMathlibExt

private def a077943 : ℕ → ℤ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | n + 3 => 2 * a077943 (n + 2) - 2 * a077943 (n + 1) + 2 * a077943 n

-- The first sampled index is 3, not 0.
example : a077943 3 = 2 := by
  have h := two_pow_mul_tribonacci_eq a077943 rfl rfl rfl a077943.eq_4 0
  simpa [tribonacci] using h.symm

-- Index 18 is beyond the three initial samples of the derived recurrence.
example : a077943 18 = 832 := by
  have h := two_pow_mul_tribonacci_eq a077943 rfl rfl rfl a077943.eq_4 5
  norm_num [tribonacci] at h
  exact h.symm

end MetaMathlibExt
