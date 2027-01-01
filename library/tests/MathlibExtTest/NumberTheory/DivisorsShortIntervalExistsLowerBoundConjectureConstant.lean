/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DivisorsShortIntervalExistsLowerBoundConjectureConstant
import Mathlib.Tactic.NormNum

/-! # Tests for many divisors in a short window near `n ^ θ`

At `θ = 1 / 2` and `ε = 1 / 4` the lower bound
`c √ε (θ (1 - θ)) ^ (3 / 2) (1 / (θ ^ θ (1 - θ) ^ (1 - θ))) ^ (1 / ε)` equals
`c · (1 / 2) · (1 / 8) · 16 = c`, so every `k` that bounds, for all `n ≥ 1`, the number of divisors
of `n` in `[√n, √n + n ^ (1 / 4)]` is at least `c`.
-/

namespace MathlibExtTest.NumberTheory.DivisorsShortIntervalExistsLowerBoundConjectureConstant

open MetaMathlibExt

-- At `θ = 1 / 2` and `ε = 1 / 4` the bound simplifies to `c ≤ k`.
example : ∃ c : ℝ, 0 < c ∧ ∀ k : ℝ,
    (∀ n : ℕ, 1 ≤ n →
      (shortIntervalDivisorCount n ((n : ℝ) ^ (1 / 2 : ℝ)) ((n : ℝ) ^ (1 / 4 : ℝ)) : ℝ) ≤ k) →
    c ≤ k := by
  obtain ⟨c, hc, h⟩ := exists_lower_bound_conjecture_constant
  refine ⟨c, hc, fun k hk => ?_⟩
  have hb := h (1 / 2) (1 / 4) k (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num at hk ⊢; exact hk)
  have e1 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have e2 : ((1 / 2 : ℝ) * (1 - 1 / 2)) ^ (3 / 2 : ℝ) = 1 / 8 := by
    rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2) ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num), show (2 : ℝ) * (3 / 2) = (3 : ℕ) by norm_num,
      Real.rpow_natCast]
    norm_num
  have e3 : (1 / ((1 / 2 : ℝ) ^ (1 / 2 : ℝ) * (1 - 1 / 2) ^ (1 - 1 / 2 : ℝ))) ^ (1 / (1 / 4) : ℝ) =
      16 := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.rpow_add (by norm_num),
      show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one,
      show (1 / (1 / 4) : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
    norm_num
  rw [e1, e2, e3] at hb
  linarith

end MathlibExtTest.NumberTheory.DivisorsShortIntervalExistsLowerBoundConjectureConstant
