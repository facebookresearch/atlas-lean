/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BernoulliDerivativeDenominatorLargePartEventuallyGtDescFactorial

/-! # Tests for the growth of the large-prime part -/

open MetaMathlibExt

-- The strict inequality need not hold at a small index.
example : bernoulliDiffDenominatorLargePart 192 = 1 := by decide +kernel

-- Immediately above √100 the prime 11 fails the digit test; exactly 13 and 17 pass.
example : bernoulliDiffDenominatorLargePart 100 = 13 * 17 := by decide +kernel

-- The first two rising factors occur in the right order and start strictly above n.
example : ∃ N : ℕ, ∀ n, N < n → (n + 1) * (n + 2) < bernoulliDiffDenominatorLargePart n := by
  obtain ⟨N, h⟩ := bernoulliDiffDenominatorLargePart_eventually_gt_descFactorial 2 (by decide)
  exact ⟨N, fun n hn => by simpa [Nat.descFactorial_succ] using h n hn⟩
