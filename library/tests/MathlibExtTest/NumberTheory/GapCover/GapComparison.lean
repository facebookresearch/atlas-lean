/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GapCover.GapComparison
import Mathlib.Tactic

open Filter Real MathlibExt.NumberTheory.GapCover

example : ∀ᶠ R : ℕ in atTop, ∀ n : ℕ, 1 < log n → 2 ≤ log (log (log n)) →
    log n ≤ 4 * ((10000 * R ^ 100 : ℕ) : ℝ) →
    log n * log (log n) * log (log (log (log n))) / (log (log (log n))) ^ 2 ≤
      (coverLength 16000000 R : ℝ) := by
  simpa only [one_mul, mul_one] using eventually_gapComparison (c := 1) zero_lt_one
