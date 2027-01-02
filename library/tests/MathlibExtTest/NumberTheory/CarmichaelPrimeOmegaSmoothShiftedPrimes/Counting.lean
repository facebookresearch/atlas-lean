/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CarmichaelPrimeOmegaSmoothShiftedPrimes.Counting
import Mathlib.Tactic

open MetaMathlibExt.SmoothShiftedPrimes

-- A predecessor with several prime divisors and a witness strictly inside the interval.
example : ∀ r : ℕ, r.Prime → r ∣ 31 - 1 → (r : ℝ) ≤ 7 := by
  exact smooth_of_divisor (p := 5) (q := 31) (X := 31) (by norm_num) (by decide) (by norm_num)
    (by decide) (by decide) (by norm_num) (by norm_num)

example : ∀ r : ℕ, r.Prime → r ∣ 11 - 1 → (r : ℝ) ≤ 5 := by
  exact smooth_of_divisor (p := 5) (q := 11) (X := 11) (by norm_num) (by decide) (by norm_num)
    (by decide) (by decide) (by norm_num) (by norm_num)
