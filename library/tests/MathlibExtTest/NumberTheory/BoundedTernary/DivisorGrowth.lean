/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BoundedTernary.DivisorGrowth
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Positivity

open Filter MathlibExt.NumberTheory.BoundedTernary

-- Apply the uniform bound to a power of two to count dyadic scales.
example {u : ℝ} (hu : 0 < u) :
    ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, 0 < d → d ≤ n ^ 3 →
      (Nat.log 2 d : ℝ) + 1 ≤ (n : ℝ) ^ u := by
  filter_upwards [eventually_divisor_bound hu] with n hn d hd hd'
  simpa [Nat.divisors_prime_pow Nat.prime_two] using
    hn _ ((Nat.pow_log_le_self 2 hd.ne').trans hd')
