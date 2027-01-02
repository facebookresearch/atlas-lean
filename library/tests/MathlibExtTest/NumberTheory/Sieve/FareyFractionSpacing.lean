/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Sieve.FareyFractionSpacing
import Mathlib.Tactic.NormNum

/-!
# Tests for the spacing of reduced fractions modulo one

The interior pair attains the product bound. The endpoint pair tests the distance across
zero: $1/3$ and $1$ differ by $2/3$ on the line but only by $1/3$ on the circle.
-/

public section

namespace MathlibExtTest

open MathlibExt.NumberTheory MetaMathlibExt

/-- **Spacing of reduced fractions modulo one.** For $Q=3$, the denominator products for
$(1/2,2/3)$ and $(1/3,1)$ give lower bounds $1/6$ and $1/3$, respectively. -/
theorem fareyFractionSpacing_examples :
    (1 / 6 ≤ distToNearestInt (1 / 2 - 2 / 3) ∧ (1 / 9 : ℝ) ≤ 1 / 6) ∧
    (1 / 3 ≤ distToNearestInt (1 / 3 - 1) ∧ (1 / 9 : ℝ) ≤ 1 / 3) := by
  constructor
  · have h := fareyFractionSpacing (Q := 3) (a := 1) (q := 2) (b := 2) (r := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by norm_num)
    simpa only [Nat.cast_one, Nat.cast_ofNat, show (2 : ℝ) * 3 = 6 by norm_num,
      show (3 : ℝ) ^ 2 = 9 by norm_num] using h
  · have h := fareyFractionSpacing (Q := 3) (a := 1) (q := 3) (b := 1) (r := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by norm_num)
    simpa only [Nat.cast_one, Nat.cast_ofNat, mul_one, div_one, show (3 : ℝ) ^ 2 = 9 by norm_num]
      using h

end MathlibExtTest
