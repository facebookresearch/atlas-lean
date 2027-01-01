/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.EvenPseudoprimeSmoothReciprocalTail

/-!
# Tests for Rankin's bound for reciprocal sums of smooth numbers

For `y = 2`, `x = 3` and `s = 1 / 2`, the bound compares the reciprocals of the `2`-smooth
integers above `3` with `3 ^ (-(1 / 2))` times the sum of `n ^ (-(1 / 2))` over all `2`-smooth
integers. With `s = 1 / 2` the bound holds for every `2 ≤ y < x`.
-/

open MetaMathlibExt

namespace MathlibExtTest.NumberTheory.EvenPseudoprimeSmoothReciprocalTail

/-- The bound for `y = 2`, `x = 3` and `s = 1 / 2`. -/
example :
    ∑' n : {n : ℕ // n ∈ Nat.smoothNumbers (⌊(2 : ℝ)⌋₊ + 1) ∧ (3 : ℝ) < n}, (1 : ℝ) / n ≤
      (3 : ℝ) ^ (-(1 / 2 : ℝ)) *
        ∑' n : Nat.smoothNumbers (⌊(2 : ℝ)⌋₊ + 1), (n : ℝ) ^ (-(1 - 1 / 2 : ℝ)) :=
  smoothReciprocalTail_le_rpow_mul_smoothZeta le_rfl (by norm_num) (by norm_num) (by norm_num)

/-- The bound with `s = 1 / 2` for every `2 ≤ y < x`. -/
example {x y : ℝ} (hy : 2 ≤ y) (hyx : y < x) :
    ∑' n : {n : ℕ // n ∈ Nat.smoothNumbers (⌊y⌋₊ + 1) ∧ x < n}, (1 : ℝ) / n ≤
      x ^ (-(1 / 2 : ℝ)) * ∑' n : Nat.smoothNumbers (⌊y⌋₊ + 1), (n : ℝ) ^ (-(1 - 1 / 2 : ℝ)) :=
  smoothReciprocalTail_le_rpow_mul_smoothZeta hy hyx (by norm_num) (by norm_num)

end MathlibExtTest.NumberTheory.EvenPseudoprimeSmoothReciprocalTail
