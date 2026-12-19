/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Logic.NaturalsAsSumsOfFourSquares
import Mathlib.Tactic

/-!
# Tests for the natural numbers as the sums of four squares of integers

Seven is a natural number, so it is a sum of four squares of integers; a negative integer is not,
and a sum of four squares of integers is a natural number.
-/

namespace MathlibExtTest.Logic.NaturalsAsSumsOfFourSquares

open MathlibExt.Logic.NaturalsAsSumsOfFourSquares

-- `7 = 2² + 1² + 1² + 1²`, so `7` lies in the set of sums of four squares.
example : (7 : ℤ) ∈ {n : ℤ | ∃ a b c d : ℤ, n = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2} :=
  ⟨2, 1, 1, 1, by norm_num⟩

-- `-1` is not a sum of four squares of integers, since it is not a natural number.
example : (-1 : ℤ) ∉ {n : ℤ | ∃ a b c d : ℤ, n = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2} := by
  rw [← range_natCast_eq_sum_four_sq]
  rintro ⟨m, hm⟩
  omega

-- Every natural number is a sum of four squares of integers.
example (m : ℕ) : ∃ a b c d : ℤ, (m : ℤ) = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
  have h : (m : ℤ) ∈ Set.range ((↑) : ℕ → ℤ) := ⟨m, rfl⟩
  rwa [range_natCast_eq_sum_four_sq] at h

end MathlibExtTest.Logic.NaturalsAsSumsOfFourSquares
