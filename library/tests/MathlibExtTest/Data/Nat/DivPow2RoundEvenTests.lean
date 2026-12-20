/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Data.Nat.DivPow2RoundEven

/-! # Tests for nearest-even division by powers of two -/

namespace Nat

-- Both tie directions, the adjacent non-ties and exponent zero.
example : divPow2RoundEven 10 2 = 2 := by decide
example : divPow2RoundEven 14 2 = 4 := by decide
example : divPow2RoundEven 9 2 = 2 := by decide
example : divPow2RoundEven 11 2 = 3 := by decide
example : divPow2RoundEven 5 0 = 5 := by rfl

-- The shifted-adder expression applies at a positive exponent.
example : (14 + (2 ^ (2 - 1) - 1) + 14 / 2 ^ 2 % 2) / 2 ^ 2 = divPow2RoundEven 14 2 :=
  divPow2RoundEven_adder 14 2 (by decide)

example : divPow2RoundEven (10 * 2 ^ 5) (2 + 5) = 2 := by
  rw [divPow2RoundEven_mul_pow]
  decide

example : divPow2RoundEven 0 3 = 0 := divPow2RoundEven_zero 3
example : divPow2RoundEven 11 2 ≤ 11 / 2 ^ 2 + 1 := divPow2RoundEven_le_div_add_one 11 2
example : 9 / 2 ^ 2 ≤ divPow2RoundEven 9 2 := div_le_divPow2RoundEven 9 2
example : divPow2RoundEven 11 2 ≤ 3 := divPow2RoundEven_le_of_lt 11 2 3 (by decide)
example : divPow2RoundEven (3 * 2 ^ 2) 2 = 3 := divPow2RoundEven_exact 3 2
example : divPow2RoundEven 12 2 ≤ 3 := divPow2RoundEven_le_of_le 12 2 3 (by decide)
example : 3 ≤ divPow2RoundEven 13 2 := le_divPow2RoundEven_of_le 13 2 3 (by decide)
example : divPow2RoundEven (2 * 3 * 2 ^ 2 + 10) 2 = 2 * 3 + divPow2RoundEven 10 2 :=
  divPow2RoundEven_add_even 3 10 2
example : divPow2RoundEven 1 2 = 0 := divPow2RoundEven_eq_zero 1 2 (by decide) (by decide)

-- Clients can recover the result using only distance and parity.
example : divPow2RoundEven 14 2 = 4 :=
  (divPow2RoundEven_eq_iff_of_pos 14 2 4 (by decide)).mpr ⟨by decide, fun _ => by decide⟩

example : divPow2RoundEven 5 0 = 5 :=
  (divPow2RoundEven_eq_iff 5 0 5).mpr ⟨by decide, fun h => nomatch h⟩

-- Three is within half a step, but the tie selects two.
example : ((10 : Int) - ↑(3 * 2 ^ (2 : Nat) : Nat)).natAbs ≤ 2 ^ ((2 : Nat) - 1) := by decide
example : divPow2RoundEven 10 2 ≠ 3 := by
  intro h
  have heven := ((divPow2RoundEven_eq_iff_of_pos 10 2 3 (by decide)).mp h).2 (by decide)
  exact (by decide : (3 : Nat) % 2 ≠ 0) heven

example : divPow2RoundEven 10 2 ≠ (10 + 2 ^ ((2 : Nat) - 1)) / 2 ^ (2 : Nat) := by decide

-- Dropping the positive-exponent assumption from the adder formula changes the result.
example : (3 + (2 ^ ((0 : Nat) - 1) - 1) + 3 / 2 ^ (0 : Nat) % 2) / 2 ^ (0 : Nat) ≠
    divPow2RoundEven 3 0 := by decide

end Nat
