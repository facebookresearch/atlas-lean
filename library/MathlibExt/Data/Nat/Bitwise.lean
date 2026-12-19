/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

/-!
# Bitwise operations on natural numbers

The relation between XOR with an all-ones mask and subtraction is copied from
the formal-math Internet checksum formalization.
-/

public section

namespace Nat

/-- XOR with the all-ones mask for `n` bits complements the bits of a natural number
below `2 ^ n`. -/
theorem xor_two_pow_sub_one : ∀ (n x : Nat), x < 2 ^ n → x ^^^ (2 ^ n - 1) =
    2 ^ n - 1 - x := by
  intro n
  induction n with
  | zero =>
    intro x hx
    have : x = 0 := by omega
    subst this
    simp
  | succ n ih =>
    intro x hx
    have hp : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hq : x / 2 < 2 ^ n := by rw [Nat.pow_succ] at hx; omega
    have ihq := ih (x / 2) hq
    have hhalf : (x ^^^ (2 ^ (n + 1) - 1)) / 2 = 2 ^ n - 1 - x / 2 := by
      rw [Nat.xor_div_two, show (2 ^ (n + 1) - 1) / 2 = 2 ^ n - 1 by
        rw [Nat.pow_succ]; omega, ihq]
    have hmod : (x ^^^ (2 ^ (n + 1) - 1)) % 2 = 1 - x % 2 := by
      have h1 : (2 ^ (n + 1) - 1) % 2 = 1 := by rw [Nat.pow_succ]; omega
      rw [Nat.xor_mod_two_pow (n := 1)] at *
      simp only [Nat.pow_one] at *
      rw [h1]
      have : x % 2 = 0 ∨ x % 2 = 1 := by omega
      rcases this with h | h <;> rw [h] <;> decide
    generalize hy : x ^^^ (2 ^ (n + 1) - 1) = y at hhalf hmod ⊢
    have hdm := Nat.div_add_mod y 2
    have h2 : (2 : Nat) ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; omega
    omega

end Nat
