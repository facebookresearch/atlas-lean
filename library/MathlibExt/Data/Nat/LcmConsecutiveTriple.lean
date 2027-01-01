/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Notation
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Ring.RingNF

/-!
# The least common multiple of three consecutive integers

The lower bound holds for every natural `n`, with natural-number subtraction and division.
For `n ≥ 2`, the bound follows because adjacent terms are coprime and the greatest common divisor
of `n - 1` and `n + 1` is at most `2`. In this range, the least common multiple equals the product
for even `n` and half the product for odd `n`. At `n = 0` or `n = 1`, natural-number subtraction
gives `n - 1 = 0`, so both sides of the bound are zero.
-/

@[expose] public section

namespace Nat

/-- For every natural `n`, `(n - 1) * n * (n + 1) / 2 ≤ lcm (n - 1) (lcm n (n + 1))`,
with natural-number subtraction and division. -/
theorem sub_one_mul_mul_add_one_div_two_le_lcm (n : ℕ) :
    (n - 1) * n * (n + 1) / 2 ≤
      Nat.lcm (n - 1) (Nat.lcm n (n + 1)) := by
  obtain _ | a := n
  · simp
  have hbc : Nat.Coprime (a + 1) (a + 1 + 1) :=
    Nat.coprime_self_add_right.2 (Nat.coprime_one_right (a + 1))
  rw [Nat.add_sub_cancel, hbc.lcm_eq_mul, Nat.mul_assoc]
  have hd : Nat.gcd a ((a + 1) * (a + 1 + 1)) ∣ 2 := by
    refine (Nat.dvd_add_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left a _) (a + 3))).1 ?_
    convert Nat.gcd_dvd_right a ((a + 1) * (a + 1 + 1)) using 1
    ring
  have hbound := Nat.mul_le_mul_right (Nat.lcm a ((a + 1) * (a + 1 + 1)))
    (Nat.le_of_dvd Nat.two_pos hd)
  rw [Nat.gcd_mul_lcm] at hbound
  omega

end Nat
