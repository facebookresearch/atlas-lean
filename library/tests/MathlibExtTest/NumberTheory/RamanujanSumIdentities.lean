/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RamanujanSum.Identities

/-! # Client tests for Ramanujan-sum identities -/

open MetaMathlibExt

-- Unit multiplication also works on negative integer arguments.
example : ramanujanSum 12 (-10) = ramanujanSum 12 (-2) := by
  let u : (ZMod 12)ˣ := ZMod.unitOfCoprime 5 (by decide)
  have hu : u.val.val = 5 := by decide
  have h := ramanujanSum_mul_unit (-2) u
  norm_num [hu] at h
  exact h

-- The primitive-root formula also applies at zero, where the finset is empty.
example : ∑ z ∈ primitiveRoots 0 ℂ, z = 0 := by
  rw [sum_primitiveRoots_eq_moebius]
  simp

-- A prime modulus gives a nonzero Möbius value.
example : ramanujanSum 3 1 = -1 := by
  rw [ramanujanSum_one, ArithmeticFunction.moebius_apply_prime Nat.prime_three]
  simp

-- A divisor proof suffices when the complementary factor is symbolic.
example {n d : ℕ} [NeZero n] (hd : d ∣ n) :
    ramanujanSum n d =
      (↑(n.totient / (n / d).totient) : ℂ) * (ArithmeticFunction.moebius (n / d) : ℂ) :=
  ramanujanSum_natCast_of_eq_mul (Nat.div_mul_cancel hd).symm

-- A square factor in the complementary divisor gives a zero.
example : ramanujanSum 12 3 = 0 := by
  change ramanujanSum 12 ((3 : ℕ) : ℤ) = 0
  rw [ramanujanSum_natCast_of_eq_mul (n := 12) (q := 4) (d := 3) rfl]
  have h := ArithmeticFunction.moebius_apply_prime_pow Nat.prime_two (k := 2) (by decide)
  rw [show ArithmeticFunction.moebius 4 = 0 by simpa using h]
  simp

-- The totient quotient is 2, and the complementary modulus is prime.
example : ramanujanSum 12 4 = -2 := by
  change ramanujanSum 12 ((4 : ℕ) : ℤ) = -2
  rw [ramanujanSum_natCast_of_eq_mul (n := 12) (q := 3) (d := 4) rfl,
    ArithmeticFunction.moebius_apply_prime Nat.prime_three]
  have h : Nat.totient 12 / Nat.totient 3 = 2 := by decide
  rw [h]
  norm_num

-- The complementary modulus can be one.
example : ramanujanSum 12 12 = 4 := by
  change ramanujanSum 12 ((12 : ℕ) : ℤ) = 4
  rw [ramanujanSum_natCast_of_eq_mul (n := 12) (q := 1) (d := 12) rfl]
  have h : Nat.totient 12 / Nat.totient 1 = 4 := by decide
  rw [h]
  simp

example : ‖ramanujanSum 12 (-8)‖ ≤ 4 := by
  have h : Int.gcd (-8) 12 = 4 := by decide
  simpa only [h, Nat.cast_ofNat] using norm_ramanujanSum_le_gcd (n := 12) (-8)

example : ‖ramanujanSum 1 (-7)‖ ≤ 1 := by
  have hgcd : Int.gcd (-7) 1 = 1 := by decide
  simpa only [hgcd, Nat.cast_one] using norm_ramanujanSum_le_gcd (n := 1) (-7)

example : ∑ k : ZMod 12, ‖ramanujanSum 12 k.val‖ ^ 2 = 48 := by
  rw [sum_norm_ramanujanSum_sq]
  have h : Nat.totient 12 = 4 := by decide
  rw [h]
  norm_num

example : ∑ k : ZMod 1, ‖ramanujanSum 1 k.val‖ ^ 2 = 1 := by
  rw [sum_norm_ramanujanSum_sq]
  simp
