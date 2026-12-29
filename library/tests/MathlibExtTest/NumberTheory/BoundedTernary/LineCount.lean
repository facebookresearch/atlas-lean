/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BoundedTernary.LineCount

open MathlibExt.NumberTheory.BoundedTernary

-- The offset vanishes, and the modulus is divisible by both 2 and 3.
example : Nat.card {x : ZMod 72 // x ^ 2 = (36 : ℤ)} ≤
    (72 : ℕ).divisors.card * Int.gcd 72 0 :=
  card_sq_roots_le (n := 36) (k := 72) (by decide) (by decide) (by decide)

-- A negative offset, an odd modulus, and a unit gcd.
example : Nat.card {x : ZMod 15 // x ^ 2 = (4 : ℤ)} ≤ (15 : ℕ).divisors.card := by
  have h := card_sq_roots_le (d := 15) (n := 4) (k := -7)
    (by decide) (by decide) (by decide)
  rw [show Int.gcd (2 * 4) (-7 - 2 * 4) = 1 by decide, mul_one] at h
  exact h
