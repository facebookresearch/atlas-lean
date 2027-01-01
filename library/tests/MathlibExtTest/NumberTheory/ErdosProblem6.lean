/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ErdosProblem6

open MathlibExt.NumberTheory.ErdosProblem6Wanted

-- The consecutive primes 17, 19, 23 and 29 give three strictly increasing gaps.
example : primeGap 6 = 2 ∧ primeGap 7 = 4 ∧ primeGap 8 = 6 := by
  have h₆ : Nat.nth Nat.Prime 6 = 17 := Nat.nth_count (by decide : Nat.Prime 17)
  have h₇ : Nat.nth Nat.Prime 7 = 19 := Nat.nth_count (by decide : Nat.Prime 19)
  have h₈ : Nat.nth Nat.Prime 8 = 23 := Nat.nth_count (by decide : Nat.Prime 23)
  have h₉ : Nat.nth Nat.Prime 9 = 29 := Nat.nth_count (by decide : Nat.Prime 29)
  simp [primeGap, h₆, h₇, h₈, h₉]

example : conjecture := conjecture_holds
