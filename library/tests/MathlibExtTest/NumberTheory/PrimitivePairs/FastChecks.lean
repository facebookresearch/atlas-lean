/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimitivePairs.FastChecks

open MetaMathlibExt.PrimitivePairs

example (F : Type) [Field F] [Fintype F] (h : Fintype.card F = 12) : False :=
  incompatible_false h (a := 2) (b := 3) (by decide +kernel)

example (F : Type) [Field F] [Fintype F] (h : Fintype.card F = 11) :
    ∃ z : F, IsPrimitiveRoot z 10 ∧ IsPrimitiveRoot (z + z⁻¹) 10 :=
  pair_of_test h (ps := [2, 5]) (x := 2) (y := 8) (by
    rw [show 11 - 1 = 2 * 5 by rfl, Nat.primeFactors_mul (by decide) (by decide),
      Nat.prime_two.primeFactors, (by decide : Nat.Prime 5).primeFactors]
    decide) (by decide +kernel)

example : pairTest 11 [2, 5] 2 7 = false := by decide +kernel

example : orderTest 9 [2] 3 = false := by decide +kernel

example : pairTest 33093061 [2, 3, 5, 7, 11, 13, 19, 29] 23 5755338 = true := by
  decide +kernel
