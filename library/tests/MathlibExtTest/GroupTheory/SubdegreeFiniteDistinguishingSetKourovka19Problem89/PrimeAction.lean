/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SubdegreeFiniteDistinguishingSetKourovka19Problem89.PrimeAction
import Mathlib.Data.ZMod.Basic

/-!
# Inversion on the group of order three attains the prime action bound
-/

open DistinguishingSet

example : 3 ^ (2 - 1) ≤ Nat.card (Multiplicative (ZMod 3)) := by
  let Q := Multiplicative (ZMod 3)
  let a : MulAut Q := MulEquiv.inv Q
  have hQ : IsPGroup 3 Q := by
    apply IsPGroup.of_card (n := 1)
    exact (Nat.card_zmod 3).trans (pow_one 3).symm
  apply prime_action_bound hQ (by decide : 3 ≠ 2) a
  · apply orderOf_eq_prime
    · rw [sq]
      exact DFunLike.ext _ _ fun x => inv_inv x
    · intro h
      have e := DFunLike.congr_fun h (Multiplicative.ofAdd (1 : ZMod 3))
      exact (by decide : (-(1 : ZMod 3)) ≠ 1) (congrArg Multiplicative.toAdd e)
  · intro j hj hj'
    rw [show j = 1 by omega, pow_one]
