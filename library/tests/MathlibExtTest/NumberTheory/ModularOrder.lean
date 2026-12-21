/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ModularOrder

/-! # Tests for `MathlibExt.NumberTheory.ModularOrder` -/

namespace MathlibExtTest.NumberTheory.ModularOrder

open MathlibExt.NumberTheory.GaussPrimitiveRoots (mulOrdMod mulOrdMod_eq_orderOf_natCast)

-- Modulo 0, the residue of 1 is the multiplicative identity.
example : mulOrdMod 0 1 = 1 := by
  rw [mulOrdMod_eq_orderOf_natCast, Nat.cast_one, orderOf_one]

-- Modulo 1, the residue of 0 is also the multiplicative identity.
example : mulOrdMod 1 0 = 1 := by
  rw [mulOrdMod_eq_orderOf_natCast, Nat.cast_zero,
    Subsingleton.elim (0 : ZMod 1) 1, orderOf_one]

-- The nonunit residue of 2 modulo 4 has order zero.
example : orderOf ((2 : ℕ) : ZMod 4) = 0 := by
  rw [← mulOrdMod_eq_orderOf_natCast, mulOrdMod,
    dite_eq_right (by decide : ¬ (2 : ℕ).Coprime 4)]

end MathlibExtTest.NumberTheory.ModularOrder
