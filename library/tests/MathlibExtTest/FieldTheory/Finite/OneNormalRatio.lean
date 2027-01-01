/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.FieldTheory.Finite.OneNormalRatio
import Mathlib.Algebra.Field.ZMod

namespace FiniteField.OneNormalRatioTests

open Module

private noncomputable abbrev N (K L : Type*) [Field K] [Field L] [Algebra K L] (n k : ℕ) :=
  Nat.card {a : L // finrank K (Submodule.span K (Set.range fun i : ℕ => a ^ (Nat.card K ^ i))) +
    k = n}

-- Repeated linear factors: the multiplier is 3, not 3−1; there are two distinct linear factors.
example (L : Type*) [Field L] [Algebra (ZMod 3) L] [FiniteDimensional (ZMod 3) L]
    (hd : finrank (ZMod 3) L = 6) : 3 * N (ZMod 3) L 6 1 = 2 * N (ZMod 3) L 6 0 := by
  have h := card_oneNormal_mul_eq_normal (ZMod 3) L (by omega)
  dsimp only at h
  rw [hd] at h
  change (if ringChar (ZMod 3) ∣ 6 then Nat.card (ZMod 3) else Nat.card (ZMod 3) - 1) *
    N (ZMod 3) L 6 1 = (Nat.gcd 6 (Nat.card (ZMod 3) - 1)) * N (ZMod 3) L 6 0 at h
  rw [Nat.card_eq_fintype_card (α := ZMod 3), ZMod.card, ZMod.ringChar_zmod_n,
    ite_eq_left (by decide : 3 ∣ 6)] at h
  exact h

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

-- Simple linear factors: the multiplier is q−1. Here gcd(3,4)=1, so N₀=4N₁.
example (L : Type*) [Field L] [Algebra (ZMod 5) L] [FiniteDimensional (ZMod 5) L]
    (hd : finrank (ZMod 5) L = 3) : 4 * N (ZMod 5) L 3 1 = N (ZMod 5) L 3 0 := by
  have h := card_oneNormal_mul_eq_normal (ZMod 5) L (by omega)
  dsimp only at h
  rw [hd] at h
  change (if ringChar (ZMod 5) ∣ 3 then Nat.card (ZMod 5) else Nat.card (ZMod 5) - 1) *
    N (ZMod 5) L 3 1 = (Nat.gcd 3 (Nat.card (ZMod 5) - 1)) * N (ZMod 5) L 3 0 at h
  rw [Nat.card_eq_fintype_card (α := ZMod 5), ZMod.card, ZMod.ringChar_zmod_n,
    ite_eq_right (by decide : ¬5 ∣ 3), show (Nat.gcd 3 (5 - 1)) = 1 by decide, one_mul] at h
  exact h

end FiniteField.OneNormalRatioTests
