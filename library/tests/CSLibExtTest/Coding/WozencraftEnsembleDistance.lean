/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.WozencraftEnsembleDistance

/-! # Checks of the inclusive bad-weight threshold -/

namespace Cslib.CodingTheory.JustesenTests.WozencraftEnsemble

open Cslib.CodingTheory.Justesen Finset

-- Over F₂ there is one multiplier; the inner code consists of 00 and 11. The bad
-- fraction jumps from zero to one precisely when the radius reaches two.
private def bits : ZMod 2 ≃+ (Fin 1 → ZMod 2) := (AddEquiv.funUnique (Fin 1) (ZMod 2)).symm

example : (badMultipliers bits 1).card = 0 := by decide +kernel
example : (badMultipliers bits 2).card = Fintype.card (ZMod 2)ˣ := by decide +kernel

-- At radius zero, subtracting the zero vector from the volume gives the exact bound for
-- every field and every labeling, not a residual bound of one bad multiplier.
example {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k : ℕ}
    (φ : F ≃+ (Fin k → ZMod 2)) : (badMultipliers φ 0).card = 0 := by
  have h := wozencraft_bad_fraction_le_volume φ 0
  have hp : (0 : ℝ) < Fintype.card Fˣ := Nat.cast_pos.mpr Fintype.card_pos
  simp only [Nat.zero_add, sum_range_one, Nat.choose_zero_right, Nat.sub_self, Nat.cast_zero,
    zero_div, div_le_iff₀ hp, zero_mul] at h
  exact Nat.eq_zero_of_le_zero (by exact_mod_cast h)

end Cslib.CodingTheory.JustesenTests.WozencraftEnsemble
