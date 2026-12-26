/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.BohrSetBounds

/-!
# Tests for Bohr set volume and doubling bounds
-/

open MathlibExt.Combinatorics.BohrSet

namespace MathlibExtTest.Combinatorics.Additive.BohrSetBounds

-- When `Γ = ∅`, both bounds reduce to exact identities on `Set.univ`.
example (N : ℕ) [NeZero N] {ρ : ℝ} (hρ : 0 < ρ) (hρ_le : ρ ≤ 1 / 2) :
    (Nat.card (ZMod N) : ℝ) ≤
        ((bohrSet (∅ : Finset (ZMod N →+ UnitAddCircle)) ρ).ncard : ℝ) ∧
      (bohrSet (∅ : Finset (ZMod N →+ UnitAddCircle)) (2 * ρ)).ncard ≤
        (bohrSet (∅ : Finset (ZMod N →+ UnitAddCircle)) ρ).ncard := by
  have h1 := bohrSet_ncard_lower_bound (∅ : Finset (ZMod N →+ UnitAddCircle)) ρ hρ hρ_le
  have h2 := bohrSet_ncard_double_le (∅ : Finset (ZMod N →+ UnitAddCircle)) ρ hρ hρ_le
  exact ⟨by simpa using h1, by simpa using h2⟩

-- Rank-one specialization for the canonical character on `ZMod N`.
example (N : ℕ) [NeZero N] {ρ : ℝ} (hρ : 0 < ρ) (hρ_le : ρ ≤ 1 / 2) :
    (ρ / 2) * (N : ℝ) ≤ ((bohrSet ({ZMod.toAddCircle} :
      Finset (ZMod N →+ UnitAddCircle)) ρ).ncard : ℝ) ∧
      (bohrSet ({ZMod.toAddCircle} : Finset (ZMod N →+ UnitAddCircle)) (2 * ρ)).ncard ≤
        4 * (bohrSet ({ZMod.toAddCircle} :
          Finset (ZMod N →+ UnitAddCircle)) ρ).ncard := by
  have h1 := bohrSet_ncard_lower_bound
    ({ZMod.toAddCircle} : Finset (ZMod N →+ UnitAddCircle)) ρ hρ hρ_le
  have h2 := bohrSet_ncard_double_le
    ({ZMod.toAddCircle} : Finset (ZMod N →+ UnitAddCircle)) ρ hρ hρ_le
  exact ⟨by simpa using h1, by simpa using h2⟩

-- Boundary radius `ρ = 1 / 2` on `ZMod 6`.
example :
    (1 / 4 : ℝ) * 6 ≤ ((bohrSet ({ZMod.toAddCircle} :
      Finset (ZMod 6 →+ UnitAddCircle)) (1 / 2 : ℝ)).ncard : ℝ) ∧
      (bohrSet ({ZMod.toAddCircle} : Finset (ZMod 6 →+ UnitAddCircle)) 1).ncard ≤
        4 * (bohrSet ({ZMod.toAddCircle} :
          Finset (ZMod 6 →+ UnitAddCircle)) (1 / 2 : ℝ)).ncard := by
  have h1 := bohrSet_ncard_lower_bound
    ({ZMod.toAddCircle} : Finset (ZMod 6 →+ UnitAddCircle)) (1 / 2) (by norm_num) le_rfl
  have h2 := bohrSet_ncard_double_le
    ({ZMod.toAddCircle} : Finset (ZMod 6 →+ UnitAddCircle)) (1 / 2) (by norm_num) le_rfl
  norm_num only [Finset.card_singleton, pow_one, Nat.card_zmod, Nat.cast_ofNat] at h1 h2
  exact ⟨by convert h1 using 1; norm_num, by simpa using h2⟩

-- At `ρ = 0`, `bohrSet` equals the intersection of the character kernels (`{0}` on `ZMod 2`).
example :
    bohrSet ({ZMod.toAddCircle} : Finset (ZMod 2 →+ UnitAddCircle)) (2 * (0 : ℝ)) = {0} ∧
      bohrSet ({ZMod.toAddCircle} : Finset (ZMod 2 →+ UnitAddCircle)) 0 = {0} := by
  have h0 : bohrSet ({ZMod.toAddCircle} : Finset (ZMod 2 →+ UnitAddCircle)) 0 = {0} := by
    ext x
    simp [bohrSet]
  exact ⟨by simpa using h0, h0⟩

end MathlibExtTest.Combinatorics.Additive.BohrSetBounds
