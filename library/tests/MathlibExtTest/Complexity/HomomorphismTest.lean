/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.HomomorphismTest
import Mathlib.Data.ZMod.Basic

/-! # Finite examples for plurality testing -/

open MathlibExt.Complexity.HomomorphismTest

private def corrupt (x : ZMod 23) : ZMod 23 := if x = 0 then 1 else x

-- One altered output in an odd-order group. At zero, all 23 difference votes are zero.
example : (voters corrupt 0 0).card = 23 ∧ (voters corrupt 0 1).card = 0 := by decide +kernel

-- Enumerate the actual pairs rather than assuming that the three error events are disjoint.
example : (rejects corrupt).card = 67 ∧ (67 : ℚ) / 529 < 1 / 6 := by decide +kernel

-- The rejection rate of the same altered map, and its distance to the closest homomorphism.
example : rejectionRate corrupt = 67 / 529 := by
  have hc : (rejects corrupt).card = 67 := by decide +kernel
  rw [rejectionRate, hc, Fintype.card_prod, ZMod.card]
  decide +kernel

example : rejectionRate corrupt < 1 / 6 := by
  have hc : (rejects corrupt).card = 67 := by decide +kernel
  rw [rejectionRate, hc, Fintype.card_prod, ZMod.card]
  decide +kernel

example : distanceToHom corrupt = 1 / 23 := by
  have h23 : ((Fintype.card (ZMod 23) : ℕ) : ℚ) = 23 := by decide +kernel
  apply le_antisymm
  · have hc : (Finset.univ.filter fun x : ZMod 23 => corrupt x ≠ x).card = 1 := by decide +kernel
    calc distanceToHom corrupt ≤ distance corrupt (AddMonoidHom.id (ZMod 23)) :=
          distanceToHom_le corrupt (AddMonoidHom.id (ZMod 23))
      _ = 1 / 23 := by
          change ((Finset.univ.filter fun x : ZMod 23 => corrupt x ≠ x).card : ℚ) /
            Fintype.card (ZMod 23) = 1 / 23
          rw [hc, h23]
          decide +kernel
  · obtain ⟨φ, hφ⟩ := exists_closest corrupt
    have h0 : (0 : ZMod 23) ∈ Finset.univ.filter fun x : ZMod 23 => corrupt x ≠ φ x := by
      rw [Finset.mem_filter, map_zero]
      exact ⟨Finset.mem_univ _, by decide +kernel⟩
    have hpos : (1 : ℚ) ≤ ((Finset.univ.filter fun x : ZMod 23 => corrupt x ≠ φ x).card : ℚ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Finset.card_pos.mpr ⟨0, h0⟩).ne'
    rw [← hφ]
    change (1 : ℚ) / 23 ≤ ((Finset.univ.filter fun x : ZMod 23 => corrupt x ≠ φ x).card : ℚ) /
      Fintype.card (ZMod 23)
    rw [h23]
    exact div_le_div_of_nonneg_right hpos (by decide +kernel)

-- A cubic nonlinearity on the group of order five has a genuine tie for the most frequent vote.
private def cubic (x : ZMod 5) : ZMod 5 := x ^ 3

example : (voters cubic 1 1).card = 2 ∧ (voters cubic 1 2).card = 2 ∧
    ∀ v, (voters cubic 1 v).card ≤ 2 := by decide +kernel

-- A constant nonzero shift of a homomorphism has perfect self-consistency of its difference
-- votes but fails every original addition test. These two tests must not be conflated.
private def shifted (x : ZMod 3) : ZMod 3 := x + 1

example : (rejects shifted).card = 9 ∧ ∀ x, (voters shifted x x).card = 3 := by decide +kernel
