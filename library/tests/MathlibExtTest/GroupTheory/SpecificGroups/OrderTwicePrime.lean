/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Data.ZMod.Basic
import MathlibExt.GroupTheory.SpecificGroups.OrderTwicePrime

/-! # Regression tests for groups of order `2 * p` -/

set_option warningAsError true
set_option linter.style.longLine true

open MetaMathlibExt

/-- The dihedral group of order `6` falls in the dihedral case. -/
example : ¬IsCyclic (DihedralGroup 3) ∧ Nonempty (DihedralGroup 3 ≃* DihedralGroup 3) := by
  rcases isCyclic_xor_nonempty_mulEquiv_dihedralGroup_of_card_eq_two_mul_prime
      (G := DihedralGroup 3) (p := 3) (by decide) (by decide) DihedralGroup.nat_card with
    ⟨_, h⟩ | h
  · exact absurd ⟨MulEquiv.refl _⟩ h
  · exact h

/-- The cyclic group of order `14` falls in the cyclic case. -/
example : ¬Nonempty (Multiplicative (ZMod 14) ≃* DihedralGroup 7) := by
  have hcard : Nat.card (Multiplicative (ZMod 14)) = 2 * 7 := by
    change Nat.card (ZMod 14) = 14
    rw [Nat.card_eq_fintype_card, ZMod.card]
  rcases isCyclic_xor_nonempty_mulEquiv_dihedralGroup_of_card_eq_two_mul_prime
      (p := 7) (by decide) (by decide) hcard with ⟨_, h⟩ | ⟨h, _⟩
  · exact h
  · exact absurd (inferInstance : IsCyclic (Multiplicative (ZMod 14))) h
