/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SolubleMinNormalUncountableKourovka5Problem60
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.OrderIsoNat
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Tests for uncountable soluble groups with the minimal condition on normal subgroups -/

namespace MathlibExtTest.SolubleMinNormalUncountableKourovka5Problem60

open MathlibExt.GroupTheory.SolubleMinNormalUncountableKourovka5Problem60Wanted

-- The refutation gives an uncountable soluble group with the minimal condition.
example : ∃ (G : Type) (_ : Group G), Group.IsSolvable G ∧ Uncountable G ∧
    ∀ N : ℕ → Subgroup G, (∀ n, (N n).Normal) → ¬ StrictAnti N := by
  by_contra! h
  refine solubleMinNormalCountable_refuted fun G _ hG hN ↦ ?_
  by_contra hc
  obtain ⟨N, hN', hanti⟩ := h G _ hG (not_countable_iff.1 hc)
  exact hN N hN' hanti

-- Finite groups satisfy the minimal condition.
example (G : Type) [Group G] [Finite G] (N : ℕ → Subgroup G) (_ : ∀ n, (N n).Normal) :
    ¬ StrictAnti N :=
  have : Finite (Subgroup G) := .of_injective _ SetLike.coe_injective
  not_strictAnti_of_wellFoundedLT N

-- The minimal condition can fail: the subgroups `2 ^ n * ℤ` of the integers descend strictly.
example : ∃ N : ℕ → Subgroup (Multiplicative ℤ), (∀ n, (N n).Normal) ∧ StrictAnti N := by
  refine ⟨fun n ↦ Subgroup.zpowers (Multiplicative.ofAdd (2 ^ n)), fun n ↦ inferInstance,
    strictAnti_nat_of_succ_lt fun n ↦ lt_of_le_not_ge ?_ fun h ↦ ?_⟩
  · rw [Subgroup.zpowers_le]
    exact ⟨2, Multiplicative.toAdd.injective (show 2 * (2 : ℤ) ^ n = 2 ^ (n + 1) by ring)⟩
  · obtain ⟨k, hk⟩ := Subgroup.zpowers_le.1 h
    have hk' : k * 2 ^ (n + 1) = 2 ^ n := Multiplicative.ofAdd.injective hk
    have h2 : (2 : ℤ) ^ n ≠ 0 := by positivity
    have : k * 2 = 1 := mul_right_cancel₀ h2 (by rw [one_mul, mul_assoc, ← pow_succ', hk'])
    omega

end MathlibExtTest.SolubleMinNormalUncountableKourovka5Problem60
