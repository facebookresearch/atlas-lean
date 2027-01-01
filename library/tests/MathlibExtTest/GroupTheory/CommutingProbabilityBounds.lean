/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GroupTheory.CommutingProbabilityBounds

/-!
# Tests for the commuting probability bounds
-/

example : commProb (DihedralGroup 4) ≤ 5 / 8 :=
  commProb_le_five_eighths (DihedralGroup.not_commutative (by decide) (by decide))

example (G : Type*) [Group G] [Fintype G] :
    ∑ x : G, Nat.card (Subgroup.centralizer {x}) = Nat.card (ConjClasses G) * Nat.card G := by
  rw [← card_comm_eq_sum_card_centralizer, card_comm_eq_card_conjClasses_mul_card]

-- Recover the class-count inequality, without any normality assumption on H.
example {G : Type*} [Group G] [Finite G] (H : Subgroup G) :
    Nat.card (ConjClasses G) ≤ H.index * Nat.card (ConjClasses H) := by
  have h := H.commProb_le_subgroup
  rw [commProb_def', commProb_def', div_le_div_iff₀ (Nat.cast_pos.mpr Nat.card_pos)
    (Nat.cast_pos.mpr Nat.card_pos), ← H.index_mul_card, Nat.cast_mul, ← mul_assoc,
    mul_comm _ (H.index : ℚ)] at h
  apply Nat.le_of_mul_le_mul_right _ (Nat.card_pos (α := H))
  exact_mod_cast h

example (G : Type*) [Group G] [Finite G] : commProb G ≤ commProb (⊥ : Subgroup G) :=
  (⊥ : Subgroup G).commProb_le_subgroup
