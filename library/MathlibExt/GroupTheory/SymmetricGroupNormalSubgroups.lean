/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-!
# Normal subgroups of the symmetric group

We classify the normal subgroups of the symmetric group in degree at least five
(Milne, *Group Theory*, version 4.01, Corollary 4.37).
-/

public section

namespace Equiv.Perm

/-- On a finite type with at least five elements, a subgroup of the permutation group
is normal if and only if it is trivial, the alternating subgroup, or the whole group. -/
theorem normal_iff_eq_bot_or_eq_alternatingGroup_or_eq_top
    {α : Type*} [DecidableEq α] [Fintype α] (hα : 5 ≤ Nat.card α)
    (N : Subgroup (Perm α)) :
    N.Normal ↔ N = ⊥ ∨ N = alternatingGroup α ∨ N = ⊤ := by
  constructor
  · intro hN
    rcases eq_or_ne N ⊥ with hbot | hbot
    · exact Or.inl hbot
    rcases eq_or_ne N ⊤ with htop | htop
    · exact Or.inr (Or.inr htop)
    let _ : N.Normal := hN
    have hnontrivial : Nontrivial N := by
      rwa [Subgroup.nontrivial_iff_ne_bot]
    have hle : alternatingGroup α ≤ N := alternatingGroup_le_of_normal hα hnontrivial
    have : Nontrivial α := by
      rw [← Fintype.one_lt_card_iff_nontrivial, ← Nat.card_eq_fintype_card]
      exact lt_of_lt_of_le (by decide : 1 < 5) hα
    -- The index of a proper supergroup of the alternating group must be two.
    have hdvd : N.index ∣ 2 := by
      simpa only [alternatingGroup.index_eq_two] using Subgroup.index_dvd_of_le hle
    have hindex : N.index = 2 := by
      have hle_two := Nat.le_of_dvd (by decide : 0 < 2) hdvd
      have hne_zero : N.index ≠ 0 := Subgroup.index_ne_zero_of_finite
      have hne_one : N.index ≠ 1 := fun h => htop (Subgroup.index_eq_one.mp h)
      omega
    exact Or.inr (Or.inl (eq_alternatingGroup_of_index_eq_two hindex))
  · rintro (rfl | rfl | rfl) <;> infer_instance

end Equiv.Perm
