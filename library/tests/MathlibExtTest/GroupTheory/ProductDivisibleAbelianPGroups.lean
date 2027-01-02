/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.ProductDivisibleAbelianPGroups

open MathlibExt.GroupTheory.ProductDivisibleAbelianPGroupsKourovka1Problem78Wanted

-- Rank zero is allowed, and the two factors need not be distinct.
example (p : ℕ) (hp : p.Prime) (G : Type) [Group G] [Subsingleton G] :
    IsDivisibleAbelianPGroupFiniteRank p G := by
  have h : IsDivisibleAbelianPGroupFiniteRank p (⊥ : Subgroup G) :=
    ⟨fun _ _ => Subsingleton.elim _ _, IsPGroup.of_bot,
      fun _ _ _ => ⟨1, Subsingleton.elim _ _⟩, Set.toFinite _⟩
  exact productOfDivisibleAbelianPGroups_holds p hp G ⊥ ⊥ h h fun _ =>
    ⟨1, Subgroup.one_mem _, 1, Subgroup.one_mem _, Subsingleton.elim _ _⟩

-- Having finite socle is not enough: divisibility excludes all nontrivial finite groups.
example (p : ℕ) (G : Type) [Group G] [Finite G] [Nontrivial G] :
    ¬ IsDivisibleAbelianPGroupFiniteRank p G := by
  intro h
  obtain ⟨x, hx⟩ := exists_ne (1 : G)
  obtain ⟨y, hy⟩ := h.2.2.1 x (Nat.card G) Finite.card_pos
  exact hx (hy.symm.trans pow_card_eq_one')
