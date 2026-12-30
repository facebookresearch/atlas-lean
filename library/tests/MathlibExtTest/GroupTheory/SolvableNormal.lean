/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SolvableNormal

/-!
# Tests of the two solvability results

In a simple group the minimal normal subgroup may be the whole group. In the quotient test
the denominator may be trivial and the abelian subgroup may be the entire quotient.
-/

open Subgroup

example (G : Type) [Group G] [Finite G] [IsSimpleGroup G] [Group.IsSolvable G] :
    ∃ p k : ℕ, p.Prime ∧ 0 < k ∧ Nonempty (G ≃* (Fin k → Multiplicative (ZMod p))) := by
  have h := isElementaryAbelian_and_exists_equiv_of_isMinimalNormal (⊤ : Subgroup G)
    ⟨inferInstance, top_ne_bot, fun H hH _ => IsSimpleGroup.eq_bot_or_eq_top_of_normal H⟩
  obtain ⟨p, k, hp, hk, ⟨e⟩⟩ := h.2
  exact ⟨p, k, hp, hk, ⟨Subgroup.topEquiv.symm.trans e⟩⟩

example (G : Type*) [Group G] [Finite G] [Nontrivial G] [Group.IsSolvable G] :
    ∃ A : Subgroup (G ⧸ (⊥ : Subgroup G)), A.Normal ∧ A ≠ ⊥ ∧ IsMulCommutative A :=
  (Group.isSolvable_iff_nontrivial_quotient_has_abelian_normal G).mp inferInstance ⊥ bot_ne_top

example (G : Type*) [CommGroup G] [Finite G] : Group.IsSolvable G := by
  apply (Group.isSolvable_iff_nontrivial_quotient_has_abelian_normal G).mpr
  intro N _ hn
  have : Nontrivial (G ⧸ N) := QuotientGroup.nontrivial_iff.mpr hn
  exact ⟨⊤, inferInstance, top_ne_bot, inferInstance⟩
