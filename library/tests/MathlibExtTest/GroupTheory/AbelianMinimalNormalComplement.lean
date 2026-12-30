/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.AbelianMinimalNormalComplement

/-!
# Tests for the complement criterion

The Frattini obstruction, the index of a maximal subgroup missing the given subgroup,
and the case where the minimal normal subgroup is the whole group.
-/

open MathlibExt.GroupTheory.CentralizerDimensionSocleQuotientKourovka19Problem101Wanted
open Subgroup

section

variable {G : Type} [Group G] [Finite G] {A : Subgroup G} [IsMulCommutative A]

example (hA : IsMinimalNormal A) (hΦ : A ≤ frattini G) (M : Subgroup G) :
    ¬ A.IsComplement' M := fun h =>
  (abelian_minimal_normal_complement_criterion hA).1.mp ⟨M, h⟩ hΦ

example (hA : IsMinimalNormal A) (hΦ : ¬ A ≤ frattini G) :
    ∃ M : Subgroup G, A ⊓ M = ⊥ ∧ A ⊔ M = ⊤ := by
  obtain ⟨M, hM⟩ := (abelian_minimal_normal_complement_criterion hA).1.mpr hΦ
  exact ⟨M, hM.isCompl.inf_eq_bot, hM.sup_eq_top⟩

example (hA : IsMinimalNormal A) (M : Subgroup G) (hM : IsCoatom M) (hmiss : ¬ A ≤ M) :
    M.index = Nat.card A :=
  ((abelian_minimal_normal_complement_criterion hA).2 M hM hmiss).index_eq_card

end

example {G : Type} [CommGroup G] [Finite G] (hp : (Nat.card G).Prime) :
    (⊤ : Subgroup G).IsComplement' ⊥ := by
  have hbot : IsCoatom (⊥ : Subgroup G) := isCoatom_of_index_prime (by rwa [index_bot])
  have : IsSimpleOrder (Subgroup G) := isSimpleOrder_iff_isCoatom_bot.mpr hbot
  have htop : IsMinimalNormal (⊤ : Subgroup G) :=
    ⟨inferInstance, Ne.symm hbot.1, fun N _ _ => IsSimpleOrder.eq_bot_or_eq_top N⟩
  exact (abelian_minimal_normal_complement_criterion htop).2 ⊥ hbot
    (fun h => hbot.1 (top_le_iff.mp h))
