/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.ClosureBridge

/-!
# Lifting the normal-product closure from the key section
-/

@[expose] public section

namespace HeinekenWitness.Key

open Subgroup hiding commutator

private theorem free_restrict {G : Type} [Group G] (N : Subgroup (noCore G)) [N.Normal]
    (C : Subgroup N) (hC : C.Normal) (hp : IsPGroup 5 C) : C = ⊥ := by
  have hc := core_quotient_free 5 (core 5 (noCore G)) (core_isP _)
  have hz := core_restrict 5 N
  rw [hc] at hz
  apply eq_bot_iff.mpr
  refine (le_core hp).trans (hz.symm.trans_le ?_)
  rw [MonoidHom.comap_bot, MonoidHom.ker_eq_bot _ N.subtype_injective]

/-- Key-section closure under five-core-free normal products gives normal-product closure of the
lifted class for finite groups. -/
theorem model_normal_product (two : KeyTwo) {G : Type} [Group G] [Finite G] (A B : Subgroup G)
    [hnA : A.Normal] [hnB : B.Normal] (ht : A ⊔ B = ⊤) (ha : Model A) (hb : Model B) : Model G := by
  obtain ⟨ta, ka⟩ := model_iff.mp ha
  obtain ⟨tb, kb⟩ := model_iff.mp hb
  have tower := tower_normal_product A B ht ta tb
  let q := QuotientGroup.mk' (core 5 G)
  let X := A.map q
  let Y := B.map q
  have hx := hnA.map q (QuotientGroup.mk'_surjective _)
  have hy := hnB.map q (QuotientGroup.mk'_surjective _)
  have towerU := tower_image tower q (QuotientGroup.mk'_surjective _)
  let J := (res X).map X.subtype
  let K := (res Y).map Y.subtype
  let D := J ⊔ K
  have hnJ : J.Normal := inferInstance
  have hnK : K.Normal := inferInstance
  have hnD : D.Normal := inferInstance
  have htU : X ⊔ Y = ⊤ := by
    change A.map q ⊔ B.map q = ⊤
    rw [← Subgroup.map_sup, ht, map_top_of_surjective _ (QuotientGroup.mk'_surjective _)]
  have hqD := product_quotient X Y D htU (res_quot (tower_sub towerU X))
    (res_quot (tower_sub towerU Y))
    le_sup_left le_sup_right
  have hcut : D = cut G := (sup_le (res_functor _) (res_functor _)).antisymm (res_le hqD)
  have hJ := member_iso ((equivRes (normalImageEquiv A)).trans
    ((res X).equivMapOfInjective X.subtype X.subtype_injective)) ka
  have hK := member_iso ((equivRes (normalImageEquiv B)).trans
    ((res Y).equivMapOfInjective Y.subtype Y.subtype_injective)) kb
  have hD := two D (J.subgroupOf D) (K.subgroupOf D) inferInstance inferInstance
    (codisjoint_iff.mp (codisjoint_subgroupOf_sup J K))
    (member_iso (subgroupOfEquivOfLe (show J ≤ D from le_sup_left)).symm hJ)
    (member_iso (subgroupOfEquivOfLe (show K ≤ D from le_sup_right)).symm hK) (free_restrict D)
  exact model_iff.mpr ⟨tower, member_iso (MulEquiv.subgroupCongr hcut) hD⟩

end HeinekenWitness.Key
