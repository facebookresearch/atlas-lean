/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.CentralCoprime
public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.MixedKey
public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.KeyNormalProducts

/-!
# Normal products admitting individually Sylow-stable full preimages
-/

@[expose] public section

namespace HeinekenWitness.Key

open Subgroup hiding commutator
variable {G : Type*} [Group G]
private instance prime5 : Fact (Nat.Prime 5) := ⟨by decide⟩

private theorem kills_derived (A : Subgroup G) [A.Normal] (a : Member A) (Q : Sylow 5 G)
    (blocks : StableFull (innerCenter ((R A).map A.subtype)) Q.toSubgroup ((R A).map A.subtype)) :
    ⁅(R Q).map Q.toSubgroup.subtype, (R A).map A.subtype⁆ = ⊥ := by
  let D := (R A).map A.subtype
  have hn : (innerCenter D).Normal := by unfold innerCenter; infer_instance
  have hz := map_mono (f := A.subtype) (derived_center_le_second a)
  change (innerCenter (R A)).map A.subtype ≤ ⁅R A, R A⁆.map A.subtype at hz
  rw [map_inside _ A.subtype_injective, Subgroup.map_commutator] at hz
  exact central_coprime (a.derived.map _) (Q.isPGroup.to_le (map_subtype_le _)) hz
    (comm_of_stable Q.isPGroup blocks)

/-- The equality of derived groups follows from individually stable lifted full preimages on
both sides. This does not assume an abelian Sylow subgroup of the ambient product. -/
theorem derived_of_stable [Finite G] (A B : Subgroup G) [A.Normal] [B.Normal] (a : Member A)
    (b : Member B) (ht : A ⊔ B = ⊤) (free : ∀ K : Subgroup G, K.Normal → IsPGroup 5 K → K = ⊥)
    (Q : Sylow 5 G) (sa : StableFull (innerCenter ((R A).map A.subtype)) Q.toSubgroup
      ((R A).map A.subtype))
    (sb : StableFull (innerCenter ((R B).map B.subtype)) Q.toSubgroup ((R B).map B.subtype)) :
    ⁅Q.toSubgroup, Q.toSubgroup⁆ = ⊥ ∧ R G = derivedJoin A B := by
  let Y := derivedJoin A B
  let L := (R Q).map Q.toSubgroup.subtype
  have hn : Y.Normal := by unfold Y derivedJoin; infer_instance
  obtain ⟨n, hnq⟩ := (quotient_join_five a b ht).exists_card_eq
  have hind : Y.index = 5 ^ n := Y.index_eq_card.trans hnq
  have htQ : Y ⊔ Q.toSubgroup = ⊤ := index_eq_one.mp <| Nat.eq_one_of_dvd_coprimes
    (((by decide : Nat.Prime 5).coprime_pow_of_not_dvd Q.not_dvd_index).symm :
      Nat.Coprime (5 ^ n) Q.index)
    (hind ▸ index_dvd_of_le (show Y ≤ Y ⊔ Q.toSubgroup from le_sup_left))
      (index_dvd_of_le le_sup_right)
  have hL : L = ⁅Q.toSubgroup, Q.toSubgroup⁆ := map_subtype_commutator _
  have hln : L.Normal := by
    apply normalizer_eq_top_iff.mp
    apply top_unique
    rw [← htQ]
    refine sup_le ?_ (hL.symm ▸ normalizer_commutator_ge_right _ _)
    apply sup_le
    · exact (commutator_eq_bot_iff_le_centralizer.mp ((commutator_comm _ L).trans
        (kills_derived A a Q sa))).trans (centralizer_le_normalizer _)
    · exact (commutator_eq_bot_iff_le_centralizer.mp ((commutator_comm _ L).trans
        (kills_derived B b Q sb))).trans (centralizer_le_normalizer _)
  have hb := free L hln (Q.isPGroup.to_le (map_subtype_le _))
  refine ⟨hL.symm.trans hb, le_antisymm ?_ (sup_le ?_ ?_)⟩
  · let q := QuotientGroup.mk' Y
    have hq : Q.toSubgroup.map q = ⊤ := by
      have hh := congrArg (Subgroup.map q) htQ
      rwa [Subgroup.map_sup, QuotientGroup.map_mk'_self, bot_sup_eq,
        map_top_of_surjective _ (QuotientGroup.mk'_surjective _)] at hh
    have hh : (_root_.commutator G).map q = ⊥ := by
      rw [map_commutator_of_surjective (QuotientGroup.mk'_surjective _),
        commutator_def, ← hq, ← Subgroup.map_commutator,
        hL.symm.trans hb, Subgroup.map_bot]
    exact ((Subgroup.map_eq_bot_iff _).mp hh).trans (QuotientGroup.ker_mk' Y).le
  · exact (map_subtype_commutator A).le.trans (commutator_mono le_top le_top)
  · exact (map_subtype_commutator B).le.trans (commutator_mono le_top le_top)

end HeinekenWitness.Key
