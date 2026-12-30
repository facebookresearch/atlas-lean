/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.ExcludeFiveCycles
public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.KeyNormalProducts

/-!
# Intersections with both normal factors generate the ambient Sylow five-subgroup
-/

@[expose] public section

namespace HeinekenWitness.Orbit

open Key Select Remak
open Subgroup hiding commutator
variable {G : Type*} [Group G]
private instance prime5 : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- An element of a key subgroup lying in an ambient Sylow five-subgroup has fifth power one. -/
theorem fifth_inter {A : Subgroup G} (ha : Member A) (S : Sylow 5 G) (g : A) (hg :
    g.val ∈ S) : g ^ 5 = 1 := by
  have hdis := (ha.derived.map A.subtype).disjoint_of_coprime S.isPGroup (by decide)
  exact Subtype.ext (mem_bot.mp (hdis.le_bot ⟨⟨g ^ 5, ha.fifth _, rfl⟩, S.toSubgroup.pow_mem hg 5⟩))

/-- Modulo a normal eleven-subgroup, a surjectively projecting Sylow five-subgroup meets a normal
subgroup in a subgroup with the same image as that normal subgroup. -/
theorem slice_image {Y A : Subgroup G} [Y.Normal] [A.Normal] (hy : IsPGroup 11 Y)
    (S : Sylow 5 G) (hs : S.toSubgroup.map (QuotientGroup.mk' Y) = ⊤) :
    (S.toSubgroup ⊓ A).map (QuotientGroup.mk' Y) = A.map (QuotientGroup.mk' Y) := by
  let p := QuotientGroup.mk' Y
  let f := QuotientGroup.mk' A
  have hdis := (S.isPGroup.map f).disjoint_of_coprime (hy.map f) (by decide)
  refine le_antisymm (map_mono inf_le_right) ?_
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨q, hq, he⟩ := (show p a ∈ S.toSubgroup.map p from hs.symm ▸ mem_top _)
  have hm : a⁻¹ * q ∈ Y := (QuotientGroup.eq_one_iff _).mp (by change p _ = 1; rw [map_mul,
    map_inv, he, inv_mul_cancel])
  have haf : f a = 1 := (QuotientGroup.eq_one_iff _).mpr ha
  have hf : f q ∈ Y.map f := ⟨_, hm, by rw [map_mul, map_inv, haf, inv_one, one_mul]⟩
  exact ⟨q, ⟨hq, (QuotientGroup.eq_one_iff _).mp (mem_bot.mp (hdis.le_bot ⟨⟨q, hq, rfl⟩, hf⟩))⟩, he⟩

/-- For a product of two normal key subgroups, their intersections with an ambient Sylow
five-subgroup generate that Sylow subgroup. -/
theorem sylow_inter_join [Finite G] (A B : Subgroup G) [A.Normal] [B.Normal] (ha :
    Member A) (hb : Member B)
    (ht : A ⊔ B = ⊤) (S : Sylow 5 G) : (S.toSubgroup ⊓ A) ⊔ (S.toSubgroup ⊓ B) = S.toSubgroup := by
  let Y := derivedJoin A B
  have normalY : Y.Normal := by unfold Y derivedJoin; infer_instance
  have hy : IsPGroup 11 Y := (ha.derived.map A.subtype).to_sup_of_normal_right
    (hb.derived.map B.subtype)
  have hh := quotient_join_five ha hb ht
  let p := QuotientGroup.mk' Y
  let T := S.mapSurjective (QuotientGroup.mk'_surjective Y)
  have hs : S.toSubgroup.map p = ⊤ :=
    (T.maximal_isPGroup.eq_of_ge (hh.of_equiv Subgroup.topEquiv.symm) le_top).symm
  let K := (S.toSubgroup ⊓ A) ⊔ (S.toSubgroup ⊓ B)
  have hK : K ≤ S.toSubgroup := sup_le inf_le_left inf_le_left
  have him : K.map p = ⊤ := by
    rw [Subgroup.map_sup, slice_image hy S hs, slice_image hy S hs, ← Subgroup.map_sup,
      ht, map_top_of_surjective _ (QuotientGroup.mk'_surjective _)]
  have hd := S.isPGroup.disjoint_of_coprime hy (by decide)
  refine hK.antisymm (fun q hq => ?_)
  obtain ⟨k, hk, he⟩ := (show p q ∈ K.map p from him.symm ▸ mem_top _)
  have hker : k⁻¹ * q ∈ Y := (QuotientGroup.eq_one_iff _).mp (by change p _ = 1; rw [map_mul,
    map_inv, he, inv_mul_cancel])
  exact (inv_mul_eq_one.mp (mem_bot.mp (hd.le_bot ⟨S.toSubgroup.mul_mem
    (S.toSubgroup.inv_mem (hK hk)) hq, hker⟩))) ▸ hk

end HeinekenWitness.Orbit
