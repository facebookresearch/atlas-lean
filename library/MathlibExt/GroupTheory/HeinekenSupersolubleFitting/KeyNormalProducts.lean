/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.KeySection
public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.Lifted

/-!
# The derived group and factor conditions for a normal product
-/

@[expose] public section

namespace HeinekenWitness.Key

open Subgroup hiding commutator

variable {G : Type*} [Group G]

/-- The join of the two derived subgroups in their ambient group. -/
def derivedJoin (A B : Subgroup G) : Subgroup G := (R A).map A.subtype ⊔ (R B).map B.subtype

private theorem sub_map_le (A : Subgroup G) : (R A).map A.subtype ≤ R G := by
  rw [R, map_subtype_commutator]; exact commutator_mono le_top le_top

private theorem product_fifth {A B : Subgroup G} (ha : Member A) (hb : Member B) (ht : A ⊔ B = ⊤)
    (x : G) : x ^ 5 ∈ R G := by
  let q : G →* Group.Abelianization G := Group.Abelianization.of
  let f := (powMonoidHom (α := Group.Abelianization G) 5).comp q
  have hl (S : Subgroup G) (h : Member S) : S ≤ f.ker := by
    intro y hy
    change q y ^ 5 = 1
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr ((sub_map_le S) ⟨(⟨y, hy⟩ : S) ^ 5, h.fifth _, rfl⟩)
  have hker : ⊤ ≤ f.ker := ht ▸ sup_le (hl A ha) (hl B hb)
  apply (QuotientGroup.eq_one_iff _).mp
  change q (x ^ 5) = 1
  rw [map_pow]; exact hker (mem_top x)

private theorem image_five {A : Subgroup G} (ha : Member A) {Y : Subgroup G} [Y.Normal]
    (hY : (R A).map A.subtype ≤ Y) : IsPGroup 5 (A.map (QuotientGroup.mk' Y)) := by
  rintro ⟨_, x, hx, rfl⟩
  refine ⟨1, Subtype.ext ?_⟩
  change (QuotientGroup.mk' Y x) ^ (5 ^ 1) = 1
  rw [pow_one, ← map_pow]
  exact (QuotientGroup.eq_one_iff _).mpr (hY ⟨(⟨x, hx⟩ : A) ^ 5, ha.fifth _, rfl⟩)

/-- If key subgroups generate the ambient group, the second is normal, and the join of their
derived groups is normal, the quotient by that join is a five-group. -/
theorem quotient_join_five {A B : Subgroup G} [hB : B.Normal]
    (ha : Member A) (hb : Member B) (ht : A ⊔ B = ⊤) [hN : (derivedJoin A B).Normal] :
    IsPGroup 5 (G ⧸ derivedJoin A B) := by
  let f := QuotientGroup.mk' (derivedJoin A B)
  have hn := hB.map f (QuotientGroup.mk'_surjective _)
  have hq := (image_five ha (Y := derivedJoin A B) le_sup_left).to_sup_of_normal_right
    (image_five hb (Y := derivedJoin A B) le_sup_right)
  have htop : A.map f ⊔ B.map f = ⊤ := by
    rw [← Subgroup.map_sup, ht, Subgroup.map_top,
      MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective _)]
  change IsPGroup 5 (A.map f ⊔ B.map f : Subgroup _) at hq
  rw [htop] at hq
  exact hq.of_equiv Subgroup.topEquiv

/-- For a five-core-free product of two normal key groups, it suffices, and is necessary,
that the derived group be the product of the two derived groups and have the specified factor
decomposition. -/
theorem normal_product_criterion [Finite G] (A B : Subgroup G) [A.Normal] [B.Normal]
    (ha : Member A) (hb : Member B) (ht : A ⊔ B = ⊤)
    (hc : ∀ K : Subgroup G, K.Normal → IsPGroup 5 K → K = ⊥) :
    Member G ↔ R G = derivedJoin A B ∧ Factors G (R G) (J G) := by
  let Y := derivedJoin A B
  have hn : Y.Normal := by unfold Y derivedJoin; infer_instance
  have hy : Y ≤ R G := sup_le (sub_map_le A) (sub_map_le B)
  constructor
  · intro h
    refine ⟨le_antisymm ?_ hy, h.factors⟩
    intro x hx
    apply (QuotientGroup.eq_one_iff _).mp
    have hq := quotient_join_five ha hb ht
    obtain ⟨i, hi⟩ := h.derived ⟨x, hx⟩
    obtain ⟨j, hj⟩ := hq (QuotientGroup.mk' Y x)
    have hpow : QuotientGroup.mk' Y x ^ (11 ^ i) = 1 := by
      rw [← map_pow, show x ^ (11 ^ i) = 1 from congrArg (fun v : R G => (v : G)) hi, map_one]
    exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
      (((by decide : Nat.Coprime 11 5).pow_left i).pow_right j) (orderOf_dvd_of_pow_eq_one hpow)
      (orderOf_dvd_of_pow_eq_one hj))
  · rintro ⟨he, hf⟩
    have h₅ := product_fifth ha hb ht
    refine ⟨inferInstance, perfect_of_fifth h₅, hc, ?_, h₅, hf⟩
    rw [he]
    exact (ha.derived.map A.subtype).to_sup_of_normal_right (hb.derived.map B.subtype)

end HeinekenWitness.Key
