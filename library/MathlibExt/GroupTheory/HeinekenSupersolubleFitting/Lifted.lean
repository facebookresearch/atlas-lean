/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.AllSupersoluble

/-!
# Supersolubility after taking the key section of a finite eleven-by-five group
-/

@[expose] public section

namespace HeinekenWitness.Key

open Subgroup hiding commutator

private theorem cross_trivial {A B : Type*} [Group A] [Group B] (hA : IsPGroup 11 A)
    (hB : IsPGroup 5 B) (f : A →* B) (a : A) : f a = 1 := by
  obtain ⟨i, hi⟩ := hA a
  obtain ⟨j, hj⟩ := hB (f a)
  apply orderOf_eq_one_iff.mp
  exact Nat.eq_one_of_dvd_coprimes (((by decide : Nat.Coprime 11 5).pow_left i).pow_right j)
    (orderOf_dvd_of_pow_eq_one (by rw [← map_pow, hi, map_one])) (orderOf_dvd_of_pow_eq_one hj)

private def factor {G : Type*} [Group G] {K L : Subgroup G} [K.Normal] [L.Normal]
    (h : K ≤ L) : G ⧸ K →* G ⧸ L := QuotientGroup.map K L (MonoidHom.id G) h

private theorem factor_onto {G : Type*} [Group G] {K L : Subgroup G} [K.Normal] [L.Normal]
    (h : K ≤ L) : Function.Surjective (factor h) :=
  QuotientGroup.map_surjective_of_surjective K L (MonoidHom.id G) (QuotientGroup.mk'_surjective L) _

private theorem surj_on_key {A B : Type*} [Group A] [Group B] (f : A →* B)
    (hf : Function.Surjective f) (hB : IsPGroup 5 B) (D : Subgroup A) [hD : D.Normal]
    (hp : IsPGroup 11 (A ⧸ D)) : Function.Surjective (f.comp D.subtype) := by
  have hn' := hD.map f hf
  let π := QuotientGroup.map D (D.map f) f (le_comap_map _ _)
  have h₅ := hB.to_quotient (D.map f)
  have h₁₁ := hp.of_surjective π (QuotientGroup.map_surjective_of_surjective D (D.map f) f
    ((QuotientGroup.mk'_surjective _).comp hf) _)
  apply MonoidHom.range_eq_top.mp
  rw [MonoidHom.range_comp, range_subtype]
  exact top_unique fun y _ => (QuotientGroup.eq_one_iff y).mp
    (cross_trivial h₁₁ h₅ (MonoidHom.id _) (QuotientGroup.mk' _ y))

/-- Only the quotient of prime-power order above the key section is needed here, not its
minimality. Taking the bottom five-subgroup to be the five-core specializes this result to the
lift. -/
theorem lifted_series {G : Type} [Group G] [Finite G] (S C : Subgroup G) [S.Normal] [C.Normal]
    (hS : IsPGroup 11 S) (hq : IsPGroup 5 (G ⧸ S)) (hC : IsPGroup 5 C)
    (D : Subgroup (G ⧸ C)) [D.Normal] (hp : IsPGroup 11 ((G ⧸ C) ⧸ D)) (hk :
      Member D) : Series G := by
  let U := S ⊔ C
  have hU : U.Normal := by dsimp [U]; infer_instance
  let f := factor (show C ≤ U from le_sup_right)
  have h₅ : IsPGroup 5 (G ⧸ U) := hq.of_surjective _ (factor_onto (show S ≤ U from le_sup_left))
  have hf := surj_on_key f (factor_onto _) h₅ D hp
  let φ := f.comp D.subtype
  have hl : R (G ⧸ U) = ⊥ := by
    change _root_.commutator (G ⧸ U) = ⊥
    rw [← map_commutator_of_surjective hf]
    apply (Subgroup.map_eq_bot_iff _).mpr
    intro d hd
    exact cross_trivial hk.derived h₅ (φ.comp (R D).subtype) ⟨d, hd⟩
  apply series_of_splitAction
  refine ⟨S, C, inferInstance, hS, hq, commutator_eq_bot_iff_le_centralizer.mp
    (commutator_eq_bot_of_disjoint (hC.disjoint_of_coprime hS (by decide))), ?_, ?_⟩
  · have he := map_commutator_of_surjective (QuotientGroup.mk'_surjective U)
    change (R G).map (QuotientGroup.mk' U) = R (G ⧸ U) at he
    rw [hl, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at he
    exact he
  · intro x
    have he := fifth_image φ hf hk.fifth ((QuotientGroup.mk' U) x)
    rw [hl, mem_bot, ← map_pow] at he
    exact (QuotientGroup.eq_one_iff _).mp he

end HeinekenWitness.Key
