/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.Lifted
public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.KeyIso
public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.KeyWitness

/-!
# The lifted class and invariance under isomorphism
-/

@[expose] public section

namespace HeinekenWitness.Key

open Subgroup hiding commutator

/-- The bottom five-subgroup and the key section can equivalently be picked by witnesses. Their
largest and least properties follow from absence of a normal five-subgroup and eleven-perfectness.
-/
def Model (G : Type) [Group G] : Prop :=
  Finite G ∧ ∃ (S C : Subgroup G) (_hS : S.Normal) (_hC : C.Normal),
    IsPGroup 11 S ∧ IsPGroup 5 (G ⧸ S) ∧ IsPGroup 5 C ∧
    ∃ (D : Subgroup (G ⧸ C)) (_hD : D.Normal), IsPGroup 11 ((G ⧸ C) ⧸ D) ∧ Member D

/-- The lifted membership predicate is invariant under isomorphism. -/
theorem model_iso {G L : Type} [Group G] [Group L] (e : G ≃* L) (h : Model G) : Model L := by
  obtain ⟨hfin, S, C, hS, hC, h₁, h₂, h₃, D, hD, h₄, hK⟩ := h
  have hnS := hS.map e.toMonoidHom e.surjective
  have hnC := hC.map e.toMonoidHom e.surjective
  let u := QuotientGroup.congr C (C.map e.toMonoidHom) e rfl
  have hnD := hD.map u.toMonoidHom u.surjective
  exact ⟨Finite.of_surjective e e.surjective, S.map e.toMonoidHom, C.map e.toMonoidHom, hnS, hnC,
    h₁.map _, h₂.of_equiv (QuotientGroup.congr S _ e rfl), h₃.map _, D.map u.toMonoidHom, hnD,
    h₄.of_equiv (QuotientGroup.congr D _ u rfl), member_iso (u.subgroupMap D) hK⟩

/-- Every member of the lifted class has a normal series with cyclic factors. -/
theorem model_series {G : Type} [Group G] (h : Model G) : Series G := by
  obtain ⟨hfin, S, C, hS, hC, h₁, h₂, h₃, D, hD, h₄, hK⟩ := h
  exact lifted_series S C h₁ h₂ h₃ D h₄ hK

/-- Each key group belongs to the lifted class. -/
theorem model_of_member {G : Type} [Group G] (h : Member G) : Model G := by
  have hq : IsPGroup 5 (G ⧸ R G) := by
    intro x; obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (R G) x
    exact ⟨1, by rw [pow_one, ← map_pow]; exact (QuotientGroup.eq_one_iff _).mpr (h.fifth y)⟩
  let u : (⊤ : Subgroup (G ⧸ (⊥ : Subgroup G))) ≃* G :=
    Subgroup.topEquiv.trans (QuotientGroup.quotientBot (G := G))
  have instSub : Subsingleton ((G ⧸ (⊥ : Subgroup G)) ⧸ (⊤ : Subgroup _)) :=
    QuotientGroup.subsingleton_quotient_top
  exact ⟨h.finite, R G, ⊥, inferInstance, inferInstance, h.derived, hq,
    IsPGroup.of_bot, ⊤, inferInstance,
    IsPGroup.of_subsingleton _ _, member_iso u.symm h⟩

end HeinekenWitness.Key
