/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BinaryBranchShift.SectionIndex

/-!
# Groups commensurable with the binary group

We allow a finite group as a separate case. Each infinite group in the class admits a
common finite-index model with the binary group. For direct products, the two
projections of the root stabilizer together give the needed finite-index embedding into
the direct square.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BinaryBranchShift

open Subgroup MonoidHom

variable {A B C D : Type} [Group A] [Group B] [Group C] [Group D]

/-- An injective homomorphism onto a finite-index subgroup. -/
def Embeds (f : A →* B) : Prop := Function.Injective f ∧ f.range.FiniteIndex

/-- The identity is an injective homomorphism with finite-index range. -/
theorem embeds_id (A : Type) [Group A] : Embeds (MonoidHom.id A) :=
  ⟨Function.injective_id, by rw [MonoidHom.range_eq_top.mpr Function.surjective_id]; infer_instance⟩

/-- The inclusion of a finite-index subgroup is a finite-index embedding. -/
theorem embeds_subtype (H : Subgroup A) [H.FiniteIndex] : Embeds H.subtype :=
  ⟨Subtype.val_injective, by rw [range_subtype]; infer_instance⟩

/-- A composite of finite-index embeddings is a finite-index embedding by
`Subgroup.index_map_of_injective`. -/
theorem Embeds.comp {f : A →* B} {g : B →* C} (hg : Embeds g) (hf : Embeds f) :
    Embeds (g.comp f) := by
  obtain ⟨hi, hj⟩ := hf
  obtain ⟨hk, hl⟩ := hg
  refine ⟨hk.comp hi, finiteIndex_iff.mpr ?_⟩
  rw [range_comp, index_map_of_injective _ hk]
  exact mul_ne_zero index_ne_zero index_ne_zero

/-- The product of two finite-index embeddings is a finite-index embedding by
`Subgroup.index_prod`. -/
theorem Embeds.prod {f : A →* B} {g : C →* D} (hf : Embeds f) (hg : Embeds g) :
    Embeds (f.prodMap g) := by
  obtain ⟨hi, hj⟩ := hf
  obtain ⟨hk, hl⟩ := hg
  exact ⟨hi.prodMap hk, by
    rw [range_prodMap, finiteIndex_iff, index_prod]
    exact mul_ne_zero index_ne_zero index_ne_zero⟩

/-- A finite group or one abstractly commensurable with the binary group.
In the latter case `D` maps injectively onto finite-index subgroups of both. -/
def Model (A : Type) [Group A] : Prop :=
  Finite A ∨ ∃ (D : Type) (_ : Group D) (f : D →* A) (g : D →* Γ), Embeds f ∧ Embeds g

private lemma pullback {f : A →* B} {g : C →* B} (hf : Embeds f) (hg : Embeds g) :
    ∃ (D : Type) (_ : Group D) (u : D →* A) (v : D →* C), Embeds u ∧ Embeds v := by
  let p := MonoidHom.fst A C
  let q := MonoidHom.snd A C
  let S := (f.comp p).eqLocus (g.comp q)
  obtain ⟨hi, hj⟩ := hf
  obtain ⟨hk, hl⟩ := hg
  refine ⟨S, inferInstance, p.comp S.subtype, q.comp S.subtype, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro x y he
    have hx : f x.val.1 = g x.val.2 := x.property
    have hy : f y.val.1 = g y.val.2 := y.property
    exact Subtype.ext (Prod.ext he (hk (hx.symm.trans ((congrArg f he).trans hy))))
  · apply finiteIndex_of_le (H := g.range.comap f)
    rintro x ⟨y, hy⟩
    exact ⟨⟨(x, y), hy.symm⟩, rfl⟩
  · intro x y he
    have hx : f x.val.1 = g x.val.2 := x.property
    have hy : f y.val.1 = g y.val.2 := y.property
    exact Subtype.ext (Prod.ext (hi (hx.trans ((congrArg g he).trans hy.symm))) he)
  · apply finiteIndex_of_le (H := f.range.comap g)
    rintro y ⟨x, hx⟩
    exact ⟨⟨(x, y), hx⟩, rfl⟩

/-- A finite-index embedding preserves and reflects existence of a model. -/
theorem Embeds.model_iff {f : A →* B} (h : Embeds f) : Model A ↔ Model B := by
  constructor
  · rintro (ha | ⟨D, d, u, v, hu, hv⟩)
    · have ht : Finite f.range := Finite.of_surjective _ f.rangeRestrict_surjective
      exact Or.inl ((finite_iff_finite_and_finiteIndex f.range).mpr ⟨ht, h.2⟩)
    · exact Or.inr ⟨D, d, _, v, h.comp hu, hv⟩
  · rintro (hb | ⟨D, d, u, v, hu, hv⟩)
    · exact Or.inl (Finite.of_injective f h.1)
    · obtain ⟨K, k, x, _, hx, hy⟩ := pullback h hu
      exact Or.inr ⟨K, k, x, _, hx, hv.comp hy⟩

/-- The whole binary group serves as its own model. -/
theorem model_binary : Model Γ :=
  Or.inr ⟨Γ, inferInstance, _, _, embeds_id Γ, embeds_id Γ⟩

/-- The direct square admits a common finite-index model with the binary group. -/
theorem model_square : Model (Γ × Γ) :=
  Or.inr ⟨fixers, inferInstance, pair, _, ⟨pair_injective, inferInstance⟩, embeds_subtype _⟩

/-- The class of groups with a model is closed under binary direct products. -/
theorem Model.prod (ha : Model A) (hb : Model B) : Model (A × B) := by
  rcases ha with ha | ⟨D, d, f, g, hf, hg⟩
  · let j := MonoidHom.inr A B
    have hj : Embeds j := by
      refine ⟨fun _ _ h => congrArg Prod.snd h, ?_⟩
      have : ((⊥ : Subgroup A).prod (⊤ : Subgroup B)).FiniteIndex := by
        simp [finiteIndex_iff, Nat.card_pos.ne']
      apply finiteIndex_of_le (H := (⊥ : Subgroup A).prod ⊤)
      · rintro ⟨a, b⟩ ⟨he, _⟩
        exact ⟨b, Prod.ext (show a = 1 from he).symm rfl⟩
    exact hj.model_iff.mp hb
  rcases hb with hb | ⟨E, e, r, s, hr, hs⟩
  · let j := MonoidHom.inl A B
    have hj : Embeds j := by
      refine ⟨fun _ _ h => congrArg Prod.fst h, ?_⟩
      have : ((⊤ : Subgroup A).prod (⊥ : Subgroup B)).FiniteIndex := by
        simp [finiteIndex_iff, Nat.card_pos.ne']
      apply finiteIndex_of_le (H := (⊤ : Subgroup A).prod ⊥)
      · rintro ⟨a, b⟩ ⟨_, he⟩
        exact ⟨a, Prod.ext rfl (show b = 1 from he).symm⟩
    exact hj.model_iff.mp (Or.inr ⟨D, d, f, g, hf, hg⟩)
  exact (hf.prod hr).model_iff.mp ((hg.prod hs).model_iff.mpr model_square)

end MathlibExt.GroupTheory.BinaryBranchShift
