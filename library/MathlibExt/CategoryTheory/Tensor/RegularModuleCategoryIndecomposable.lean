/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import MathlibExt.CategoryTheory.Tensor.SemisimpleModuleCategory
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.CategoryTheory.Simple

/-! # Indecomposability of the regular module category

We prove that a fusion category `C` over an algebraically closed field `F`, viewed as a left
module category over itself under the tensor product, is indecomposable in the sense of
`MetaMathlibExt.FusionModule.IsIndecomposable`.
-/

namespace WantedExt.Physics

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory MetaMathlibExt
open scoped MonoidalLeftAction

private lemma isZero_of_id_eq_zero' {A : Type*} [Category* A] [HasZeroMorphisms A]
    {X : A} (h : 𝟙 X = 0) : IsZero X :=
  (IsZero.iff_id_eq_zero X).mpr h

private lemma isZero_map_of_additive {A B : Type*} [Category* A] [Category* B]
    [Preadditive A] [Preadditive B] (G : A ⥤ B) [G.Additive] {X : A} (hX : IsZero X) :
    IsZero (G.obj X) := by
  rw [IsZero.iff_id_eq_zero] at hX ⊢
  rw [← G.map_id, hX, G.map_zero]

/-- **The regular module category is indecomposable.** A fusion category `C` over an
algebraically closed field `F`, acting on itself by the tensor product, is nonzero and is not
equivalent by an additive `F`-linear module functor to a product of two nonzero finite
semisimple `C`-module categories. The hypothesis `_hF` retains the page's algebraically
closed setting; the statement's types and predicate do not require it.

Source: V. Ostrik, *Module categories, weak Hopf algebras and modular invariants*, §2.3,
example (i) and Definition 7, <https://doi.org/10.1007/s00031-003-0515-6>, for the regular action
and the direct-sum criterion. The indecomposability proof via simplicity of the monoidal unit
and the idempotent projection in `M₁ × M₂` is derived here. -/
public theorem regularModuleCategory_indecomposable (F : Type*) [Field F]
    [_hF : IsAlgClosed F] (C : Type*) [Category* C] [Fusion F C] :
    FusionModule.IsIndecomposable F C C := by
  let := Fusion.simple_monoidal_unit (k := F) (C := C)
  refine ⟨⟨𝟙_ C, Simple.not_isZero (𝟙_ C)⟩, ?_⟩
  rintro ⟨M₁, M₂, _, _, _, _, _, _, _, _,
    hSS₁, hSS₂, ⟨m₁, hm₁⟩, ⟨m₂, hm₂⟩, E, ⟨mf⟩⟩
  let := FusionModule.prodPreadditive M₁ M₂
  let := FusionModule.prodLinear F M₁ M₂
  let := FusionModule.prodLeftAction (C := C) (M := M₁) (N := M₂)
  let := mf.leftLinear
  let u : M₁ × M₂ := E.functor.obj (𝟙_ C)
  let p₁ : u ⟶ u := (𝟙 u.1, (0 : u.2 ⟶ u.2))
  let f : 𝟙_ C ⟶ 𝟙_ C := E.functor.preimage p₁
  have hfp : E.functor.map f = p₁ := E.functor.map_preimage p₁
  have hsplit : IsZero u.1 ∨ IsZero u.2 := by
    by_cases hf0 : f = 0
    · left
      have hp0 : p₁ = 0 := by rw [← hfp, hf0, E.functor.map_zero]
      exact isZero_of_id_eq_zero' (congrArg Prod.fst hp0)
    · right
      have : IsIso f := isIso_of_hom_simple hf0
      have : IsIso p₁ := hfp ▸ inferInstance
      have hinv : (0 : u.2 ⟶ u.2) ≫ (inv p₁).2 = 𝟙 u.2 :=
        congrArg Prod.snd (IsIso.hom_inv_id p₁)
      rw [zero_comp] at hinv
      exact isZero_of_id_eq_zero' hinv.symm
  let x : C := E.inverse.obj (m₁, m₂)
  have hact : E.functor.obj x ≅ x ⊙ₗ u :=
    (E.functor.mapIso (ρ_ x).symm) ≪≫
      (Functor.LeftLinear.μₗIso E.functor x (𝟙_ C)).symm
  have hcou : E.functor.obj x ≅ (m₁, m₂) := E.counitIso.app (m₁, m₂)
  rcases hsplit with hu₁ | hu₂
  · have hm₁_iso : m₁ ≅ x ⊙ₗ u.1 :=
      ((CategoryTheory.Prod.fst M₁ M₂).mapIso hcou).symm ≪≫
        (CategoryTheory.Prod.fst M₁ M₂).mapIso hact
    have : (MonoidalLeftAction.actionLeft M₁ x).Additive := (hSS₁.2.2.2.1 x).1
    have hz : IsZero (x ⊙ₗ u.1) :=
      isZero_map_of_additive (MonoidalLeftAction.actionLeft M₁ x) hu₁
    exact hm₁ (hz.of_iso hm₁_iso)
  · have hm₂_iso : m₂ ≅ x ⊙ₗ u.2 :=
      ((CategoryTheory.Prod.snd M₁ M₂).mapIso hcou).symm ≪≫
        (CategoryTheory.Prod.snd M₁ M₂).mapIso hact
    have : (MonoidalLeftAction.actionLeft M₂ x).Additive := (hSS₂.2.2.2.1 x).1
    have hz : IsZero (x ⊙ₗ u.2) :=
      isZero_map_of_additive (MonoidalLeftAction.actionLeft M₂ x) hu₂
    exact hm₂ (hz.of_iso hm₂_iso)

end WantedExt.Physics
