/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Functor.Derived.RightDerivedComposition

/-!
# Naturality of the right-derived composition comparison

Two coefficient transformations induce a transformation of their composite through
the composition charts. The right-derived transformation commutes with
the composition comparisons and with the transformations of the two derived
factors. All maps are constructed by the derived universal properties.

This statement applies to arbitrary categories and localization functors.
Naturality uses the derived universal properties; the later invertibility criteria
also use preservation of K-injective models.
-/

@[expose] public noncomputable section

namespace CategoryTheory.Functor

variable {C₁ C₂ C₃ D₁ D₂ D₃ : Type*}
  [Category* C₁] [Category* C₂] [Category* C₃]
  [Category* D₁] [Category* D₂] [Category* D₃]
  {F₁₂ F₁₂' : C₁ ⥤ C₂} {F₂₃ F₂₃' : C₂ ⥤ C₃} {F₁₃ F₁₃' : C₁ ⥤ C₃}
  (e : F₁₂ ⋙ F₂₃ ≅ F₁₃) (e' : F₁₂' ⋙ F₂₃' ≅ F₁₃')
  (L₁ : C₁ ⥤ D₁) (L₂ : C₂ ⥤ D₂) (L₃ : C₃ ⥤ D₃)
  (W₁ : MorphismProperty C₁) (W₂ : MorphismProperty C₂)
  [L₁.IsLocalization W₁] [L₂.IsLocalization W₂]
  {RF₁₂ RF₁₂' : D₁ ⥤ D₂} {RF₂₃ RF₂₃' : D₂ ⥤ D₃} {RF₁₃ RF₁₃' : D₁ ⥤ D₃}
  (α₁₂ : F₁₂ ⋙ L₂ ⟶ L₁ ⋙ RF₁₂) (α₁₂' : F₁₂' ⋙ L₂ ⟶ L₁ ⋙ RF₁₂')
  (α₂₃ : F₂₃ ⋙ L₃ ⟶ L₂ ⋙ RF₂₃) (α₂₃' : F₂₃' ⋙ L₃ ⟶ L₂ ⋙ RF₂₃')
  (α₁₃ : F₁₃ ⋙ L₃ ⟶ L₁ ⋙ RF₁₃) (α₁₃' : F₁₃' ⋙ L₃ ⟶ L₁ ⋙ RF₁₃')
  [RF₁₂.IsRightDerivedFunctor α₁₂ W₁] [RF₁₂'.IsRightDerivedFunctor α₁₂' W₁]
  [RF₂₃.IsRightDerivedFunctor α₂₃ W₂] [RF₂₃'.IsRightDerivedFunctor α₂₃' W₂]
  [RF₁₃.IsRightDerivedFunctor α₁₃ W₁] [RF₁₃'.IsRightDerivedFunctor α₁₃' W₁]

/-- Coefficient transformations commute with the canonical right-derived composition map.

The composite transformation is obtained from `η₁₂`, `η₂₃` and the two
composition charts. Its derived map followed by the new comparison equals the old
comparison followed by the two derived coefficient maps.
-/
theorem natTransOfIsRightDerivedFunctorComp_naturality
    (η₁₂ : F₁₂ ⟶ F₁₂') (η₂₃ : F₂₃ ⟶ F₂₃') :
    let μ := e.inv ≫ whiskerRight η₁₂ F₂₃ ≫ whiskerLeft F₁₂' η₂₃ ≫ e'.hom
    let δ₁₂ := rightDerivedNatTrans RF₁₂ RF₁₂' α₁₂ α₁₂' W₁ (whiskerRight η₁₂ L₂)
    let δ₂₃ := rightDerivedNatTrans RF₂₃ RF₂₃' α₂₃ α₂₃' W₂ (whiskerRight η₂₃ L₃)
    let δ₁₃ := rightDerivedNatTrans RF₁₃ RF₁₃' α₁₃ α₁₃' W₁ (whiskerRight μ L₃)
    let τ := natTransOfIsRightDerivedFunctorComp e L₁ L₂ L₃ W₁ α₁₂ α₂₃ α₁₃
    let τ' := natTransOfIsRightDerivedFunctorComp e' L₁ L₂ L₃ W₁ α₁₂' α₂₃' α₁₃'
    δ₁₃ ≫ τ' = τ ≫ whiskerRight δ₁₂ RF₂₃ ≫ whiskerLeft RF₁₂' δ₂₃ := by
  let μ := e.inv ≫ whiskerRight η₁₂ F₂₃ ≫ whiskerLeft F₁₂' η₂₃ ≫ e'.hom
  let δ₁₂ := rightDerivedNatTrans RF₁₂ RF₁₂' α₁₂ α₁₂' W₁ (whiskerRight η₁₂ L₂)
  let δ₂₃ := rightDerivedNatTrans RF₂₃ RF₂₃' α₂₃ α₂₃' W₂ (whiskerRight η₂₃ L₃)
  let δ₁₃ := rightDerivedNatTrans RF₁₃ RF₁₃' α₁₃ α₁₃' W₁ (whiskerRight μ L₃)
  let τ := natTransOfIsRightDerivedFunctorComp e L₁ L₂ L₃ W₁ α₁₂ α₂₃ α₁₃
  let τ' := natTransOfIsRightDerivedFunctorComp e' L₁ L₂ L₃ W₁ α₁₂' α₂₃' α₁₃'
  change δ₁₃ ≫ τ' = τ ≫ whiskerRight δ₁₂ RF₂₃ ≫ whiskerLeft RF₁₂' δ₂₃
  apply RF₁₃.rightDerived_ext α₁₃ W₁
  ext X
  have hμ : L₃.map (μ.app X) ≫ L₃.map (e'.inv.app X) =
      L₃.map (e.inv.app X ≫ F₂₃.map (η₁₂.app X) ≫ η₂₃.app (F₁₂'.obj X)) := by
    rw [← L₃.map_comp]
    congr 1 <;> simp only [μ, NatTrans.comp_app, whiskerRight_app, whiskerLeft_app,
      Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
  have hμ' := congrArg
    (fun f => f ≫ α₂₃'.app (F₁₂'.obj X) ≫ RF₂₃'.map (α₁₂'.app X)) hμ
  dsimp only [δ₁₃, τ, τ', NatTrans.comp_app, whiskerLeft_app, whiskerRight_app]
  simp only [Category.assoc, rightDerivedNatTrans_app_assoc,
    comp_natTransOfIsRightDerivedFunctorComp_app_assoc]
  rw [show L₃.map (μ.app X) ≫ L₃.map (e'.inv.app X) ≫
      α₂₃'.app (F₁₂'.obj X) ≫ RF₂₃'.map (α₁₂'.app X) =
        L₃.map (e.inv.app X ≫ F₂₃.map (η₁₂.app X) ≫ η₂₃.app (F₁₂'.obj X)) ≫
          α₂₃'.app (F₁₂'.obj X) ≫ RF₂₃'.map (α₁₂'.app X) by
        simpa only [Category.assoc] using hμ']
  simp only [Functor.map_comp, Category.assoc]
  rw [← rightDerivedNatTrans_app_assoc RF₂₃ RF₂₃' α₂₃ α₂₃' W₂
    (whiskerRight η₂₃ L₃)]
  rw [α₂₃.naturality_assoc (η₁₂.app X)]
  dsimp only [Functor.comp_map]
  rw [← δ₂₃.naturality (α₁₂'.app X), ← RF₂₃.map_comp_assoc,
    ← rightDerivedNatTrans_app RF₁₂ RF₁₂' α₁₂ α₁₂' W₁ (whiskerRight η₁₂ L₂),
    RF₂₃.map_comp] <;> simp only [Category.assoc]

end CategoryTheory.Functor
