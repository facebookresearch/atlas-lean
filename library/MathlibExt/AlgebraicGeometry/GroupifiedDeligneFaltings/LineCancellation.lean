/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GroupifiedDeligneFaltings.FractionLines

/-!
# Cancellation of an invertible factor in the sheafified tensor

For an invertible module sheaf on a scheme, tensoring with that sheaf on the right is fully
faithful for both the monoidal tensor product and the sheafified presheaf tensor product.
-/

@[expose] public section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open CoherentCurveLinearSeries AlgebraicLineBundleFamilies LineBundleTaskContracts
open NativeTensorComparisons Scheme.Modules

universe u

namespace FractionDescent
noncomputable section

variable {X : Scheme.{u}}

/-- Contract a pair of inverse tensor factors on the right, naturally in the remaining object. -/
def cancelStd {C : Type*} [Category* C] [MonoidalCategory C] {B T : C}
    (e : B ⊗ T ≅ 𝟙_ C) : (tensoringRight C).obj B ⋙ (tensoringRight C).obj T ≅ 𝟭 C :=
  NatIso.ofComponents (fun A ↦ (α_ A B T) ≪≫ whiskerLeftIso A e ≪≫ (ρ_ A)) (by
    intro A A' f
    change ((f ▷ B) ▷ T) ≫ (α_ A' B T).hom ≫ (A' ◁ e.hom) ≫ (ρ_ A').hom =
      ((α_ A B T).hom ≫ (A ◁ e.hom) ≫ (ρ_ A).hom) ≫ f
    simp only [Category.assoc, associator_naturality_left_assoc, ← rightUnitor_naturality,
      whisker_exchange_assoc])

/-- Tensoring on the right with a line bundle is fully faithful. -/
def fullTensor {B : X.Modules} (b : IsLineBundle B) : ((tensoringRight X.Modules).obj
    B).FullyFaithful :=
  let T := quotientModule B (structureModule X)
  let _ev : IsIso (evaluation B (structureModule X)) := evaluation_isIso b
    (DeligneFaltingsCategories.DivisorObject.structureLine X)
  let ev : SchemeModulesTensor.moduleTensor X B T ≅ structureModule X :=
    @asIso X.Modules _ _ _ (evaluation B (structureModule X)) _ev
  let e : B ⊗ T ≅ 𝟙_ X.Modules := (moduleTensorIso B T).symm ≪≫ ev
  let E := CategoryTheory.Equivalence.mk _ _ (cancelStd e).symm (cancelStd ((β_ T B) ≪≫ e))
  E.fullyFaithfulFunctor

/-- Tensor on the right, in the sheafified presheaf tensor convention of the chart. -/
def rightTensor (B : X.Modules) : X.Modules ⥤ X.Modules where
  obj M := moduleTensor X M B
  map f := tensorMap f (𝟙 B)
  map_id M := tensorMap_id X M B
  map_comp f g := by rw [← tensorMap_comp, Category.id_comp]

private lemma delta_square {C E : Type*} [Category* C] [Category* E]
    [MonoidalCategory C] [MonoidalCategory E] (F : C ⥤ E) [F.Monoidal]
    {A B A' B' : C} {L M L' M' : E} (p : A ⟶ A') (q : B ⟶ B')
    (c : F.obj A ≅ L) (d : F.obj B ≅ M) (c' : F.obj A' ≅ L') (d' : F.obj B' ≅ M')
    (f : L ⟶ L') (g : M ⟶ M') (hf : F.map p ≫ c'.hom = c.hom ≫ f)
    (hg : F.map q ≫ d'.hom = d.hom ≫ g) :
    F.map (p ⊗ₘ q) ≫ ((Functor.Monoidal.μIso F _ _).symm ≪≫ (c' ⊗ᵢ d')).hom =
      ((Functor.Monoidal.μIso F _ _).symm ≪≫ (c ⊗ᵢ d)).hom ≫ (f ⊗ₘ g) := by
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.Monoidal.μIso_inv, MonoidalCategory.tensorIso_hom,
    ← Functor.OplaxMonoidal.δ_natural_assoc, Category.assoc, tensorHom_comp_tensorHom, hf, hg]

private lemma tensorSheaf_natural {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
    (R : Cᵒᵖ ⥤ CommRingCat.{u}) (h : Presheaf.IsSheaf J (R ⋙ forget₂ CommRingCat RingCat))
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}] [HasWeakSheafify J AddCommGrpCat.{u}]
    {L L' M M' : SheafOfModules.{u} (SheafOfModules.ringSheaf R h)} (f : L ⟶ L') (g : M ⟶ M') :
    (SheafOfModules.sheafifyFunctor R h).map (f.val ⊗ₘ g.val) ≫ (SheafOfModules.tensorIsoSheafify
      R h L' M').hom =
      (SheafOfModules.tensorIsoSheafify R h L M).hom ≫ (f ⊗ₘ g) := by
  unfold SheafOfModules.tensorIsoSheafify
  apply delta_square (SheafOfModules.sheafifyFunctor R h) f.val g.val
  · exact (SheafOfModules.sheafifyAdj R h).counit.naturality f
  · exact (SheafOfModules.sheafifyAdj R h).counit.naturality g

private lemma tensorComparison_natural {L L' M M' : X.Modules} (f : L ⟶ L') (g : M ⟶ M') :
    tensorMap f g ≫ (moduleTensorIso L' M').hom = (moduleTensorIso L M).hom ≫ (f ⊗ₘ g) := by
  rw [tensorMap_eq]
  exact tensorSheaf_natural X.sheaf.obj X.ringCatSheaf.property f g

/-- Cancel a line in the native tensor convention via the monoidal tensor comparison. -/
def fullyFaithfulRight {B : X.Modules} (b : IsLineBundle B) : (rightTensor B).FullyFaithful :=
  (fullTensor b).ofIso (NatIso.ofComponents (fun M ↦ moduleTensorIso M B) (fun {M N} f ↦ by
    change tensorMap f (𝟙 B) ≫ (moduleTensorIso N B).hom = (moduleTensorIso M B).hom ≫ (f ▷ B)
    simpa only [tensorHom_id] using tensorComparison_natural f (𝟙 B))).symm

end
end FractionDescent

end
