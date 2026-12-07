/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.MappedResolutionCoordinates
public import Mathlib.CategoryTheory.CommSq

/-!
# Naturality of exact precomposition in right-derived functors

An exact functor preserving injectives maps the chosen injective resolution
to a resolution of the image object. The composite-functor comparison on
complexes and the two resolution comparisons identify the ordinary derived
functors. Their augmentation equations prove the coefficient square, so
these objectwise comparisons assemble into a natural isomorphism.
-/

@[expose] public noncomputable section

universe uA uB uC vA vB vC

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Functor

variable {A : Type uA} {B : Type uB} {C : Type uC}
  [Category.{vA} A] [Category.{vB} B] [Category.{vC} C]
  [Abelian A] [Abelian B] [Abelian C]
  [HasInjectiveResolutions A] [HasInjectiveResolutions B]
  (U : A ⥤ B) (V : B ⥤ C) [U.Additive] [V.Additive]
  [U.PreservesHomology] [U.PreservesInjectiveObjects]

private lemma mappedInjectiveResolution_augmentation_f_zero
    {X : A} (I : InjectiveResolution X) :
    (mapInjectiveResolution U I).ι.f 0 = U.map (I.ι.f 0) := by
  simp only [mapInjectiveResolution, HomologicalComplex.comp_f,
    Functor.mapHomologicalComplex_map_f,
    HomologicalComplex.singleMapHomologicalComplex_inv_app_self,
    CochainComplex.single₀ObjXSelf, Iso.refl_hom, Iso.refl_inv, Functor.map_id,
    Category.comp_id, Category.id_comp]

/-- The exact-precomposition coordinate preserves every coefficient map. -/
@[reassoc]
lemma rightDerivedCompIsoOfPreservesInjectiveObjects_naturality
    {X Y : A} (f : X ⟶ Y) (n : ℕ) :
    ((U ⋙ V).rightDerived n).map f ≫
        (rightDerivedCompIsoOfPreservesInjectiveObjects U V Y n).hom =
      (rightDerivedCompIsoOfPreservesInjectiveObjects U V X n).hom ≫
        (V.rightDerived n).map (U.map f) := by
  let I := injectiveResolution X
  let J := injectiveResolution Y
  let φ := InjectiveResolution.desc f J I
  have hφ : I.ι.f 0 ≫ φ.f 0 = f ≫ J.ι.f 0 := by
    simpa only [CochainComplex.single₀_map_f_zero] using
      InjectiveResolution.desc_commutes_zero f J I
  let IU := mapInjectiveResolution U I
  let JU := mapInjectiveResolution U J
  let φU := (U.mapHomologicalComplex (.up ℕ)).map φ
  have hφU : IU.ι.f 0 ≫ φU.f 0 = U.map f ≫ JU.ι.f 0 := by
    simp only [IU, JU, φU, mappedInjectiveResolution_augmentation_f_zero,
      Functor.mapHomologicalComplex_map_f]
    rw [← U.map_comp, hφ, U.map_comp]
  let e := Functor.mapHomologicalComplexCompIso (Iso.refl (U ⋙ V)) (.up ℕ)
  have h₁ := InjectiveResolution.isoRightDerivedObj_hom_naturality
    f I J φ hφ (U ⋙ V) n
  have h₂ := congrArg (fun a => HomologicalComplex.homologyMap a n)
    (e.hom.naturality φ)
  have h₂' :
      HomologicalComplex.homologyMap (((U ⋙ V).mapHomologicalComplex (.up ℕ)).map φ) n ≫
          HomologicalComplex.homologyMap (e.hom.app J.cocomplex) n =
        HomologicalComplex.homologyMap (e.hom.app I.cocomplex) n ≫
          HomologicalComplex.homologyMap ((V.mapHomologicalComplex (.up ℕ)).map φU) n := by
    simpa only [HomologicalComplex.homologyMap_comp] using h₂
  have h₃ := InjectiveResolution.isoRightDerivedObj_inv_naturality
    (U.map f) IU JU φU hφU V n
  have s₁ : CommSq (I.isoRightDerivedObj (U ⋙ V) n).hom
      (((U ⋙ V).rightDerived n).map f)
      (HomologicalComplex.homologyMap (((U ⋙ V).mapHomologicalComplex (.up ℕ)).map φ) n)
      (J.isoRightDerivedObj (U ⋙ V) n).hom := ⟨h₁.symm⟩
  have s₂ : CommSq (HomologicalComplex.homologyMap (e.hom.app I.cocomplex) n)
      (HomologicalComplex.homologyMap (((U ⋙ V).mapHomologicalComplex (.up ℕ)).map φ) n)
      (HomologicalComplex.homologyMap ((V.mapHomologicalComplex (.up ℕ)).map φU) n)
      (HomologicalComplex.homologyMap (e.hom.app J.cocomplex) n) := ⟨h₂'.symm⟩
  have s₃ : CommSq (IU.isoRightDerivedObj V n).inv
      (HomologicalComplex.homologyMap ((V.mapHomologicalComplex (.up ℕ)).map φU) n)
      ((V.rightDerived n).map (U.map f)) (JU.isoRightDerivedObj V n).inv := ⟨h₃⟩
  simpa only [rightDerivedCompIsoOfPreservesInjectiveObjects, Iso.trans_hom, Category.assoc] using
    (s₁.horiz_comp (s₂.horiz_comp s₃)).w.symm

/-- Exact precomposition preserving injectives commutes naturally with ordinary right derivation. -/
def rightDerivedCompNatIsoOfPreservesInjectiveObjects (n : ℕ) :
    (U ⋙ V).rightDerived n ≅ U ⋙ V.rightDerived n :=
  NatIso.ofComponents (fun X => rightDerivedCompIsoOfPreservesInjectiveObjects U V X n)
    (fun f => rightDerivedCompIsoOfPreservesInjectiveObjects_naturality U V f n)

@[simp]
lemma rightDerivedCompNatIsoOfPreservesInjectiveObjects_app (X : A) (n : ℕ) :
    (rightDerivedCompNatIsoOfPreservesInjectiveObjects U V n).app X =
      rightDerivedCompIsoOfPreservesInjectiveObjects U V X n := rfl

end CategoryTheory.Functor
