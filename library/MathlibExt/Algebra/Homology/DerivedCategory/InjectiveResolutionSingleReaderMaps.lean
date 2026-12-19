/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.DerivedCategory.InjectiveResolutionPlusSingleModel
public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusSingle
public import MathlibExt.Algebra.Homology.Embedding.MapExtend
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology

/-!
# Naturality of resolution comparisons for right-derived functors

For an injective resolution I of X and an additive functor F, extension by
zero identifies the cohomology of F(I) in integer degrees with the cohomology
of F applied to the nonnegative resolution. Composing with the resolution
isomorphism gives a map to RᵖF(X). The bounded-derived single-object
comparison gives a second map with the same domain and codomain.
Both comparisons commute with strict maps of resolutions over X → Y.
-/

@[expose] public noncomputable section

universe uC vC wC uD vD wD

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CategoryTheory.InjectiveResolution

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
  [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  {X : C} (I : InjectiveResolution X) (F : C ⥤ D) [F.Additive]

/-- Extension by zero identifies the integer-degree cohomology of F(I) with the cohomology of the
nonnegative resolution. -/
def coefficientExtendHomologyIso (p : ℕ) :
    ((F.mapHomologicalComplex (.up ℤ)).obj I.cochainComplex).homology (p : ℤ) ≅
      ((F.mapHomologicalComplex (.up ℕ)).obj I.cocomplex).homology p :=
  ((HomologicalComplex.homologyFunctor D (.up ℤ) (p : ℤ)).mapIso
      ((F.mapHomologicalComplexExtendIso ComplexShape.embeddingUpNat).app I.cocomplex)).symm ≪≫
    ((F.mapHomologicalComplex (.up ℕ)).obj I.cocomplex).extendHomologyIso
      ComplexShape.embeddingUpNat (rfl : ComplexShape.embeddingUpNat.f p = (p : ℤ))

/-- Extension homology followed by the resolution isomorphism gives Hᵖ(F(I)) → RᵖF(X). -/
def extendedOrdinaryReader (p : ℕ) :
    ((F.mapHomologicalComplex (.up ℤ)).obj I.cochainComplex).homology (p : ℤ) ⟶ (F.rightDerived p).obj X :=
  (I.coefficientExtendHomologyIso F p).hom ≫ (I.isoRightDerivedObj F p).inv

/-- The bounded-derived model isomorphism followed by the singleton comparison gives Hᵖ(F(I)) →
RᵖF(X). -/
def nativePlusSingleReader (p : ℕ) :
    ((F.mapHomologicalComplex (.up ℤ)).obj I.cochainComplex).homology (p : ℤ) ⟶ (F.rightDerived p).obj X :=
  (I.plusSingleModelCohomologyIso F (p : ℤ)).hom ≫ (F.rightDerivedFunctorPlusSingleIso p).hom.app X

/-- The extension homology isomorphism is natural in strict resolution maps. -/
@[reassoc]
theorem coefficientExtendHomologyIso_naturality {Y : C} (J : InjectiveResolution Y)
    (f : X ⟶ Y) (φ : InjectiveResolution.Hom I J f) (p : ℕ) :
    homologyMap ((F.mapHomologicalComplex (.up ℤ)).map φ.hom') (p : ℤ) ≫
        (J.coefficientExtendHomologyIso F p).hom =
      (I.coefficientExtendHomologyIso F p).hom ≫
        homologyMap ((F.mapHomologicalComplex (.up ℕ)).map φ.hom) p := by
  have h := (F.mapHomologicalComplexExtendIso ComplexShape.embeddingUpNat).inv.naturality φ.hom
  have hh := congrArg (HomologicalComplex.homologyFunctor D (.up ℤ) (p : ℤ)).map h
  simp only [Functor.map_comp] at hh
  simp only [coefficientExtendHomologyIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv]
  rw [← Category.assoc, hh, Category.assoc]
  exact congrArg (fun h => homologyMap
      ((F.mapHomologicalComplexExtendIso ComplexShape.embeddingUpNat).inv.app I.cocomplex) (p : ℤ) ≫ h)
    (HomologicalComplex.extendHomologyIso_hom_naturality
      ((F.mapHomologicalComplex (.up ℕ)).map φ.hom) ComplexShape.embeddingUpNat
        (rfl : ComplexShape.embeddingUpNat.f p = (p : ℤ)))

/-- The ordinary right-derived comparison is natural in strict resolution maps. -/
@[reassoc]
theorem extendedOrdinaryReader_naturality {Y : C} (J : InjectiveResolution Y)
    (f : X ⟶ Y) (φ : InjectiveResolution.Hom I J f) (p : ℕ) :
    homologyMap ((F.mapHomologicalComplex (.up ℤ)).map φ.hom') (p : ℤ) ≫ J.extendedOrdinaryReader F p =
      I.extendedOrdinaryReader F p ≫ (F.rightDerived p).map f := by
  unfold extendedOrdinaryReader
  rw [← Category.assoc, coefficientExtendHomologyIso_naturality, Category.assoc,
    ← InjectiveResolution.isoRightDerivedObj_inv_naturality f I J φ.hom
      φ.ι_f_zero_comp_hom_f_zero F p, ← Category.assoc]

/-- The bounded-derived singleton comparison is natural in strict resolution maps. -/
@[reassoc]
theorem nativePlusSingleReader_naturality {Y : C} (J : InjectiveResolution Y)
    (f : X ⟶ Y) (φ : InjectiveResolution.Hom I J f) (p : ℕ) :
    homologyMap ((F.mapHomologicalComplex (.up ℤ)).map φ.hom') (p : ℤ) ≫ J.nativePlusSingleReader F p =
      I.nativePlusSingleReader F p ≫ (F.rightDerived p).map f := by
  unfold nativePlusSingleReader
  rw [← Category.assoc, plusSingleModelCohomologyIso_naturality I F J f φ (p : ℤ), Category.assoc]
  exact congrArg (fun h => (I.plusSingleModelCohomologyIso F (p : ℤ)).hom ≫ h)
    ((F.rightDerivedFunctorPlusSingleIso p).hom.naturality f)

/-- The strict comparison map from I to the chosen injective resolution of X. -/
def toChosenResolution : InjectiveResolution.Hom I (injectiveResolution X) (𝟙 X) where
  hom := InjectiveResolution.desc (𝟙 X) (injectiveResolution X) I
  ι_f_zero_comp_hom_f_zero := by simp


end CategoryTheory.InjectiveResolution
