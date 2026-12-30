/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.DerivedCategory.LeftDerivedMinusNaturality
public import Mathlib.CategoryTheory.Abelian.Projective.Extend

/-!
# Singleton counits through a projective resolution

Extending a projective resolution by zero gives a bounded-above cochain
complex. Its augmentation and the computation counit identify left derivation
of the singleton with the mapped resolution. The comparison retains the
augmentation before and after taking cohomology in every integer degree.
-/

@[expose] public noncomputable section

universe uC vC wC uD vD wD

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CategoryTheory.ProjectiveResolution

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]

/-- The singleton at degree zero as a bounded-above cochain complex. -/
def singleMinusInput (X : C) : CochainComplex.Minus C :=
  ⟨(CochainComplex.singleFunctor C 0).obj X, ⟨0, inferInstance⟩⟩

/-- The map of singletons induced by a morphism of their coefficients. -/
def singleMinusInputMap {X Y : C} (f : X ⟶ Y) :
    singleMinusInput X ⟶ singleMinusInput Y :=
  ObjectProperty.homMk ((CochainComplex.singleFunctor C 0).map f)

/-- Extension by zero of the projective resolution. -/
def cochainMinusModel {X : C} (P : ProjectiveResolution X) : CochainComplex.Minus C :=
  ⟨P.cochainComplex, ⟨0, inferInstance⟩⟩

/-- The extended resolution's augmentation to the singleton. -/
def minusModelAugmentation {X : C} (P : ProjectiveResolution X) :
    P.cochainMinusModel ⟶ singleMinusInput X := ObjectProperty.homMk P.π'

instance {X : C} (P : ProjectiveResolution X) : QuasiIso P.minusModelAugmentation.hom :=
  inferInstanceAs (QuasiIso P.π')

instance {X : C} (P : ProjectiveResolution X) (n : ℤ) :
    Projective (P.cochainMinusModel.obj.X n) :=
  inferInstanceAs (Projective (P.cochainComplex.X n))

/-- A strict map of projective resolutions extended by zero. -/
def minusModelMap {X Y : C} {P : ProjectiveResolution X} {Q : ProjectiveResolution Y}
    {f : X ⟶ Y} (φ : ProjectiveResolution.Hom P Q f) :
    P.cochainMinusModel ⟶ Q.cochainMinusModel := ObjectProperty.homMk φ.hom'

@[reassoc]
theorem minusModelAugmentation_naturality
    {X Y : C} {P : ProjectiveResolution X} {Q : ProjectiveResolution Y}
    {f : X ⟶ Y} (φ : ProjectiveResolution.Hom P Q f) :
    minusModelMap φ ≫ Q.minusModelAugmentation =
      P.minusModelAugmentation ≫ singleMinusInputMap f := by
  ext : 1
  exact φ.hom'_comp_π'

variable [HasDerivedCategory.{wC} C] [HasDerivedCategory.{wD} D]

/-- Localization inverts the extended projective augmentation. -/
instance localizedMinusModelAugmentation_isIso {X : C} (P : ProjectiveResolution X) :
    IsIso ((DerivedCategory.Minus.Q C).map P.minusModelAugmentation) :=
  Localization.inverts (DerivedCategory.Minus.Q C) (CochainComplex.Minus.quasiIso C)
    P.minusModelAugmentation (by change QuasiIso P.π'; infer_instance)

variable [EnoughProjectives C] {X : C} (P : ProjectiveResolution X) (F : C ⥤ D) [F.Additive]

/-- Left derivation of the singleton is computed by the same mapped projective resolution. -/
def minusSingleModelIso :
    F.leftDerivedFunctorMinus.obj ((DerivedCategory.Minus.Q C).obj (singleMinusInput X)) ≅
      (DerivedCategory.Minus.Q D).obj (F.mapCochainComplexMinus.obj P.cochainMinusModel) :=
  (F.leftDerivedFunctorMinus.mapIso
    (asIso ((DerivedCategory.Minus.Q C).map P.minusModelAugmentation))).symm ≪≫
      F.leftDerivedFunctorMinusObjIso P.cochainMinusModel

/-- Precomposing the singleton comparison by the derived augmentation gives the
computation counit on the resolution itself. -/
@[reassoc]
theorem minusSingleModelIso_resolution :
    F.leftDerivedFunctorMinus.map ((DerivedCategory.Minus.Q C).map P.minusModelAugmentation) ≫
        (P.minusSingleModelIso F).hom =
      F.leftDerivedFunctorMinusCounit.app P.cochainMinusModel := by
  change F.leftDerivedFunctorMinus.map ((DerivedCategory.Minus.Q C).map P.minusModelAugmentation) ≫
    (F.leftDerivedFunctorMinus.map
      (inv ((DerivedCategory.Minus.Q C).map P.minusModelAugmentation)) ≫
        F.leftDerivedFunctorMinusCounit.app P.cochainMinusModel) = _
  rw [← Category.assoc, ← Functor.map_comp, IsIso.hom_inv_id, Functor.map_id, Category.id_comp]

/-- The singleton comparison followed by the mapped augmentation is the singleton counit. -/
@[reassoc]
theorem minusSingleModelIso_augmentation :
    (P.minusSingleModelIso F).hom ≫
        (DerivedCategory.Minus.Q D).map (F.mapCochainComplexMinus.map P.minusModelAugmentation) =
      F.leftDerivedFunctorMinusCounit.app (singleMinusInput X) := by
  let U := DerivedCategory.LeftDerivedMinus.underived F
  change (F.leftDerivedFunctorMinus.map
    (inv ((DerivedCategory.Minus.Q C).map P.minusModelAugmentation)) ≫
      F.leftDerivedFunctorMinusCounit.app P.cochainMinusModel) ≫
        U.map P.minusModelAugmentation = _
  have h :
      F.leftDerivedFunctorMinusCounit.app P.cochainMinusModel ≫
          U.map P.minusModelAugmentation =
        F.leftDerivedFunctorMinus.map
            ((DerivedCategory.Minus.Q C).map P.minusModelAugmentation) ≫
          F.leftDerivedFunctorMinusCounit.app (singleMinusInput X) :=
    (F.leftDerivedFunctorMinusCounit.naturality P.minusModelAugmentation).symm
  rw [Category.assoc, h, ← Category.assoc, ← Functor.map_comp, IsIso.inv_hom_id,
    Functor.map_id, Category.id_comp]

/-- Cohomology of the left derivation of the singleton is computed by the mapped resolution in
every integer degree. -/
def minusSingleModelCohomologyIso (n : ℤ) :
    (DerivedCategory.Minus.ι ⋙ DerivedCategory.homologyFunctor D n).obj
        (F.leftDerivedFunctorMinus.obj ((DerivedCategory.Minus.Q C).obj (singleMinusInput X))) ≅
      ((F.mapHomologicalComplex (.up ℤ)).obj P.cochainComplex).homology n :=
  (DerivedCategory.Minus.ι ⋙ DerivedCategory.homologyFunctor D n).mapIso
      (P.minusSingleModelIso F) ≪≫
    (DerivedCategory.homologyFunctorFactors D n).app
      ((F.mapHomologicalComplex (.up ℤ)).obj P.cochainComplex)

/-- The counit on the singleton, expressed using the cochain localization homology chart. -/
def minusSingleCohomologyCounit (n : ℤ) :
    (DerivedCategory.Minus.ι ⋙ DerivedCategory.homologyFunctor D n).obj
        (F.leftDerivedFunctorMinus.obj ((DerivedCategory.Minus.Q C).obj (singleMinusInput X))) ⟶
      ((F.mapHomologicalComplex (.up ℤ)).obj
        ((CochainComplex.singleFunctor C 0).obj X)).homology n :=
  (DerivedCategory.Minus.ι ⋙ DerivedCategory.homologyFunctor D n).map
      (F.leftDerivedFunctorMinusCounit.app (singleMinusInput X)) ≫
    (DerivedCategory.homologyFunctorFactors D n).hom.app
      ((F.mapHomologicalComplex (.up ℤ)).obj ((CochainComplex.singleFunctor C 0).obj X))

/-- The cohomology comparison retains the actual mapped resolution augmentation in every degree. -/
@[reassoc]
theorem minusSingleModelCohomologyIso_augmentation (n : ℤ) :
    (P.minusSingleModelCohomologyIso F n).hom ≫
        homologyMap ((F.mapHomologicalComplex (.up ℤ)).map P.π') n =
      minusSingleCohomologyCounit (X := X) F n := by
  let H := DerivedCategory.Minus.ι ⋙ DerivedCategory.homologyFunctor D n
  let KP := (DerivedCategory.Minus.Q D).obj (F.mapCochainComplexMinus.obj P.cochainMinusModel)
  let KX := (DerivedCategory.Minus.Q D).obj (F.mapCochainComplexMinus.obj (singleMinusInput X))
  let a : KP ⟶ KX :=
    (DerivedCategory.Minus.Q D).map (F.mapCochainComplexMinus.map P.minusModelAugmentation)
  let ε : F.leftDerivedFunctorMinus.obj
      ((DerivedCategory.Minus.Q C).obj (singleMinusInput X)) ⟶ KX :=
    F.leftDerivedFunctorMinusCounit.app (singleMinusInput X)
  let eP : H.obj KP ⟶ ((F.mapHomologicalComplex (.up ℤ)).obj P.cochainComplex).homology n :=
    (DerivedCategory.homologyFunctorFactors D n).hom.app
      ((F.mapHomologicalComplex (.up ℤ)).obj P.cochainComplex)
  let eX : H.obj KX ⟶ ((F.mapHomologicalComplex (.up ℤ)).obj
      ((CochainComplex.singleFunctor C 0).obj X)).homology n :=
    (DerivedCategory.homologyFunctorFactors D n).hom.app
      ((F.mapHomologicalComplex (.up ℤ)).obj ((CochainComplex.singleFunctor C 0).obj X))
  have h : eP ≫ homologyMap ((F.mapHomologicalComplex (.up ℤ)).map P.π') n =
      H.map a ≫ eX :=
    ((DerivedCategory.homologyFunctorFactors D n).hom.naturality
      ((F.mapHomologicalComplex (.up ℤ)).map P.π')).symm
  have hc : (P.minusSingleModelIso F).hom ≫ a = ε :=
    P.minusSingleModelIso_augmentation F
  change (H.map (P.minusSingleModelIso F).hom ≫ eP) ≫ _ = H.map ε ≫ eX
  rw [Category.assoc, h, ← Category.assoc, ← H.map_comp, hc]

end CategoryTheory.ProjectiveResolution
