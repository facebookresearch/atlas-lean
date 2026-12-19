/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.NativeRestrictionCohomologyMaps
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits

/-! # Exactness of scalar restriction on a fixed ringed site -/

public noncomputable section
namespace MathlibExt.CategoryTheory.SheafModuleScalarRestriction

open _root_.CategoryTheory _root_.CategoryTheory.Limits

private theorem preservesColimitsOfShape_of_section
    {P A B S : Type*} [Category* P] [Category* A] [Category* B] [Category* S]
    (L : P ⥤ A) (I : A ⥤ P) (U : A ⥤ B) (e : I ⋙ L ≅ 𝟭 A)
    [HasColimitsOfShape S P] [PreservesColimitsOfShape S L]
    [PreservesColimitsOfShape S (L ⋙ U)] : PreservesColimitsOfShape S U := by
  constructor
  intro D
  let t := colimit.cocone (D ⋙ I)
  have ht : IsColimit t := colimit.isColimit _
  let : PreservesColimit ((D ⋙ I) ⋙ L) U :=
    preservesColimit_of_preserves_colimit_cocone (isColimitOfPreserves L ht)
      (isColimitOfPreserves (L ⋙ U) ht)
  let d : (D ⋙ I) ⋙ L ≅ D := Functor.associator D I L ≪≫
    ((Functor.whiskeringLeft _ _ _).obj D).mapIso e ≪≫ D.rightUnitor
  exact preservesColimit_of_iso_diagram U d

private theorem toSheaf_preservesFiniteColimits
    {C : Type*} [Category* C] {J : GrothendieckTopology C}
    [HasSheafify J AddCommGrpCat.{1}] [J.WEqualsLocallyBijective AddCommGrpCat.{1}]
    (R : Sheaf J RingCat.{1}) : PreservesFiniteColimits (SheafOfModules.toSheaf.{1} R) where
  preservesFiniteColimits S _ _ := by
    let L := PresheafOfModules.sheafification.{1} (𝟙 R.obj)
    let I := SheafOfModules.forget.{1} R ⋙ PresheafOfModules.restrictScalars (𝟙 R.obj)
    let U := SheafOfModules.toSheaf.{1} R
    let : PreservesColimitsOfShape S (L ⋙ U) := by
      change PreservesColimitsOfShape S
        (PresheafOfModules.toPresheaf.{1} R.obj ⋙ presheafToSheaf J AddCommGrpCat.{1})
      infer_instance
    exact preservesColimitsOfShape_of_section L I U
      (asIso (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).counit)

/-- Let `J` be a Grothendieck topology on a category `C`. Assume that `AddCommGrpCat.{1}`-valued
presheaves have sheafification and that it inverts precisely the locally bijective maps
(`J.WEqualsLocallyBijective AddCommGrpCat.{1}`). For a map `α : R ⟶ R'` of `RingCat.{1}`-valued
sheaves on `J`, restriction from sheaves of `R'`-modules to sheaves of `R`-modules preserves
finite colimits. -/
theorem restriction_preservesFiniteColimits
    {C : Type*} [Category* C] {J : GrothendieckTopology C}
    [HasSheafify J AddCommGrpCat.{1}] [J.WEqualsLocallyBijective AddCommGrpCat.{1}]
    {R R' : Sheaf J RingCat.{1}} (α : R ⟶ R') :
    PreservesFiniteColimits (SheafOfModules.restrictScalars.{1} α) := by
  let F := SheafOfModules.restrictScalars.{1} α
  let U := SheafOfModules.toSheaf.{1} R
  let : PreservesFiniteColimits U := toSheaf_preservesFiniteColimits R
  let : ReflectsFiniteColimits U :=
    { reflects := fun _ _ _ => { reflectsColimit := fun {_} => by infer_instance } }
  let : PreservesFiniteColimits (F ⋙ U) := by
    change PreservesFiniteColimits (SheafOfModules.toSheaf.{1} R')
    exact toSheaf_preservesFiniteColimits R'
  exact preservesFiniteColimits_of_reflects_of_preserves F U

open NativeRestrictionCohomologyMaps
attribute [local instance] HasDerivedCategory.standard
variable {C : Type*} [Category* C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{1}] [J.WEqualsLocallyBijective AddCommGrpCat.{1}]

/-- Let `α : R ⟶ R'` be a map of `RingCat.{1}`-valued sheaves for a Grothendieck topology `J`.
Assume that `AddCommGrpCat.{1}`-valued presheaves have sheafification, that it inverts precisely
the locally bijective maps (`J.WEqualsLocallyBijective AddCommGrpCat.{1}`), and that sheaves of
`R'`-modules have enough injectives. For each bounded-below complex of sheaves of `R'`-modules,
the canonical map from its termwise restriction along `α` to its right-derived restriction is an
isomorphism in the bounded-below derived category of sheaves of `R`-modules. -/
public theorem exactCochainUnitRestrictScalars {R R' : Sheaf J RingCat.{1}} (α : R ⟶ R')
    [EnoughInjectives (SheafOfModules.{1} R')] :
    ExactCochainUnit (SheafOfModules.restrictScalars.{1} α) := by
  let F := SheafOfModules.restrictScalars.{1} α
  let U := SheafOfModules.toSheaf.{1} R
  let : PreservesFiniteLimits (F ⋙ U) := by
    change PreservesFiniteLimits (SheafOfModules.toSheaf.{1} R')
    infer_instance
  let : PreservesFiniteLimits F := preservesFiniteLimits_of_reflects_of_preserves F U
  let : PreservesFiniteColimits F := restriction_preservesFiniteColimits α
  refine ⟨fun K => ?_⟩
  have hF : (CochainComplex.Plus.quasiIso (SheafOfModules.{1} R')).IsInvertedBy
      (F.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q) := by
    intro K L φ hφ
    rw [CochainComplex.Plus.quasiIso_iff] at hφ
    refine Localization.inverts DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso _) _ ?_
    rw [CochainComplex.Plus.quasiIso_iff]
    change QuasiIso ((F.mapHomologicalComplex _).map φ.hom)
    infer_instance
  have := Functor.isIso_of_isRightDerivedFunctor_of_inverts _ F.rightDerivedFunctorPlusUnit hF
  infer_instance

end MathlibExt.CategoryTheory.SheafModuleScalarRestriction
