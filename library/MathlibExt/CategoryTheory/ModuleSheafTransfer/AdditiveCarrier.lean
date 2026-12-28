/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.ModuleSheafTransfer.ConcreteCarrier
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.Grp.Limits

/-!
# Carriers of inverse images of abelian group sheaves

For a representably flat site functor the forgetful functor on abelian groups preserves the
relevant filtered colimits and commutes with sheafification.
-/

open CategoryTheory CategoryTheory.Limits
@[expose] public noncomputable section
namespace SheafOfModules.InverseImage.AdditiveCarrier

universe v
open SheafOfModules.InverseImage
variable {C D : Type 1} [Category.{0} C] [Category.{1} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} (F : C ⥤ D) [F.IsContinuous J K]
  [RepresentablyFlat F]

/-- Colimits indexed by a category with small homs and objects in universe one. -/
local instance ringSmallColimits : HasColimitsOfSize.{0, 1} AddCommGrpCat.{1} :=
  hasColimitsOfSizeShrink.{0, 1, 1, 1} _

/-- The carrier functor preserves filtered colimits at the indexing universes of the étale comma
categories. -/
local instance forgetSmallFiltered : PreservesFilteredColimitsOfSize.{0, 1}
    (CategoryTheory.forget AddCommGrpCat.{1}) :=
  preservesFilteredColimitsOfSize_of_univLE.{1, 1, 0, 1} _

/-- Forget addition on the sections of a sheaf of abelian groups. -/
abbrev car {C : Type 1} [Category.{v} C] (J : GrothendieckTopology C)
    [J.HasSheafCompose (CategoryTheory.forget AddCommGrpCat.{1})] := sheafCompose J
      (CategoryTheory.forget AddCommGrpCat.{1})

/-- The map of type sheaves obtained by forgetting structure on the inverse-image unit. -/
abbrev typeUnit (S : Sheaf J AddCommGrpCat.{1}) :=
  ConcreteCarrier.typeUnit (K := K) F (CategoryTheory.forget AddCommGrpCat.{1}) S

/-- The transpose of the underlying unit is an isomorphism of type sheaves. -/
theorem typeUnit_isIso (S : Sheaf J AddCommGrpCat.{1}) :
    IsIso (((F.sheafAdjunctionContinuous (Type 1) J K).homEquiv _ _).symm (typeUnit F S)) :=
  ConcreteCarrier.typeUnit_isIso F (CategoryTheory.forget AddCommGrpCat.{1}) S

end SheafOfModules.InverseImage.AdditiveCarrier
