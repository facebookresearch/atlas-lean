/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.ModuleSheafTransfer.SectionMaps

/-!
# Changing the relative scalars of a section map

A commutative square of scalar maps makes the same component functions linear over the smaller
source ring.
-/

open CategoryTheory Opposite
open MathlibExt.CategoryTheory.RingedDerivedCoefficientOperations
open MathlibExt.CategoryTheory.NativeRingInverseImages
open MathlibExt.CategoryTheory.RingSheafModuleTensors
open scoped TensorProduct

namespace SheafOfModules.InverseImage.SectionMaps
open SheafOfModules.InverseImage
@[expose] public noncomputable section
variable {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{1}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{1}]
  {D : Type 1} [Category.{1} D] {K : GrothendieckTopology D}
  [HasSheafify K AddCommGrpCat.{1}]
  [K.WEqualsLocallyBijective AddCommGrpCat.{1}]
  {G : C ⥤ D} [G.IsContinuous J K] {S : Sheaf J CommRingCat.{1}} {R : Sheaf K CommRingCat.{1}}
  {φ : S ⟶ (G.sheafPushforwardContinuous CommRingCat J K).obj R}

attribute [local instance] sectionRing sectionModule

open MathlibExt.CategoryTheory.NativeFilteredDeRhamOutputs

/-- Retain a map into a module pushforward after restricting along a commuting square of scalar
maps. -/
def restrictPush {A : Sheaf J CommRingCat.{1}} {B : Sheaf K CommRingCat.{1}}
    (ψ : A ⟶ (G.sheafPushforwardContinuous CommRingCat J K).obj B) (a : A ⟶ S) (b : B ⟶ R)
    (sq : ψ ≫ (G.sheafPushforwardContinuous CommRingCat J K).map b = a ≫ φ)
    {M : Modules S} {P : Modules R} (g : M ⟶ (modulePushforward G S R φ).obj P) :
    (restrict A S a).obj M ⟶ (modulePushforward G A B ψ).obj ((restrict B R b).obj P) where
  val :=
    { app U := ModuleCat.ofHom (X := ((restrict A S a).obj M).val.obj U)
        (Y := ((modulePushforward G A B ψ).obj ((restrict B R b).obj P)).val.obj U)
        { toFun := sectionMap g U
          map_add' := (sectionMap g U).map_add
          map_smul' := fun r m => by
            change sectionMap g U ((a.hom.app U).hom r • (show M.val.obj U from m)) =
              (b.hom.app (G.op.obj U)).hom ((ψ.hom.app U).hom r) • sectionMap g U m
            exact ((sectionMap g U).map_smulₛₗ _ _).trans (congrArg (· • sectionMap g U m)
              (congrArg (fun k : A ⟶ (G.sheafPushforwardContinuous CommRingCat J K).obj R =>
                (k.hom.app U).hom r) sq.symm)) }
      naturality := fun {U V} f => ModuleCat.hom_ext (LinearMap.ext fun m =>
        PresheafOfModules.naturality_apply g.val f m) }

end
end SheafOfModules.InverseImage.SectionMaps
