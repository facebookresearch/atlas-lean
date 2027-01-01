/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.NativeRingInverseImages

/-!
# Semilinear maps on sections

A morphism into the pushforward of a module sheaf has a semilinear component over each object of
the source site.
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

section Sections
universe v u
variable {A : Type u} [Category.{v} A] {T : GrothendieckTopology A} [UnivLE.{max u v, 1}]
/-- The commutative ring of sections viewed through the forgetful functor to rings. -/
local instance sectionRing (S : Sheaf T CommRingCat.{1}) (U : Aᵒᵖ) :
    CommRing ((S.obj ⋙ forget₂ CommRingCat RingCat).obj U) := inferInstanceAs (CommRing
        (S.obj.obj U))
/-- The section module over the original commutative section ring. -/
local instance sectionModule (S : Sheaf T CommRingCat.{1}) (M : Modules S) (U : Aᵒᵖ) :
    Module (S.obj.obj U) (M.val.obj U) := (M.val.obj U).isModule
end Sections
attribute [local instance] sectionRing sectionModule

/-- The scalar homomorphism on sections, with the target written on the image object. -/
abbrev scalarApp (φ : S ⟶ (G.sheafPushforwardContinuous CommRingCat J K).obj R) (U : Cᵒᵖ) :
    S.obj.obj U →+* R.obj.obj (G.op.obj U) := (φ.hom.app U).hom

/-- The semilinear component of a module map into a pushforward. -/
def sectionMap {M : Modules S} {P : Modules R}
    (g : M ⟶ (modulePushforward G S R φ).obj P) (U : Cᵒᵖ) :
    M.val.obj U →ₛₗ[scalarApp φ U] P.val.obj (G.op.obj U) where
  toFun m := (g.val.app U).hom m
  map_add' := (g.val.app U).hom.map_add
  map_smul' := (g.val.app U).hom.map_smul

end
end SheafOfModules.InverseImage.SectionMaps
