/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.ModuleDoctrine

/-! The ordinary internal module doctrine with independent object and hom universes. -/

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped AddMonObj MonObj MonoidalCategory RingObj ModuleObj

universe v u

namespace ModuleDoctrineTest

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]

example : Pseudofunctor (LocallyDiscrete (RingObjCat C)ᵒᵖ) Cat.{v, max u v} :=
  ModuleObjCat.restrictionDoctrine

example (R : RingObjCat C) :
    ModuleObjCat.restrictionDoctrine.obj (.mk (Opposite.op R)) =
      Cat.of (ModuleObjCat R.X) := rfl

example {R S : (RingObjCat C)ᵒᵖ} (f : R ⟶ S) :
    ModuleObjCat.restrictionDoctrine.map f.toLoc =
      (ModuleObjCat.restrictScalars f.unop.hom).toCatHom := rfl

example (R : RingObjCat C) :
    ((ModuleObjCat.restrictionDoctrine.mapId (.mk (Opposite.op R))).hom.toNatTrans.app
      (ModuleObjCat.regular R.X)).hom = 𝟙 R.X := rfl

example (R : RingObjCat C) :
    ((ModuleObjCat.restrictionDoctrine.mapId (.mk (Opposite.op R))).inv.toNatTrans.app
      (ModuleObjCat.regular R.X)).hom = 𝟙 R.X := rfl

example {R S T : (RingObjCat C)ᵒᵖ} (f : R ⟶ S) (g : S ⟶ T)
    (M : ModuleObjCat R.unop.X) :
    ((ModuleObjCat.restrictionDoctrine.mapComp f.toLoc g.toLoc).hom.toNatTrans.app M).hom =
      𝟙 M.X := rfl

example {R S T : (RingObjCat C)ᵒᵖ} (f : R ⟶ S) (g : S ⟶ T)
    (M : ModuleObjCat R.unop.X) :
    ((ModuleObjCat.restrictionDoctrine.mapComp f.toLoc g.toLoc).inv.toNatTrans.app M).hom =
      𝟙 M.X := rfl

example (R : RingObjCat C) {M N : Cat.of (ModuleObjCat R.X)} (h : M = N) :
    (eqToHom h : M ⟶ N).hom = eqToHom (congrArg ModuleObjCat.X h) :=
  ModuleObjCat.eqToHom_hom h

end ModuleDoctrineTest
