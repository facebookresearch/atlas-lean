/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.ModuleSheafTransfer.TuplePairs
public import MathlibExt.CategoryTheory.ModuleSheafTransfer.ModuleOperations

/-!
# Coordinates and substitution in finite tuples

Suppose the inverse image on type-valued sheaves along a continuous functor of sites preserves
finite products. For a presented sheaf, evaluating a coordinate or replacing it by a supplied
section commutes with the coordinatewise unit on finite tuples.
-/

open CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory
@[expose] public noncomputable section
namespace SheafOfModules.InverseImage.Tuples

universe v
open SheafOfModules.InverseImage
variable {E : Type 1} [Category.{v} E] {T : GrothendieckTopology E}

/-- Replace the indicated coordinate of a tuple by a supplied section. -/
def updateHom (X : Sheaf T (Type 1)) {n : ℕ} [DecidableEq (Fin n)] (i : Fin n) :
    vec X n ⊗ X ⟶ vec X n := ObjectProperty.homMk
  { app _ := ↾fun x => Function.update x.1 i x.2
    naturality {U _V} f := ConcreteCategory.hom_ext _ _ fun x =>
      (Function.comp_update (fun y : X.obj.obj U => X.obj.map f y) x.1 i x.2).symm }

variable {C D : Type 1} [Category.{0} C] [Category.{1} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} {F : C ⥤ D} [F.IsContinuous J K]
  [PreservesFiniteProducts (F.sheafPullback (Type 1) J K)]
  {P : Sheaf J (Type 1)} {Q : Sheaf K (Type 1)}

/-- Coordinate replacement with its original-section formula under transfer. -/
def update (j : UnitPair F P Q) {n : ℕ} [DecidableEq (Fin n)] (i : Fin n) :
    Word ((pair j n).prod j) (pair j n) where
  src _ x := Function.update x.1 i x.2
  tgt := updateHom Q i
  fac U x := (congrArg (fun v : Fin n → Q.obj.obj (F.op.obj U) => Function.update (β := fun _
      => Q.obj.obj (F.op.obj U)) v i (j.unit.hom.app U x.2))
    (pair_unit j n U x.1)).trans ((Function.comp_update (j.unit.hom.app U) x.1 i x.2).symm.trans
      (pair_unit j n U _).symm)

/-- Coordinate evaluation with its original-section formula under transfer. -/
def getWord (j : UnitPair F P Q) {n : ℕ} (i : Fin n) : Word (pair j n) j where
  src _ x := x i
  tgt := get Q i
  fac U x := congrFun (pair_unit j n U x) i
end SheafOfModules.InverseImage.Tuples
