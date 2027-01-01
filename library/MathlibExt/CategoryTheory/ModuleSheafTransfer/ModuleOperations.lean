/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.ModuleSheafTransfer.RestrictImage
public import MathlibExt.CategoryTheory.ModuleSheafTransfer.Operations

/-!
# Algebraic operations on presented modules

Suppose the inverse image on type-valued sheaves along a continuous functor of sites preserves
finite products. For a presented module, addition on target sections agrees with addition on
source sections under the module unit. Given a compatible ring presentation, scalar action
likewise commutes with the ring and module units.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open MathlibExt.CategoryTheory.RingedDerivedCoefficientOperations
open MathlibExt.CategoryTheory.NativeRingInverseImages
@[expose] public noncomputable section
namespace SheafOfModules.InverseImage
open SheafOfModules.InverseImage
variable {C D : Type 1} [Category.{0} C] [Category.{1} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} {F : C ⥤ D} [F.IsContinuous J K]
  {S : Sheaf J CommRingCat.{1}} {B : Sheaf K CommRingCat.{1}}
  {φ : S ⟶ (F.sheafPushforwardContinuous CommRingCat.{1} J K).obj B}
  {M : Modules S} {P : Modules B}

/-- A carrier presentation agreeing with the given homomorphism to the pushforward ring sheaf. -/
structure RingImage (φ : S ⟶ (F.sheafPushforwardContinuous CommRingCat.{1} J K).obj B) where
  /-- The carrier presentation of the ring. -/
  pair : UnitPair F ((RingCarrier.car J).obj S) ((RingCarrier.car K).obj B)
  /-- Its section functions are those of the scalar homomorphism. -/
  fac : ∀ U (r : S.obj.obj U), pair.unit.hom.app U r = (φ.hom.app U).hom r

variable [PreservesFiniteProducts (F.sheafPullback (Type 1) J K)]

/-- Addition in a presented module, normalized on its source sections. -/
def ModuleImage.addWord (j : ModuleImage F S B φ M P) : Word (j.pair.prod j.pair) j.pair where
  src U x := (show M.val.obj U from x.1) + (show M.val.obj U from x.2)
  tgt := ObjectProperty.homMk { app V := ↾fun x => (show P.val.obj V from x.1) +
      (show P.val.obj V from x.2)
                                naturality {_ _} f := ConcreteCategory.hom_ext _ _ fun _ =>
                                  ((P.val.map f).hom.map_add _ _).symm }
  fac U x := (congrArg₂ (fun a b : P.val.obj (F.op.obj U) => a+b) (j.fac U x.1) (j.fac U x.2)).trans
    (((j.map.val.app U).hom.map_add x.1 x.2).symm.trans (j.fac U _).symm)

/-- The scalar action of a presented module and ring, normalized on source sections. -/
def ModuleImage.smulWord (j : ModuleImage F S B φ M P) (rj : RingImage φ) : Word
    (rj.pair.prod j.pair) j.pair where
  src U x := (show (moduleRing S).obj.obj U from x.1) • (show M.val.obj U from x.2)
  tgt := targetAct B P
  fac U x := (congrArg₂ (fun (r : (moduleRing B).obj.obj (F.op.obj U)) (m : P.val.obj (F.op.obj U))
      => r • m)
    (rj.fac U x.1) (j.fac U x.2)).trans
    (((j.map.val.app U).hom.map_smul x.1 x.2).symm.trans (j.fac U _).symm)

end SheafOfModules.InverseImage
