/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.ModuleSheafTransfer.CarrierAction
public import MathlibExt.CategoryTheory.ModuleSheafTransfer.Operations

/-!
# The operations in the module identities

Let `F` be a representably flat continuous functor of sites whose inverse image on type-valued
sheaves preserves finite products. Identify the target ring `B` with the inverse image of the
source ring `S` by a chosen isomorphism. The ring unit preserves zero, one, addition, and
multiplication. The additive unit preserves zero and addition of module sections and intertwines
scalar multiplication with the action of `B`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open MathlibExt.CategoryTheory.RingedDerivedCoefficientOperations
@[expose] public noncomputable section
namespace SheafOfModules.InverseImage
open SheafOfModules.InverseImage
attribute [local instance] RingCarrier.ringSmallColimits AdditiveCarrier.ringSmallColimits
variable {C D : Type 1} [Category.{0} C] [Category.{1} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} (F : C ⥤ D) [F.IsContinuous J K]
  [RepresentablyFlat F] [PreservesFiniteProducts (F.sheafPullback (Type 1) J K)]
  (S : Sheaf J CommRingCat.{1}) (B : Sheaf K CommRingCat.{1})
  (e : (F.sheafPullback CommRingCat.{1} J K).obj S ≅ B) (M : Modules S)
  {X : Sheaf J (Type 1)} {Y : Sheaf K (Type 1)} (c : UnitPair F X Y)
local notation "rj" => ringPair F S B e
local notation "mj" => groupPair (K := K) F S M
local notation "PG" => pulledGroup (K := K) F S M

/-- The ring adjunction unit followed by pushforward of the chosen ring isomorphism. -/
def ringArrow : S ⟶ (F.sheafPushforwardContinuous CommRingCat.{1} J K).obj B :=
  (F.sheafAdjunctionContinuous CommRingCat.{1} J K).unit.app S ≫
    (F.sheafPushforwardContinuous CommRingCat.{1} J K).map e.hom

/-- The transported action with its normalized formula on source sections. -/
def wAct : Word ((rj).prod mj) mj where
  src U x := (show (moduleRing S).obj.obj U from x.1) • (show M.val.obj U from x.2)
  tgt := pulledAct F S B e M
  fac U x := pulledAct_unit F S B e M U x.1 x.2

/-- Addition on the target ring, computed on source scalars by addition. -/
def wRingAdd : Word ((rj).prod rj) rj where
  src U x := (show S.obj.obj U from x.1) + (show S.obj.obj U from x.2)
  tgt := ObjectProperty.homMk { app V := ↾fun x => (show B.obj.obj V from x.1) +
      (show B.obj.obj V from x.2)
                                naturality {_ _} f := ConcreteCategory.hom_ext _ _ fun _ =>
                                  ((B.obj.map f).hom.map_add _ _).symm }
  fac U x := ((ringArrow F S B e).hom.app U).hom.map_add x.1 x.2 |>.symm

/-- Multiplication on the target ring, computed on source scalars by multiplication. -/
def wRingMul : Word ((rj).prod rj) rj where
  src U x := (show S.obj.obj U from x.1) * (show S.obj.obj U from x.2)
  tgt := ObjectProperty.homMk { app V := ↾fun x => (show B.obj.obj V from x.1) *
      (show B.obj.obj V from x.2)
                                naturality {_ _} f := ConcreteCategory.hom_ext _ _ fun _ =>
                                  ((B.obj.map f).hom.map_mul _ _).symm }
  fac U x := ((ringArrow F S B e).hom.app U).hom.map_mul x.1 x.2 |>.symm

/-- Addition on the inverse-image group, computed on source vectors by addition. -/
def wGroupAdd : Word ((mj).prod mj) mj where
  src U x := (show M.val.obj U from x.1) + (show M.val.obj U from x.2)
  tgt := ObjectProperty.homMk { app V := ↾fun x => (show (PG).obj.obj V from x.1) + (show
      (PG).obj.obj V from x.2)
                                naturality {_ _} f := ConcreteCategory.hom_ext _ _ fun _ =>
                                  (((PG).obj.map f).hom.map_add _ _).symm }
  fac U x := (((F.sheafAdjunctionContinuous AddCommGrpCat.{1} J K).unit.app
      (group S M)).hom.app U).hom.map_add x.1 x.2 |>.symm

/-- The constant unit scalar on a carrier presentation. -/
def wOne : Word c rj where
  src U _ := (1 : S.obj.obj U)
  tgt := ObjectProperty.homMk { app V := ↾fun _ => (1 : B.obj.obj V)
                                naturality {_ _} f := ConcreteCategory.hom_ext _ _ fun _ =>
                                  (B.obj.map f).hom.map_one.symm }
  fac U _ := ((ringArrow F S B e).hom.app U).hom.map_one.symm

/-- The constant zero scalar on a carrier presentation. -/
def wRZero : Word c rj where
  src U _ := (0 : S.obj.obj U)
  tgt := ObjectProperty.homMk { app V := ↾fun _ => (0 : B.obj.obj V)
                                naturality {_ _} f := ConcreteCategory.hom_ext _ _ fun _ =>
                                  (B.obj.map f).hom.map_zero.symm }
  fac U _ := ((ringArrow F S B e).hom.app U).hom.map_zero.symm

/-- The constant zero vector on a carrier presentation. -/
def wMZero : Word c mj where
  src U _ := (0 : M.val.obj U)
  tgt := ObjectProperty.homMk { app V := ↾fun _ => (0 : (PG).obj.obj V)
                                naturality {_ _} f := ConcreteCategory.hom_ext _ _ fun _ =>
                                  ((PG).obj.map f).hom.map_zero.symm }
  fac U _ := (((F.sheafAdjunctionContinuous AddCommGrpCat.{1} J K).unit.app
      (group S M)).hom.app U).hom.map_zero.symm

end SheafOfModules.InverseImage
