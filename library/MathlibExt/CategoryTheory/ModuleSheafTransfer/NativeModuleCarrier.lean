/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.ModuleSheafTransfer.ModuleDescent

/-!
# Comparing the section model with native module pullback

Let `F` be a representably flat continuous functor of sites whose inverse image on type-valued
sheaves preserves finite products. Fix an isomorphism from the inverse image of the source ring
`S` to the target ring `B`. If module pushforward along the induced scalar map is a right
adjoint, the section model of an `S`-module is isomorphic to its native pullback as a `B`-module.
On underlying sections this isomorphism identifies the model unit with the module adjunction unit.
-/

open CategoryTheory CategoryTheory.Limits Opposite
open MathlibExt.CategoryTheory.RingedDerivedCoefficientOperations
open MathlibExt.CategoryTheory.NativeRingInverseImages
@[expose] public noncomputable section
namespace SheafOfModules.InverseImage
open SheafOfModules.InverseImage
attribute [local instance] RingCarrier.ringSmallColimits AdditiveCarrier.ringSmallColimits
variable {C D : Type 1} [Category.{0} C] [Category.{1} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} (F : C ⥤ D) [F.IsContinuous J K]
  [RepresentablyFlat F] [PreservesFiniteProducts (F.sheafPullback (Type 1) J K)]
  (S : Sheaf J CommRingCat.{1}) (B : Sheaf K CommRingCat.{1})
  (e : (F.sheafPullback CommRingCat.{1} J K).obj S ≅ B) (M : Modules S)
  [(modulePushforward F S B (ringArrow F S B e)).IsRightAdjoint]
local notation "γ" => ringArrow F S B e
local notation "mj" => groupPair (K := K) F S M
local notation "Model" => moduleModel F S B e M
local notation "L" => modulePullback F S B γ
local notation "R" => modulePushforward F S B γ
local notation "A" => moduleAdjunction F S B γ
/-- The native module inverse image of the source module. -/
abbrev nativeModule := (L).obj M
/-- The native module adjunction unit of the source module. -/
abbrev nativeUnit := (A).unit.app M
local notation "N" => nativeModule F S B e M
local notation "η" => nativeUnit F S B e M

/-- The unique linear extension of the native module unit from the section model. -/
def toNative : Model ⟶ N := liftModule F S B e M N η

/-- The mate of the section model’s unit under the native adjunction. -/
def fromNative : N ⟶ Model := ((A).homEquiv M Model).symm (modelUnit F S B e M)

private theorem toNative_unit (U : Cᵒᵖ) (m : M.val.obj U) :
    ((toNative F S B e M).val.app (F.op.obj U)).hom ((mj).unit.hom.app U m) = ((η).val.app U).hom m
        :=
  liftModule_unit F S B e M N η U m

private theorem fromNative_unit (U : Cᵒᵖ) (m : M.val.obj U) :
    ((fromNative F S B e M).val.app (F.op.obj U)).hom (((η).val.app U).hom m) =
        (mj).unit.hom.app U m := by
  let i := fromNative F S B e M
  let u := modelUnit F S B e M
  have h := ((A).homEquiv_unit M Model i).symm.trans (((A).homEquiv _ _).apply_symm_apply u)
  exact congrArg (fun k : M ⟶ (R).obj Model => (k.val.app U).hom m) h

/-- The functor sending a target module to its sheaf of section types. -/
abbrev targetForget : Modules B ⥤ Sheaf K (Type 1) :=
  SheafOfModules.toSheaf (moduleRing B) ⋙ AdditiveCarrier.car K

private theorem module_ext {E : Type*} [Category* E] {T : GrothendieckTopology E}
    {O : Sheaf T RingCat.{1}} {X Y : SheafOfModules.{1} O} (f g : X ⟶ Y)
    (h : ∀ V (x : X.val.obj V), (f.val.app V).hom x = (g.val.app V).hom x) : f = g :=
  SheafOfModules.hom_ext (PresheafOfModules.hom_ext (fun V => ModuleCat.hom_ext (LinearMap.ext
      (h V))))

/-- The section model of the module is isomorphic to its native inverse image, preserving the
units. -/
def modelIso : Model ≅ N where
  hom := toNative F S B e M
  inv := fromNative F S B e M
  inv_hom_id := by
    apply ((A).homEquiv M N).injective
    refine module_ext _ _ fun U x => ?_
    rw [(A).homEquiv_unit, (A).homEquiv_unit]
    exact (congrArg ((toNative F S B e M).val.app (F.op.obj U)).hom
      (fromNative_unit F S B e M U x)).trans (toNative_unit F S B e M U x)
  hom_inv_id := by
    let V := targetForget B
    let i := toNative F S B e M ≫ fromNative F S B e M
    have hi : V.map i = 𝟙 (V.obj Model) := (mj).hom_ext (T := V.obj Model) (V.map i) (𝟙 _) fun U x
        =>
      (congrArg ((fromNative F S B e M).val.app (F.op.obj U)).hom
          (toNative_unit F S B e M U x)).trans
        (fromNative_unit F S B e M U x)
    exact module_ext i (𝟙 Model) fun U x => congrArg (fun k : V.obj Model ⟶ V.obj Model
        => k.hom.app U x) hi

/-- The native module inverse image has the type-sheaf carrier presentation. -/
def modulePair : UnitPair F ((AdditiveCarrier.car J).obj (group S M)) ((targetForget B).obj N) :=
  reindex F mj ((targetForget B).mapIso (modelIso F S B e M))

/-- The carrier presentation agrees sectionwise with the native module adjunction unit. -/
theorem modulePair_unit (U : Cᵒᵖ) (x : M.val.obj U) :
    (modulePair F S B e M).unit.hom.app U x = ((η).val.app U).hom x := toNative_unit F S B e M U x

end SheafOfModules.InverseImage
