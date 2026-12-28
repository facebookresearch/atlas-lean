/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.ModuleSheafTransfer.ModuleModel
public import MathlibExt.CategoryTheory.ModuleSheafTransfer.SectionMaps

/-!
# Extending a linear map to the transported module

Let `F` be a representably flat continuous functor of sites whose inverse image on type-valued
sheaves preserves finite products. Fix an isomorphism from the inverse image of the source ring
`S` to the target ring `B`. For an `S`-module `M` and a `B`-module `N`, an `S`-linear map from
`M` to the pushforward of `N` along the induced scalar map extends to a `B`-linear map from the
section model of `M` to `N`. Its composite with the model unit recovers the given map on sections.
-/

open CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory CartesianMonoidalCategory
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
local notation "rj" => ringPair F S B e
local notation "mj" => groupPair (K := K) F S M
local notation "γ" => ringArrow F S B e
local notation "Model" => moduleModel F S B e M
/-- Pushforward of sheaves of abelian groups on the two sites. -/
abbrev abPush := F.sheafPushforwardContinuous AddCommGrpCat.{1} J K
/-- The inverse-image and pushforward adjunction on abelian group sheaves. -/
abbrev abAdj := F.sheafAdjunctionContinuous AddCommGrpCat.{1} J K
local notation "PAb" => abPush (J := J) (K := K) F
local notation "adjAb" => abAdj (J := J) (K := K) F
local notation "G₀" => group S M
local notation "G₁" => pulledGroup (K := K) F S M

/-- The additive unit as a semilinear map to the pushforward of the transported module. -/
def modelUnit : M ⟶ (modulePushforward F S B γ).obj Model where
  val := PresheafOfModules.homMk ((adjAb).unit.app G₀).hom fun U r m =>
    (pulledAct_unit F S B e M U r m).symm

variable (N : Modules B) (g : M ⟶ (modulePushforward F S B (ringArrow F S B e)).obj N)
/-- The abelian group sheaf underlying a target module. -/
abbrev targetGroup := (SheafOfModules.toSheaf (moduleRing B)).obj N
local notation "NG" => targetGroup B N

/-- Extend a source linear map by the adjunction on additive groups. -/
def liftAdd : G₁ ⟶ NG := ((adjAb).homEquiv G₀ NG).symm ((SheafOfModules.toSheaf
    (moduleRing S)).map g)

omit [PreservesFiniteProducts (F.sheafPullback (Type 1) J K)] in
/-- The additive extension agrees with the given module map on the original sections. -/
theorem liftAdd_unit (U : Cᵒᵖ) (x : M.val.obj U) :
    ((liftAdd F S B e M N g).hom.app (F.op.obj U)).hom ((mj).unit.hom.app U x) =
        (g.val.app U).hom x := by
  let a : G₀ ⟶ (PAb).obj NG := (SheafOfModules.toSheaf (moduleRing S)).map g
  have h := ((adjAb).homEquiv_unit G₀ NG (((adjAb).homEquiv G₀ NG).symm a)).symm.trans
    (((adjAb).homEquiv G₀ NG).apply_symm_apply a)
  exact congrArg (fun k : G₀ ⟶ (PAb).obj NG => (k.hom.app U).hom x) h

/-- The sectionwise scalar action of the target module, regarded as a map of type sheaves. -/
def targetAct : (RingCarrier.car K).obj B ⊗ (AdditiveCarrier.car K).obj NG ⟶
    (AdditiveCarrier.car K).obj NG :=
  ObjectProperty.homMk
    { app U := ↾fun x => (show (moduleRing B).obj.obj U from x.1) • (show N.val.obj U from x.2)
      naturality {_U _V} f := ConcreteCategory.hom_ext _ _ fun _x => (N.val.map_smul f _ _).symm }

/-- The extension on additive groups, regarded as a map on carriers. -/
abbrev liftTypes := (AdditiveCarrier.car K).map (liftAdd F S B e M N g)

private theorem linearOnUnits (U : Cᵒᵖ) (r : S.obj.obj U) (m : M.val.obj U) :
    ((liftAdd F S B e M N g).hom.app (F.op.obj U)).hom
      ((pulledAct F S B e M).hom.app (F.op.obj U) ((rj).unit.hom.app U r, (mj).unit.hom.app U m)) =
      (show (moduleRing B).obj.obj (F.op.obj U) from (rj).unit.hom.app U r) •
      (show N.val.obj (F.op.obj U) from ((liftAdd F S B e M N g).hom.app (F.op.obj U)).hom
          ((mj).unit.hom.app U m)) := by
  let t := liftAdd F S B e M N g
  refine (congrArg (t.hom.app (F.op.obj U)).hom (pulledAct_unit F S B e M U r m)).trans ?_
  refine (liftAdd_unit F S B e M N g U _).trans ?_
  refine ((g.val.app U).hom.map_smul r m).trans ?_
  exact congrArg (fun y : N.val.obj (F.op.obj U) =>
    (show (moduleRing B).obj.obj (F.op.obj U) from (rj).unit.hom.app U r) • y)
    (liftAdd_unit F S B e M N g U m).symm

/-- The extended additive map intertwines the transported and original target actions. -/
theorem linearLift : pulledAct F S B e M ≫ liftTypes F S B e M N g =
    (𝟙 ((RingCarrier.car K).obj B) ⊗ₘ liftTypes F S B e M N g) ≫ targetAct B N :=
  ((rj).prod mj).hom_ext (T := (AdditiveCarrier.car K).obj NG) _ _ fun U x =>
    linearOnUnits F S B e M N g U x.1 x.2

/-- The linear extension of a module map from the source into a pushforward. -/
def liftModule : Model ⟶ N where
  val := PresheafOfModules.homMk (M₁ := (Model).val) (M₂ := N.val) (liftAdd F S B e M N g).hom
    fun V r m => congrArg (fun h : (RingCarrier.car K).obj B ⊗ (AdditiveCarrier.car K).obj G₁ ⟶
      (AdditiveCarrier.car K).obj NG => h.hom.app V (r, m)) (linearLift F S B e M N g)

/-- The linear extension acts on the model unit by the original map. -/
theorem liftModule_unit (U : Cᵒᵖ) (x : M.val.obj U) :
    ((liftModule F S B e M N g).val.app (F.op.obj U)).hom (((modelUnit F S B e M).val.app U).hom x)
        =
      (g.val.app U).hom x := liftAdd_unit F S B e M N g U x

end SheafOfModules.InverseImage
