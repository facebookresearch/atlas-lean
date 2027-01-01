/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.ModuleSheafTransfer.UnitPairs
public import MathlibExt.CategoryTheory.ModuleSheafTransfer.ScalarCarrier
public import MathlibExt.CategoryTheory.ModuleSheafTransfer.AdditiveCarrier
public import MathlibExt.CategoryTheory.NativeRingInverseImages

/-!
# The scalar action on the inverse image of an additive sheaf

Let `F` be a representably flat continuous functor of sites whose inverse image on type-valued
sheaves preserves finite products. Fix an isomorphism from the inverse image of the source ring
`S` to the target ring `B`. For an `S`-module `M`, the inverse image of its underlying additive
group has a scalar action by `B`. Acting by the image of `r` on the image of `m` gives the image
of `r • m` under the additive unit.
-/

open CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory CartesianMonoidalCategory
open MathlibExt.CategoryTheory.RingedDerivedCoefficientOperations
open MathlibExt.CategoryTheory.NativeRingInverseImages
@[expose] public noncomputable section
namespace SheafOfModules.InverseImage
open SheafOfModules.InverseImage
variable {C D : Type 1} [Category.{0} C] [Category.{1} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} (F : C ⥤ D) [F.IsContinuous J K]
local notation "L" => F.sheafPullback (Type 1) J K
local notation "R" => F.sheafPushforwardContinuous (Type 1) J K
local notation "A" => F.sheafAdjunctionContinuous (Type 1) J K

/-- Build a carrier presentation from invertibility of the transpose of a unit map. -/
def presented {P : Sheaf J (Type 1)} {Q : Sheaf K (Type 1)} (u : P ⟶ (R).obj Q)
    (h : IsIso (((A).homEquiv P Q).symm u)) : UnitPair F P Q where
  unit := u
  comparison := @asIso _ _ _ _ _ h
  fac := ((A).homEquiv_unit P Q (((A).homEquiv P Q).symm u)).symm.trans
    (((A).homEquiv P Q).apply_symm_apply u)

attribute [local instance] RingCarrier.ringSmallColimits AdditiveCarrier.ringSmallColimits
variable [RepresentablyFlat F]

local notation "R₁" => RingCarrier.car J
local notation "R₂" => RingCarrier.car K
local notation "A₁" => AdditiveCarrier.car J
local notation "A₂" => AdditiveCarrier.car K

/-- Transport the target of a carrier presentation across an isomorphism. -/
def reindex {P : Sheaf J (Type 1)} {Q Q' : Sheaf K (Type 1)} (j : UnitPair F P Q)
    (e : Q ≅ Q') : UnitPair F P Q' where
  unit := j.unit ≫ (R).map e.hom
  comparison := j.comparison ≪≫ e
  fac := by rw [Iso.trans_hom, (R).map_comp, ← Category.assoc, j.fac]

variable (S : Sheaf J CommRingCat.{1}) (B : Sheaf K CommRingCat.{1})
  (e : (F.sheafPullback CommRingCat.{1} J K).obj S ≅ B)
  (M : Modules S)

/-- Present the target ring carrier by the source ring unit and a chosen inverse-image ring
isomorphism. -/
def ringPair : UnitPair F ((R₁).obj S) ((R₂).obj B) :=
  reindex F (presented F (RingCarrier.typeUnit (K := K) F S) (RingCarrier.typeUnit_isIso F S))
    ((R₂).mapIso e)

/-- The sheaf of abelian groups underlying the source module. -/
abbrev group := (SheafOfModules.toSheaf (moduleRing S)).obj M
/-- The inverse image of the additive group underlying the source module. -/
abbrev pulledGroup := (F.sheafPullback AddCommGrpCat.{1} J K).obj (group S M)

/-- The carrier presentation of the additive inverse image by the additive adjunction unit. -/
def groupPair : UnitPair F ((A₁).obj (group S M)) ((A₂).obj (pulledGroup (K := K) F S M)) :=
  presented F (AdditiveCarrier.typeUnit (K := K) F (group S M))
    (AdditiveCarrier.typeUnit_isIso F (group S M))

/-- The original sectionwise scalar action as a map of type sheaves. -/
def sourceAct : (R₁).obj S ⊗ (A₁).obj (group S M) ⟶ (A₁).obj (group S M) :=
  ObjectProperty.homMk
    { app U := ↾fun x => (show (moduleRing S).obj.obj U from x.1) • (show M.val.obj U from x.2)
      naturality {_U _V} f := ConcreteCategory.hom_ext _ _ fun _x => (M.val.map_smul f _ _).symm }

variable [PreservesFiniteProducts (F.sheafPullback (Type 1) J K)]

/-- The scalar operation on the product of the target ring and additive carriers. -/
def pulledAct : (R₂).obj B ⊗ (A₂).obj (pulledGroup (K := K) F S M) ⟶ (A₂).obj (pulledGroup F S M) :=
  let m := groupPair (K := K) F S M
  ((ringPair F S B e).prod m).extend (sourceAct S M ≫ m.unit)

/-- On original scalar and module sections the transported action is the original action followed
by the unit. -/
theorem pulledAct_unit (U : Cᵒᵖ) (r : S.obj.obj U) (m : M.val.obj U) :
    (pulledAct F S B e M).hom.app (F.op.obj U)
      ((ringPair F S B e).unit.hom.app U r, (groupPair (K := K) F S M).unit.hom.app U m) =
      (groupPair (K := K) F S M).unit.hom.app U ((show (moduleRing S).obj.obj U from r) • m) := by
  let g := groupPair (K := K) F S M
  exact ((ringPair F S B e).prod g).extend_unit (sourceAct S M ≫ g.unit) U (r, m)

end SheafOfModules.InverseImage
