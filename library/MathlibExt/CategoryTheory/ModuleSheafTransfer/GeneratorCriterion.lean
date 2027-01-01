/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.ModuleSheafTransfer.RestrictImage
public import MathlibExt.CategoryTheory.ModuleSheafTransfer.TensorPresentation

/-!
# Testing inverse-image comparisons on generators

An inverse to the mate of a module map can be tested on a generating family on each site when
the parameter sheaves of the families form an inverse-image pair.
-/

open CategoryTheory CategoryTheory.Limits Opposite
open MathlibExt.CategoryTheory.RingedDerivedCoefficientOperations
open MathlibExt.CategoryTheory.NativeRingInverseImages
@[expose] public noncomputable section
namespace SheafOfModules.InverseImage
open SheafOfModules.InverseImage
universe v
/-- A sheaf parametrizing sections that determine all linear maps out of a given module sheaf. -/
structure Generators {C : Type 1} [Category.{v} C] [UnivLE.{max 1 v, 1}]
    {J : GrothendieckTopology C}
    (S : Sheaf J CommRingCat.{1}) (M : Modules S) (X : Sheaf J (Type 1)) where
  /-- The natural family of generating sections. -/
  gen : X ⟶ Tensor.car S M
  /-- Linear maps out of the module are determined by their values on the specified sections. -/
  ext : ∀ {N : Modules S} (a b : M ⟶ N),
    (∀ U (x : X.obj.obj U), (a.val.app U).hom (gen.hom.app U x) = (b.val.app U).hom
        (gen.hom.app U x)) → a = b

variable {C D : Type 1} [Category.{0} C] [Category.{1} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} {F : C ⥤ D} [F.IsContinuous J K]
  {S : Sheaf J CommRingCat.{1}} {B : Sheaf K CommRingCat.{1}}
  {φ : S ⟶ (F.sheafPushforwardContinuous CommRingCat.{1} J K).obj B}
  [(modulePushforward F S B φ).IsRightAdjoint]
  {X : Sheaf J (Type 1)} {Y : Sheaf K (Type 1)} (z : UnitPair F X Y)
  {M : Modules S} {N : Modules B} (s : Generators S M X) (t : Generators B N Y)
local notation "L" => modulePullback F S B φ
local notation "R" => modulePushforward F S B φ
local notation "A" => moduleAdjunction F S B φ
variable (u : M ⟶ (modulePushforward F S B φ).obj N)

private theorem mate_unit (U : Cᵒᵖ) (x : M.val.obj U) :
    ((((A).homEquiv _ _).symm u).val.app (F.op.obj U)).hom ((((A).unit.app M).val.app U).hom x) =
      (u.val.app U).hom x := by
  have h := ((A).homEquiv_unit M N (((A).homEquiv M N).symm u)).symm.trans
    (((A).homEquiv M N).apply_symm_apply u)
  exact congrArg (fun k : M ⟶ (R).obj N => (k.val.app U).hom x) h

variable (hu : ∀ U (x : X.obj.obj U), (u.val.app U).hom (s.gen.hom.app U x) =
    t.gen.hom.app (F.op.obj U) (z.unit.hom.app U x))
  (b : N ⟶ (modulePullback F S B φ).obj M)
  (hb : ∀ U (x : X.obj.obj U), (b.val.app (F.op.obj U)).hom (t.gen.hom.app (F.op.obj U)
      (z.unit.hom.app U x)) =
    (((moduleAdjunction F S B φ).unit.app M).val.app U).hom (s.gen.hom.app U x))

include hu hb in
/-- A map and a proposed inverse give an inverse-image isomorphism if their unit formulas agree on
generating families presented on both sites. -/
theorem isoOnGenerators : IsIso (((A).homEquiv _ _).symm u) := by
  let f := ((A).homEquiv _ _).symm u
  refine ⟨b, ?_, ?_⟩
  · apply ((A).homEquiv _ _).injective
    refine s.ext _ _ fun U x => ?_
    rw [(A).homEquiv_unit, (A).homEquiv_unit]
    exact (congrArg (b.val.app (F.op.obj U)).hom ((mate_unit u U _).trans (hu U x))).trans (hb U x)
  · apply t.ext
    let ℓ := t.gen ≫ (targetForget B).map (b ≫ f)
    have h : ℓ = t.gen := z.hom_ext (T := Tensor.car B N) ℓ t.gen fun U x =>
      (congrArg (f.val.app (F.op.obj U)).hom (hb U x)).trans ((mate_unit u U _).trans (hu U x))
    exact fun V x => congrArg (fun k : Y ⟶ Tensor.car B N => k.hom.app V x) h

/-- Identify a target module as an inverse image using the invertible mate of its map from the
source. -/
def imageOfMate (j : ModuleImage F S B φ M ((L).obj M)) (hj : j.map = (A).unit.app M)
    (hi : IsIso (((A).homEquiv _ _).symm u)) : ModuleImage F S B φ M N where
  map := u
  pair := reindex F j.pair ((targetForget B).mapIso (@asIso _ _ _ _ _ hi))
  fac U x := by
    have h := j.fac U x
    rw [hj] at h
    exact (congrArg (((((A).homEquiv _ _).symm u)).val.app (F.op.obj U)).hom h).trans
        (mate_unit u U x)
end SheafOfModules.InverseImage
