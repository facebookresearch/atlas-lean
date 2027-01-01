/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.ModuleSheafTransfer.ModuleImages
public import MathlibExt.CategoryTheory.ModuleSheafTransfer.RelativeTransfer

/-!
# Restriction of scalars and inverse image

Restriction along a compatible square retains the carrier presentation. A normalized map between
two presentations of the same source is invertible.
-/

open CategoryTheory CategoryTheory.Limits Opposite
open MathlibExt.CategoryTheory.RingedDerivedCoefficientOperations
open MathlibExt.CategoryTheory.NativeRingInverseImages
open MathlibExt.CategoryTheory.NativeFilteredDeRhamOutputs
@[expose] public noncomputable section
namespace SheafOfModules.InverseImage.ModuleImage
open SheafOfModules.InverseImage
variable {C D : Type 1} [Category.{0} C] [Category.{1} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} {F : C ⥤ D} [F.IsContinuous J K]
  {S : Sheaf J CommRingCat.{1}} {B : Sheaf K CommRingCat.{1}}
  {φ : S ⟶ (F.sheafPushforwardContinuous CommRingCat.{1} J K).obj B}
  {M : Modules S} {X Y : Modules B}

/-- Restrict a presented module along compatible scalar arrows without changing its carrier
presentation. -/
def restrictScalars (j : ModuleImage F S B φ M X) {S' : Sheaf J CommRingCat.{1}}
    {B' : Sheaf K CommRingCat.{1}}
    (ψ : S' ⟶ (F.sheafPushforwardContinuous CommRingCat.{1} J K).obj B')
    (a : S' ⟶ S) (b : B' ⟶ B) (sq : ψ ≫ (F.sheafPushforwardContinuous CommRingCat J K).map b = a
        ≫ φ) :
    ModuleImage F S' B' ψ ((restrict S' S a).obj M) ((restrict B' B b).obj X) where
  map := SectionMaps.restrictPush (G := F) (φ := φ) ψ a b sq j.map
  pair := j.pair
  fac U x := j.fac U x

/-- A module map preserving the units of two presentations of one source module is invertible. -/
theorem normalized_isIso (j : ModuleImage F S B φ M X) (k : ModuleImage F S B φ M Y)
    (f : X ⟶ Y) (h : ∀ U (x : M.val.obj U), (f.val.app (F.op.obj U)).hom ((j.map.val.app U).hom x) =
      (k.map.val.app U).hom x) : IsIso f := by
  have hr : (targetForget B).ReflectsIsomorphisms := by unfold targetForget; infer_instance
  have hi : IsIso ((targetForget B).map f) := UnitPair.normalizedIso F j.pair k.pair _ fun U x =>
    (congrArg (f.val.app (F.op.obj U)).hom (j.fac U x)).trans ((h U x).trans (k.fac U x).symm)
  exact isIso_of_reflects_iso f (targetForget B)

/-- The mate of a presented module map is invertible when the native pullback has the same carrier
presentation. -/
theorem adjoint_isIso [(modulePushforward F S B φ).IsRightAdjoint]
    (j : ModuleImage F S B φ M ((modulePullback F S B φ).obj M))
    (hj : j.map = (moduleAdjunction F S B φ).unit.app M) (k : ModuleImage F S B φ M Y) :
    IsIso (((moduleAdjunction F S B φ).homEquiv M Y).symm k.map) := by
  let A := moduleAdjunction F S B φ
  let f := (A.homEquiv M Y).symm k.map
  have hf := (A.homEquiv_unit M Y f).symm.trans ((A.homEquiv M Y).apply_symm_apply k.map)
  apply j.normalized_isIso k f
  intro U x
  rw [hj]
  exact congrArg (fun z : M ⟶ (modulePushforward F S B φ).obj Y => (z.val.app U).hom x) hf

end SheafOfModules.InverseImage.ModuleImage
