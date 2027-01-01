/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.ModuleSheafTransfer.NativeModuleCarrier

/-!
# Recognizing inverse images of module sections

For a continuous functor of sites `F`, a `ModuleImage` records a module map to a pushforward
whose section functions are the unit of an inverse-image presentation on type-valued sheaves.

`nativeImage` constructs this presentation for the native module pullback when `F` is
representably flat, its inverse image on type-valued sheaves preserves finite products, and
module pushforward along `φ` is a right adjoint. It requires an isomorphism from the inverse
image of the source ring to the target ring whose induced scalar map is `φ`.

By contrast, `UnitPair.normalizedIso` compares two given presentations of the same type sheaf.
A map between their targets is invertible if it agrees on the units of all source sections;
no representable flatness, finite-product preservation, or ring data are needed for this comparison.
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
  (S : Sheaf J CommRingCat.{1}) (B : Sheaf K CommRingCat.{1})
  (φ : S ⟶ (F.sheafPushforwardContinuous CommRingCat.{1} J K).obj B)

/-- The functor sending a source module to its sheaf of section types. -/
abbrev sourceForget := SheafOfModules.toSheaf (moduleRing S) ⋙ AdditiveCarrier.car J

/-- A semilinear map to a pushforward that presents an inverse image on underlying section types.
-/
structure ModuleImage (M : Modules S) (P : Modules B) where
  /-- The map of modules into the scalar pushforward. -/
  map : M ⟶ (modulePushforward F S B φ).obj P
  /-- The presentation on underlying sheaves of types. -/
  pair : UnitPair F ((sourceForget S).obj M) ((targetForget B).obj P)
  /-- Its unit has the prescribed section functions. -/
  fac : ∀ U (m : M.val.obj U), pair.unit.hom.app U m = (map.val.app U).hom m

variable [RepresentablyFlat F] [PreservesFiniteProducts (F.sheafPullback (Type 1) J K)]

/-- The native module inverse image with its normalized carrier presentation when the scalar mate
is invertible. -/
def nativeImage (e : (F.sheafPullback CommRingCat.{1} J K).obj S ≅ B)
    (hφ : ringArrow F S B e = φ) [(modulePushforward F S B φ).IsRightAdjoint] (M : Modules S) :
    ModuleImage F S B φ M ((modulePullback F S B φ).obj M) := by
  subst φ
  exact ⟨(moduleAdjunction F S B _).unit.app M, modulePair F S B e M, modulePair_unit F S B e M⟩

/-- The semilinear map of the native presentation is the given module adjunction unit. -/
theorem nativeImage_map (e : (F.sheafPullback CommRingCat.{1} J K).obj S ≅ B)
    (hφ : ringArrow F S B e = φ) [(modulePushforward F S B φ).IsRightAdjoint] (M : Modules S) :
    (nativeImage F S B φ e hφ M).map = (moduleAdjunction F S B φ).unit.app M := by subst φ; rfl

omit [RepresentablyFlat F] [PreservesFiniteProducts (F.sheafPullback (Type 1) J K)] in
/-- A map between two presentations of the same type sheaf is invertible if it agrees on their
units. -/
theorem UnitPair.normalizedIso {M : Sheaf J (Type 1)} {X Y : Sheaf K (Type 1)}
    (j : UnitPair F M X) (k : UnitPair F M Y) (f : X ⟶ Y)
    (h : ∀ U (m : M.obj.obj U), f.hom.app (F.op.obj U) (j.unit.hom.app U m) = k.unit.hom.app U m) :
    IsIso f := by
  let a := F.sheafAdjunctionContinuous (Type 1) J K
  let t := j.comparison.symm ≪≫ k.comparison
  have com : j.unit ≫ (F.sheafPushforwardContinuous (Type 1) J K).map t.hom = k.unit := by
    rw [← j.fac, Category.assoc, ← CategoryTheory.Functor.map_comp]
    change a.unit.app M ≫ (F.sheafPushforwardContinuous (Type 1) J K).map
      (j.comparison.hom ≫ j.comparison.inv ≫ k.comparison.hom) = k.unit
    rw [j.comparison.hom_inv_id_assoc, k.fac]
  have eq := j.hom_ext f t.hom fun U m => (h U m).trans
    (congrArg (fun v : M ⟶ (F.sheafPushforwardContinuous (Type 1) J K).obj Y
        => v.hom.app U m) com).symm
  rw [eq]
  infer_instance

end SheafOfModules.InverseImage
