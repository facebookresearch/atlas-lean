/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.ModuleSheafTransfer.ExteriorImage
public import MathlibExt.CategoryTheory.ModuleSheafTransfer.TensorImage

/-!
# The relative tensor and exterior comparison

Let a representably flat continuous functor of sites have an inverse image on type-valued
sheaves that preserves finite products. Suppose the structural and relative scalar maps have
invertible adjunction mates and form a commuting square with the maps from relative to
structural scalars. Then relative module pullback of the restricted coefficient tensor with an
exterior power is isomorphic to the restricted tensor of the pulled-back coefficient with the
exterior power of the pulled-back module.
-/

open CategoryTheory CategoryTheory.Limits
open MathlibExt.CategoryTheory.RingedDerivedCoefficientOperations
open MathlibExt.CategoryTheory.NativeRingInverseImages
open MathlibExt.CategoryTheory.RingSheafModuleTensors
open MathlibExt.CategoryTheory.NativeFilteredDeRhamOutputs
@[expose] public noncomputable section
namespace SheafOfModules.InverseImage
open SheafOfModules.InverseImage
attribute [local instance] RingCarrier.ringSmallColimits AdditiveCarrier.ringSmallColimits
variable {C D : Type 1} [Category.{0} C] [Category.{1} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} (F : C ⥤ D) [F.IsContinuous J K]
  [RepresentablyFlat F] [PreservesFiniteProducts (F.sheafPullback (Type 1) J K)]
  [HasSheafify J AddCommGrpCat.{1}] [J.WEqualsLocallyBijective AddCommGrpCat.{1}]
  [HasSheafify K AddCommGrpCat.{1}] [K.WEqualsLocallyBijective AddCommGrpCat.{1}]
  (S : Sheaf J CommRingCat.{1}) (B : Sheaf K CommRingCat.{1})
  (φ : S ⟶ (F.sheafPushforwardContinuous CommRingCat.{1} J K).obj B)
  [(modulePushforward F S B φ).IsRightAdjoint]
  (e : (F.sheafPullback CommRingCat.{1} J K).obj S ≅ B) (he : ringArrow F S B e = φ)
  (M W : Modules S) (n : ℕ)
local notation "L" => modulePullback F S B φ
local notation "A" => moduleAdjunction F S B φ

/-- Present the target ring using the specified isomorphism from the inverse-image ring. -/
def scalarImage : RingImage φ := by
  subst φ
  exact ⟨ringPair F S B e, fun _ _ => rfl⟩

/-- The coefficient tensor and exterior generating map into the structural module pushforward. -/
def tensorExteriorPush := SectionMaps.tensorPush (G := F) (φ := φ) (M := M) (N := exterior S W n)
  (P := (L).obj M) (Q := exterior B ((L).obj W) n) ((A).unit.app M)
  (SectionMaps.wedgePush (G := F) (φ := φ) (M := W) (P := (L).obj W) ((A).unit.app W) n)

/-- The tensor product with the exterior power has the carrier presentation induced from its two
inputs. -/
def tensorExteriorImage : ModuleImage F S B φ (tensor S M (exterior S W n))
    (tensor B ((L).obj M) (exterior B ((L).obj W) n)) := by
  let r := scalarImage F S B φ e he
  let i := nativeImage F S B φ e he
  let k := exteriorImage r (i W) n (i (exterior S W n)) (nativeImage_map F S B φ e he _)
  exact tensorImage r (i M) k (i _) (nativeImage_map F S B φ e he _)

/-- The carrier presentation uses the tensor of the coefficient and exterior unit maps. -/
theorem tensorExteriorImage_map : (tensorExteriorImage F S B φ e he M W n).map
    = tensorExteriorPush F S B φ M W n := by
  let i := nativeImage F S B φ e he
  change SectionMaps.tensorPush (G := F) (φ := φ) (M := M) (N := exterior S W n)
      (P := (L).obj M) (Q := exterior B ((L).obj W) n) (i M).map
      (SectionMaps.wedgePush (G := F) (φ := φ) (M := W) (P := (L).obj W) (i W).map n) = _
  exact congrArg₂ (fun (m : M ⟶ (modulePushforward F S B φ).obj ((L).obj M))
      (w : W ⟶ (modulePushforward F S B φ).obj ((L).obj W)) =>
      SectionMaps.tensorPush (G := F) (φ := φ) (M := M) (N := exterior S W n)
        (P := (L).obj M) (Q := exterior B ((L).obj W) n) m
        (SectionMaps.wedgePush (G := F) (φ := φ) (M := W) (P := (L).obj W) w n))
    (nativeImage_map F S B φ e he M) (nativeImage_map F S B φ e he W)

variable (R : Sheaf J CommRingCat.{1}) (T : Sheaf K CommRingCat.{1})
  (ψ : R ⟶ (F.sheafPushforwardContinuous CommRingCat.{1} J K).obj T)
  [(modulePushforward F R T ψ).IsRightAdjoint]
  (d : (F.sheafPullback CommRingCat.{1} J K).obj R ≅ T) (hd : ringArrow F R T d = ψ)
  (a : R ⟶ S) (b : T ⟶ B) (sq : ψ ≫ (F.sheafPushforwardContinuous CommRingCat J K).map b = a ≫ φ)

/-- The relative module mate of the structural tensor and exterior generating map. -/
def relativeComparison :=
  let m := tensorExteriorPush F S B φ M W n
  let x := SectionMaps.restrictPush (G := F) (φ := φ) ψ a b sq
    (M := tensor S M (exterior S W n)) (P := tensor B ((L).obj M) (exterior B ((L).obj W) n)) m
  ((moduleAdjunction F R T ψ).homEquiv _ _).symm x

include he hd in
/-- The relative tensor-exterior mate is invertible when both scalar maps have invertible ring
mates. -/
theorem relativeComparison_isIso : IsIso (relativeComparison F S B φ M W n R T ψ a b sq) := by
  let i := tensorExteriorImage F S B φ e he M W n
  let k := i.restrictScalars ψ a b sq
  let z := (restrict R S a).obj (tensor S M (exterior S W n))
  let j := nativeImage F R T ψ d hd z
  have h := j.adjoint_isIso (nativeImage_map F R T ψ d hd z) k
  change IsIso (((moduleAdjunction F R T ψ).homEquiv z _).symm (SectionMaps.restrictPush (G := F)
    (φ := φ) ψ a b sq (M := tensor S M (exterior S W n))
    (P := tensor B ((L).obj M) (exterior B ((L).obj W) n)) (tensorExteriorPush F S B φ M W n)))
  rw [← tensorExteriorImage_map F S B φ e he M W n]
  exact h
end SheafOfModules.InverseImage
