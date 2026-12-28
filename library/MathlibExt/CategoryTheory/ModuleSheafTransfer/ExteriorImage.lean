/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.ModuleSheafTransfer.ExteriorPresentation
public import MathlibExt.CategoryTheory.ModuleSheafTransfer.AlternatingSection

/-!
# Inverse images of sheaf exterior powers

Assume inverse image on type-valued sheaves preserves finite products. Given presentations of
the scalar ring, a module, and the native pullback of its exterior power in degree `n`, the
degree-`n` exterior power of the target module presents the inverse image of the source exterior
power. Its unit sends a wedge to the wedge of the component units.
-/

open CategoryTheory CategoryTheory.Limits Opposite
open MathlibExt.CategoryTheory.RingedDerivedCoefficientOperations
open MathlibExt.CategoryTheory.NativeRingInverseImages
open MathlibExt.CategoryTheory.RingSheafModuleTensors
@[expose] public noncomputable section
namespace SheafOfModules.InverseImage
open SheafOfModules.InverseImage
variable {C D : Type 1} [Category.{0} C] [Category.{1} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} {F : C ⥤ D} [F.IsContinuous J K]
  [PreservesFiniteProducts (F.sheafPullback (Type 1) J K)]
  [HasSheafify J AddCommGrpCat.{1}] [J.WEqualsLocallyBijective AddCommGrpCat.{1}]
  [HasSheafify K AddCommGrpCat.{1}] [K.WEqualsLocallyBijective AddCommGrpCat.{1}]
  {S : Sheaf J CommRingCat.{1}} {B : Sheaf K CommRingCat.{1}}
  {φ : S ⟶ (F.sheafPushforwardContinuous CommRingCat.{1} J K).obj B}
  [(modulePushforward F S B φ).IsRightAdjoint]
  {M : Modules S} {P : Modules B} (rj : RingImage φ) (j : ModuleImage F S B φ M P) (n : ℕ)
local notation "I" => Tuples.pair j.pair n
local notation "St" => exterior S M n
local notation "Bt" => exterior B P n
local notation "L" => modulePullback F S B φ
variable (t : ModuleImage F S B φ (exterior S M n) ((modulePullback F S B φ).obj (exterior S M n)))
  (ht : t.map = (moduleAdjunction F S B φ).unit.app (exterior S M n))

/-- The transported wedge operation into the inverse image of the exterior sheaf. -/
def exteriorBackGen : Tuples.vec (Tensor.car B P) n ⟶ Tensor.car B ((L).obj St) :=
  (I).extend (Exterior.gen S M n ≫ t.pair.unit)

/-- The reverse exterior comparison obtained from the transported alternating operation. -/
def exteriorBack : Bt ⟶ (L).obj St := by
  let a := exteriorBackGen j n t
  let h := fun U (v : Fin n → M.val.obj U) => (I).extend_unit (Exterior.gen S M n ≫ t.pair.unit) U v
  let β := alternatingSection rj j t n (Exterior.alt S M n) a h
  exact Exterior.desc B P n _ a β (fun _ _ => rfl)

/-- On wedges the reverse comparison agrees with the transported wedge operation. -/
theorem exteriorBack_gen (V : Dᵒᵖ) (v : Fin n → P.val.obj V) :
    ((exteriorBack rj j n t).val.app V).hom ((Exterior.gen B P n).hom.app V v) =
      (exteriorBackGen j n t).hom.app V v := by
  let a := exteriorBackGen j n t
  let h := fun U (v : Fin n → M.val.obj U) => (I).extend_unit (Exterior.gen S M n ≫ t.pair.unit) U v
  let β := alternatingSection rj j t n (Exterior.alt S M n) a h
  exact Exterior.desc_gen B P n _ a β (fun _ _ => rfl) V v

/-- The exterior power of a presented module presents the inverse image of its exterior power. -/
def exteriorImage : ModuleImage F S B φ St Bt := by
  let u := SectionMaps.wedgePush (G := F) (φ := φ) (M := M) (P := P) j.map n
  apply imageOfMate u t ht
  apply isoOnGenerators (I) (Exterior.generators S M n) (Exterior.generators B P n) u _
      (exteriorBack rj j n t)
  · intro U v
    refine (exteriorBack_gen rj j n t _ _).trans ?_
    refine ((I).extend_unit (Exterior.gen S M n ≫ t.pair.unit) U v).trans ?_
    exact (t.fac U _).trans (congrArg (fun f : St ⟶ _ => (f.val.app U).hom
        ((Exterior.gen S M n).hom.app U v)) ht)
  · intro U v
    refine (SectionMaps.wedgePush_unit (G := F) (φ := φ) (M := M) (P := P) j.map n U _).trans ?_
    refine (SectionMaps.wedgeSection_ι (G := F) (φ := φ) (M := M) (P := P) j.map n U v).trans ?_
    apply congrArg (fun v : Fin n → P.val.obj (F.op.obj U) => (Exterior.gen B P n).hom.app
        (F.op.obj U) v)
    exact (funext fun i => (j.fac U (v i)).symm).trans (Tuples.pair_unit j.pair n U v).symm
end SheafOfModules.InverseImage
