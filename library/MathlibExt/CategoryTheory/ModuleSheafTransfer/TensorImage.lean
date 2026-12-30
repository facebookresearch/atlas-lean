/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.ModuleSheafTransfer.GeneratorCriterion
public import MathlibExt.CategoryTheory.ModuleSheafTransfer.BilinearSection
public import MathlibExt.CategoryTheory.ModuleSheafTransfer.TensorTransfer

/-!
# Inverse images of sheaf tensor products

Assume inverse image on type-valued sheaves preserves finite products. Given presentations of
the scalar ring, two modules, and the native pullback of their source tensor, the tensor of the
two target modules presents the inverse image of the source tensor. Its unit sends a pure tensor
to the pure tensor of the component units.
-/

open CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory
open MathlibExt.CategoryTheory.RingedDerivedCoefficientOperations
open MathlibExt.CategoryTheory.NativeRingInverseImages
open MathlibExt.CategoryTheory.RingSheafModuleTensors
@[expose] public noncomputable section
namespace SheafOfModules.InverseImage

universe v
open SheafOfModules.InverseImage
namespace Tensor
variable {C : Type 1} [Category.{v} C] [UnivLE.{max 1 v, 1}] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{1}] [J.WEqualsLocallyBijective AddCommGrpCat.{1}]

/-- Pairs of sections generate the sheaf tensor product. -/
def generators (S : Sheaf J CommRingCat.{1}) (M N : Modules S) :
    Generators S (tensor S M N) (car S M ⊗ car S N) :=
  ⟨gen S M N, fun a b h => hom_ext S M N _ a b fun U x y => h U (x, y)⟩
end Tensor

variable {C D : Type 1} [Category.{0} C] [Category.{1} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} {F : C ⥤ D} [F.IsContinuous J K]
  [PreservesFiniteProducts (F.sheafPullback (Type 1) J K)]
  [HasSheafify J AddCommGrpCat.{1}] [J.WEqualsLocallyBijective AddCommGrpCat.{1}]
  [HasSheafify K AddCommGrpCat.{1}] [K.WEqualsLocallyBijective AddCommGrpCat.{1}]
  {S : Sheaf J CommRingCat.{1}} {B : Sheaf K CommRingCat.{1}}
  {φ : S ⟶ (F.sheafPushforwardContinuous CommRingCat.{1} J K).obj B}
  [(modulePushforward F S B φ).IsRightAdjoint]
  {M N : Modules S} {P Q : Modules B} (rj : RingImage φ)
  (j : ModuleImage F S B φ M P) (k : ModuleImage F S B φ N Q)
local notation "I" => j.pair.prod k.pair
local notation "St" => tensor S M N
local notation "Bt" => tensor B P Q
local notation "L" => modulePullback F S B φ
variable (t : ModuleImage F S B φ (tensor S M N) ((modulePullback F S B φ).obj (tensor S M N)))
  (ht : t.map = (moduleAdjunction F S B φ).unit.app (tensor S M N))

/-- Lift the original pure-tensor operation into the inverse image of the tensor product. -/
def tensorBackGen : Tensor.car B P ⊗ Tensor.car B Q ⟶ Tensor.car B ((L).obj St) :=
  (I).extend (Tensor.gen S M N ≫ t.pair.unit)

/-- Descend the transported bilinear operation to a map out of the target tensor product. -/
def tensorBack : Bt ⟶ (L).obj St := by
  let a := tensorBackGen j k t
  let s := Tensor.bilin S M N
  let h := fun U (x : M.val.obj U) (y : N.val.obj U) =>
    (I).extend_unit (Tensor.gen S M N ≫ t.pair.unit) U (x, y)
  let β := bilinearSection rj j k t s a h
  exact Tensor.desc B P Q ((L).obj St) a β (fun _ _ _ => rfl)

/-- On pure tensors the reverse comparison is the transported generating operation. -/
theorem tensorBack_gen (V : Dᵒᵖ) (x : P.val.obj V) (y : Q.val.obj V) :
    ((tensorBack rj j k t).val.app V).hom (generator B P Q V x y) = (tensorBackGen j k t).hom.app V
        (x, y) := by
  let a := tensorBackGen j k t
  let h := fun U (m : M.val.obj U) (n : N.val.obj U) => (I).extend_unit (Tensor.gen S M N
      ≫ t.pair.unit) U (m, n)
  let β := bilinearSection rj j k t (Tensor.bilin S M N) a h
  exact Tensor.desc_gen B P Q _ a β (fun _ _ _ => rfl) V x y

/-- The tensor product of two presented modules presents the inverse image of their tensor
product. -/
def tensorImage : ModuleImage F S B φ St Bt := by
  let u := SectionMaps.tensorPush (G := F) (φ := φ) (M := M) (N := N) (P := P) (Q := Q) j.map k.map
  apply imageOfMate u t ht
  apply isoOnGenerators (I) (Tensor.generators S M N) (Tensor.generators B P Q) u _
      (tensorBack rj j k t)
  · intro U v
    refine (tensorBack_gen rj j k t _ _ _).trans ?_
    refine ((I).extend_unit (Tensor.gen S M N ≫ t.pair.unit) U v).trans ?_
    exact (t.fac U _).trans (congrArg (fun f : St ⟶ _ => (f.val.app U).hom
        (generator S M N U v.1 v.2)) ht)
  · intro U v
    exact (SectionMaps.tensorPush_unit (G := F) (φ := φ) (M := M) (N := N) (P := P) (Q := Q)
      j.map k.map U v.1 v.2).trans
      (congrArg₂ (generator B P Q (F.op.obj U)) (j.fac U v.1).symm (k.fac U v.2).symm)

end SheafOfModules.InverseImage
