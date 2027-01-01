/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.ModuleSheafTransfer.ModuleOperations

/-!
# Transport of bilinearity

Assume inverse image on type-valued sheaves preserves finite products. For presented rings and
modules, a map on the two target carriers is bilinear on every section module if its values on
the units agree with a bilinear operation on source sections.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open MathlibExt.CategoryTheory.RingedDerivedCoefficientOperations
open MathlibExt.CategoryTheory.NativeRingInverseImages
@[expose] public noncomputable section
namespace SheafOfModules.InverseImage
open SheafOfModules.InverseImage
variable {C D : Type 1} [Category.{0} C] [Category.{1} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} {F : C ⥤ D} [F.IsContinuous J K]
  [PreservesFiniteProducts (F.sheafPullback (Type 1) J K)]
  {S : Sheaf J CommRingCat.{1}} {B : Sheaf K CommRingCat.{1}}
  {φ : S ⟶ (F.sheafPushforwardContinuous CommRingCat.{1} J K).obj B}
  {M N H : Modules S} {P Q T : Modules B}
  (rj : RingImage φ) (j : ModuleImage F S B φ M P) (k : ModuleImage F S B φ N Q)
      (h : ModuleImage F S B φ H T)

attribute [local instance] SectionMaps.sectionModule

variable (s : ∀ U, M.val.obj U →ₗ[S.obj.obj U] N.val.obj U →ₗ[S.obj.obj U] H.val.obj U)
  (b : (targetForget B).obj P ⊗ (targetForget B).obj Q ⟶ (targetForget B).obj T)
  (hb : ∀ U (m : M.val.obj U) (n : N.val.obj U),
    b.hom.app (F.op.obj U) (j.pair.unit.hom.app U m, k.pair.unit.hom.app U n)
        = h.pair.unit.hom.app U (s U m n))

/-- A natural operation on two target module carriers is bilinear if its values on the units come
from a source bilinear operation. -/
def bilinearSection (V : Dᵒᵖ) : P.val.obj V →ₗ[B.obj.obj V]
    Q.val.obj V →ₗ[B.obj.obj V] T.val.obj V := by
  let op : Word (j.pair.prod k.pair) h.pair := ⟨fun U x => s U x.1 x.2, b, fun U x => hb U x.1 x.2⟩
  apply LinearMap.mk₂ (B.obj.obj V) (M := P.val.obj V) (Nₗ := Q.val.obj V) (Pₗ := T.val.obj V)
      (fun x y => b.hom.app V (x, y))
  · intro x x' y
    let jk := j.pair.prod k.pair
    let X := Word.fst j.pair jk
    let X' := (Word.fst j.pair k.pair).comp (Word.snd j.pair jk)
    let Y := (Word.snd j.pair k.pair).comp (Word.snd j.pair jk)
    exact Word.evalEq (op.binary (j.addWord.binary X X') Y)
      (h.addWord.binary (op.binary X Y) (op.binary X' Y))
      (fun U z => DFunLike.congr_fun ((s U).map_add z.1 z.2.1) z.2.2) V (x, x', y)
  · intro r x y
    let jk := j.pair.prod k.pair
    let R := Word.fst rj.pair jk
    let X := (Word.fst j.pair k.pair).comp (Word.snd rj.pair jk)
    let Y := (Word.snd j.pair k.pair).comp (Word.snd rj.pair jk)
    exact Word.evalEq (op.binary ((j.smulWord rj).binary R X) Y)
      ((h.smulWord rj).binary R (op.binary X Y))
      (fun U z => DFunLike.congr_fun ((s U).map_smul z.1 z.2.1) z.2.2) V (r, x, y)
  · intro x y y'
    let kk := k.pair.prod k.pair
    let X := Word.fst j.pair kk
    let Y := (Word.fst k.pair k.pair).comp (Word.snd j.pair kk)
    let Y' := (Word.snd k.pair k.pair).comp (Word.snd j.pair kk)
    exact Word.evalEq (op.binary X (k.addWord.binary Y Y'))
      (h.addWord.binary (op.binary X Y) (op.binary X Y'))
      (fun U z => (s U z.1).map_add z.2.1 z.2.2) V (x, y, y')
  · intro r x y
    let jk := j.pair.prod k.pair
    let R := Word.fst rj.pair jk
    let X := (Word.fst j.pair k.pair).comp (Word.snd rj.pair jk)
    let Y := (Word.snd j.pair k.pair).comp (Word.snd rj.pair jk)
    exact Word.evalEq (op.binary X ((k.smulWord rj).binary R Y))
      ((h.smulWord rj).binary R (op.binary X Y))
      (fun U z => (s U z.2.1).map_smul z.1 z.2.2) V (r, x, y)

end SheafOfModules.InverseImage
