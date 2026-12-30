/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.ModuleSheafTransfer.TupleOperations

/-!
# Transport of alternating multilinear operations

Assume inverse image on type-valued sheaves preserves finite products. For presented rings and
modules, a map on target tuples of length `n` is alternating and multilinear on every section
module if its values on the units agree with an alternating multilinear operation on source
sections.
-/

open CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory
open MathlibExt.CategoryTheory.RingedDerivedCoefficientOperations
@[expose] public noncomputable section
namespace SheafOfModules.InverseImage
open SheafOfModules.InverseImage
variable {C D : Type 1} [Category.{0} C] [Category.{1} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} {F : C ⥤ D} [F.IsContinuous J K]
  [PreservesFiniteProducts (F.sheafPullback (Type 1) J K)]
  {S : Sheaf J CommRingCat.{1}} {B : Sheaf K CommRingCat.{1}}
  {φ : S ⟶ (F.sheafPushforwardContinuous CommRingCat.{1} J K).obj B}
  {M H : Modules S} {P T : Modules B} (r : RingImage φ) (j : ModuleImage F S B φ M P)
  (h : ModuleImage F S B φ H T) (n : ℕ)
attribute [local instance] SectionMaps.sectionModule

/-- The constant zero vector in a presented module, normalized on all source sections. -/
def ModuleImage.zeroWord {X : Sheaf J (Type 1)} {Y : Sheaf K (Type 1)}
    (h : ModuleImage F S B φ H T) (c : UnitPair F X Y) : Word c h.pair where
  src U _ := (0 : H.val.obj U)
  tgt := ObjectProperty.homMk { app V := ↾fun _ => (0 : T.val.obj V)
                                naturality {_ _} f := ConcreteCategory.hom_ext _ _ fun _ =>
                                    (T.val.map f).hom.map_zero.symm }
  fac U _ := ((h.map.val.app U).hom.map_zero.symm).trans (h.fac U 0).symm

variable (s : ∀ U, (M.val.obj U) [⋀^Fin n]→ₗ[S.obj.obj U] (H.val.obj U))
  (b : Tuples.vec ((targetForget B).obj P) n ⟶ (targetForget B).obj T)
  (hb : ∀ U (x : Fin n → M.val.obj U), b.hom.app (F.op.obj U)
      ((Tuples.pair j.pair n).unit.hom.app U x) =
    h.pair.unit.hom.app U (s U x))

/-- The extension of a normalized alternating multilinear operation is alternating and multilinear
on all target sections. -/
def alternatingSection (V : Dᵒᵖ) : (P.val.obj V) [⋀^Fin n]→ₗ[B.obj.obj V] (T.val.obj V) := by
  let p := Tuples.pair j.pair n
  let op : Word p h.pair := ⟨fun U x => s U x, b, hb⟩
  refine { toFun := fun v => b.hom.app V v, map_update_add' := ?_, map_update_smul'
      := ?_, map_eq_zero_of_eq' := ?_ }
  · intro dec v i x y
    let up := Tuples.update j.pair i
    let k := j.pair.prod j.pair
    let vs := Word.fst p k
    let X := (Word.fst j.pair j.pair).comp (Word.snd p k)
    let Y := (Word.snd j.pair j.pair).comp (Word.snd p k)
    exact Word.evalEq (op.comp (up.binary vs (j.addWord.binary X Y)))
      (h.addWord.binary (op.comp (up.binary vs X)) (op.comp (up.binary vs Y)))
      (fun U z => (s U).map_update_add _ i z.2.1 z.2.2) V (v, x, y)
  · intro dec v i a x
    let up := Tuples.update j.pair i
    let k := r.pair.prod j.pair
    let vs := Word.fst p k
    let R := (Word.fst r.pair j.pair).comp (Word.snd p k)
    let X := (Word.snd r.pair j.pair).comp (Word.snd p k)
    exact Word.evalEq (op.comp (up.binary vs ((j.smulWord r).binary R X)))
      ((h.smulWord r).binary R (op.comp (up.binary vs X)))
      (fun U z => (s U).map_update_smul _ i z.2.1 z.2.2) V (v, a, x)
  · intro v i k heq hne
    let up := Tuples.update j.pair i
    let dup := up.binary (Word.var p) (Tuples.getWord j.pair k)
    have hv : Function.update v i (v k) = v := heq ▸ Function.update_eq_self i v
    refine (congrArg (fun y => b.hom.app V y) hv.symm).trans ?_
    exact Word.evalEq (op.comp dup) (h.zeroWord p)
      (fun U z => (s U).map_update_self z hne) V v

end SheafOfModules.InverseImage
