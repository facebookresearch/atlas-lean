/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.ModuleSheafTransfer.ScalarOperations

/-!
# Modules on inverse images of section carriers

Let `F` be a representably flat continuous functor of sites whose inverse image on type-valued
sheaves preserves finite products. Given an isomorphism from the inverse image of the source
ring `S` to the target ring `B`, the additive inverse image of an `S`-module is a sheaf of
`B`-modules: its sections carry the transported scalar action and its restrictions are semilinear.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open MathlibExt.CategoryTheory.RingedDerivedCoefficientOperations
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
local notation "PG" => pulledGroup (K := K) F S M
local notation "act" => wAct F S B e M
local notation "gadd" => wGroupAdd (K := K) F S M

/-- The module over each target section ring obtained from the transported action and addition. -/
@[instance_reducible] def moduleSection (V : Dᵒᵖ) : Module ((moduleRing B).obj.obj V)
    ((PG).obj.obj V) where
  smul r m := (pulledAct F S B e M).hom.app V (r, m)
  one_smul m := by
    let y := Word.var mj
    exact Word.evalEq ((act).binary (wOne F S B e mj) y) y
      (fun U x => one_smul ((moduleRing S).obj.obj U) (show M.val.obj U from x)) V m
  mul_smul r s m := by
    let k := (rj).prod mj
    let a := Word.fst rj k
    let b := (Word.fst rj mj).comp (Word.snd rj k)
    let y := (Word.snd rj mj).comp (Word.snd rj k)
    exact Word.evalEq ((act).binary ((wRingMul F S B e).binary a b) y)
      ((act).binary a ((act).binary b y)) (fun U x => mul_smul
        (show (moduleRing S).obj.obj U from x.1) (show (moduleRing S).obj.obj U from x.2.1)
        (show M.val.obj U from x.2.2)) V (r, s, m)
  smul_zero r := by
    exact Word.evalEq ((act).binary (Word.var rj) (wMZero (K := K) F S M rj)) (wMZero F S M rj)
      (fun U x => show (show (moduleRing S).obj.obj U from x) • (0 : M.val.obj U) = 0 from
        smul_zero _) V r
  smul_add r m n := by
    let k := (mj).prod mj
    let a := Word.fst rj k
    let y := (Word.fst mj mj).comp (Word.snd rj k)
    let z := (Word.snd mj mj).comp (Word.snd rj k)
    exact Word.evalEq ((act).binary a ((gadd).binary y z))
      ((gadd).binary ((act).binary a y) ((act).binary a z)) (fun U x => smul_add
        (show (moduleRing S).obj.obj U from x.1) (show M.val.obj U from x.2.1)
        (show M.val.obj U from x.2.2)) V (r, m, n)
  zero_smul m := by
    exact Word.evalEq ((act).binary (wRZero F S B e mj) (Word.var mj)) (wMZero F S M mj)
      (fun U x => zero_smul ((moduleRing S).obj.obj U) (show M.val.obj U from x)) V m
  add_smul r s m := by
    let k := (rj).prod mj
    let a := Word.fst rj k
    let b := (Word.fst rj mj).comp (Word.snd rj k)
    let y := (Word.snd rj mj).comp (Word.snd rj k)
    exact Word.evalEq ((act).binary ((wRingAdd F S B e).binary a b) y)
      ((gadd).binary ((act).binary a y) ((act).binary b y)) (fun U x => add_smul
        (show (moduleRing S).obj.obj U from x.1) (show (moduleRing S).obj.obj U from x.2.1)
        (show M.val.obj U from x.2.2)) V (r, s, m)

/-- The sheaf of target modules built on the additive inverse image with its transported action.
-/
def moduleModel : Modules B := by
  letI modSection (V : Dᵒᵖ) : Module ((moduleRing B).obj.obj V) ((PG).obj.obj V) :=
    moduleSection F S B e M V
  let N := PresheafOfModules.ofPresheaf (R := (moduleRing B).obj) (PG).obj
    (fun {U V} f r m => congrArg (fun k : (B.obj.obj U × (PG).obj.obj U : Type 1) ⟶
      (show Type 1 from (PG).obj.obj V) => k (r, m)) ((pulledAct F S B e M).hom.naturality f).symm)
  exact ⟨N, (PG).property⟩

end SheafOfModules.InverseImage
