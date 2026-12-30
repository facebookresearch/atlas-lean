/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.AddCommGrpYonedaProduct
import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# Tests for the product comparison of additive Yoneda presheaves

The native Cartesian tensor of two integer group objects represents pairs of integer-valued
maps. The stages `Bool` and `Fin 3` are related by a nonconstant restriction map.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory Opposite
open scoped CategoryTheory.AddMonObj

private abbrev Z : Type := ℤ

private instance : AddGrpObj Z where
  zero := ↾fun _ ↦ 0
  add := ↾fun p ↦ p.1 + p.2
  neg := ↾fun x ↦ -x
  zero_add := by ext p; exact _root_.zero_add p.2
  add_zero := by ext p; exact _root_.add_zero p.1
  add_assoc := by ext p; exact _root_.add_assoc p.1.1 p.1.2 p.2
  left_neg := by ext x; exact neg_add_cancel x
  right_neg := by ext x; exact add_neg_cancel x

private instance : IsCommAddMonObj Z where
  add_comm := by ext p; exact _root_.add_comm p.2 p.1

private abbrev YZ := yonedaAddCommGrpObj Z

private abbrev YPair := yonedaAddCommGrpObj (Z ⊗ Z)

private abbrev compare : YPair ≅ YZ ⨯ YZ :=
  yonedaAddCommGrpObjProductIso (fst Z Z) (snd Z Z) (tensorProductIsBinaryProduct Z Z)

private def pairAtBool : Bool ⟶ Z ⊗ Z := ↾fun b ↦ if b then (3, -7) else (2, 5)

private def stageMap : Fin 3 ⟶ Bool := ↾fun i ↦ i = 1

private abbrev p₁ : YZ ⨯ YZ ⟶ YZ := prod.fst

private abbrev p₂ : YZ ⨯ YZ ⟶ YZ := prod.snd

-- The projections at the first stage select distinct nonzero coordinates.
example : (show Bool ⟶ Z from p₁.app (op Bool) (compare.hom.app (op Bool) pairAtBool)) false = 2 ∧
    (show Bool ⟶ Z from p₂.app (op Bool) (compare.hom.app (op Bool) pairAtBool)) false = 5 := by
  have h := yonedaAddCommGrpObjProductIso_hom_app (fst Z Z) (snd Z Z)
    (tensorProductIsBinaryProduct Z Z) (op Bool) pairAtBool
  exact ⟨congrArg (fun f : Bool ⟶ Z ↦ f false) h.1,
    congrArg (fun f : Bool ⟶ Z ↦ f false) h.2⟩

-- Evaluate the two naturality paths at a nonidentity map, then read the second stage's entries.
example :
    let z := (YZ ⨯ YZ).map stageMap.op (compare.hom.app (op Bool) pairAtBool)
    z = compare.hom.app (op (Fin 3)) (stageMap ≫ pairAtBool) ∧
      (show Fin 3 ⟶ Z from p₁.app (op (Fin 3)) z) 1 = 3 ∧
      (show Fin 3 ⟶ Z from p₂.app (op (Fin 3)) z) 1 = -7 := by
  dsimp only
  have h := congrArg (fun f : YPair.obj (op Bool) ⟶ (YZ ⨯ YZ).obj (op (Fin 3)) ↦ f pairAtBool)
    (compare.hom.naturality stageMap.op)
  have hp := yonedaAddCommGrpObjProductIso_hom_app (fst Z Z) (snd Z Z)
    (tensorProductIsBinaryProduct Z Z) (op (Fin 3)) (stageMap ≫ pairAtBool)
  refine ⟨h.symm, ?_, ?_⟩
  · exact (congrArg (fun z ↦ (show Fin 3 ⟶ Z from p₁.app (op (Fin 3)) z) 1) h.symm).trans
      (congrArg (fun f : Fin 3 ⟶ Z ↦ f 1) hp.1)
  · exact (congrArg (fun z ↦ (show Fin 3 ⟶ Z from p₂.app (op (Fin 3)) z) 1) h.symm).trans
      (congrArg (fun f : Fin 3 ⟶ Z ↦ f 1) hp.2)

-- The inverse commutes with the stage map and recovers the original pair of functions.
example : compare.inv.app (op (Fin 3))
      ((YZ ⨯ YZ).map stageMap.op (compare.hom.app (op Bool) pairAtBool)) =
    stageMap ≫ pairAtBool := by
  have h := congrArg (fun f : (YZ ⨯ YZ).obj (op Bool) ⟶ YPair.obj (op (Fin 3)) ↦
      f (compare.hom.app (op Bool) pairAtBool)) (compare.inv.naturality stageMap.op)
  have hi : compare.inv.app (op Bool) (compare.hom.app (op Bool) pairAtBool) = pairAtBool :=
    congrArg (fun f : YPair.obj (op Bool) ⟶ YPair.obj (op Bool) ↦ f pairAtBool)
      (compare.app (op Bool)).hom_inv_id
  exact h.trans (congrArg (fun z : YPair.obj (op Bool) ↦ YPair.map stageMap.op z) hi)

-- The inverse at the second stage is the pair lift with the two actual coordinates.
example : compare.inv.app (op (Fin 3)) (compare.hom.app (op (Fin 3)) (stageMap ≫ pairAtBool)) =
    lift ((stageMap ≫ pairAtBool) ≫ fst Z Z) ((stageMap ≫ pairAtBool) ≫ snd Z Z) := by
  let z := stageMap ≫ pairAtBool
  have hp := yonedaAddCommGrpObjProductIso_hom_app (fst Z Z) (snd Z Z)
    (tensorProductIsBinaryProduct Z Z) (op (Fin 3)) z
  have hi := yonedaAddCommGrpObjProductIso_inv_app (fst Z Z) (snd Z Z)
    (tensorProductIsBinaryProduct Z Z) (op (Fin 3)) (compare.hom.app (op (Fin 3)) z)
  exact hi.trans (congrArg₂ (fun f g ↦ lift f g) hp.1 hp.2)
