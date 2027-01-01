/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Shift.SingleFunctorsLift
public import Mathlib.CategoryTheory.Shift.ShiftedHom

/-!
# The inverse projection law for the native singleton lift

The native singleton lift has a projection law for its forward shift
isomorphism. The inverse is the original inverse shift conjugated by the
two supplied native lift charts. This follows from the existing
`liftPostcompIso` and preserves the actual lift data.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Functor

universe uC vC uD vD uE vE uM

namespace CategoryTheory.SingleFunctors

variable {C : Type uC} [Category.{vC} C]
  {D : Type uD} [Category.{vD} D]
  {E : Type uE} [Category.{vE} E]
  {M : Type uM} [AddMonoid M] [HasShift D M] [HasShift E M]
  (F : SingleFunctors C E M) (G : D ⥤ E) [G.CommShift M] [G.Full] [G.Faithful]
  (Φ : M → C ⥤ D) (hΦ : ∀ a, Φ a ⋙ G ≅ F.functor a)

/-- The inverse native lift shift is the original inverse singleton shift
with the actual two lift charts, after mapping as a shifted morphism. -/
@[reassoc]
theorem map_lift_shiftIso_inv_app (m a b : M) (hab : m + a = b) (X : C) :
    ShiftedHom.map (((lift F G Φ hΦ).shiftIso m a b hab).inv.app X) G =
      (hΦ a).hom.app X ≫ (F.shiftIso m a b hab).inv.app X ≫
        ((hΦ b).inv.app X)⟦m⟧' := by
  let L := lift F G Φ hΦ
  let e : L.postcomp G ≅ F := liftPostcompIso F G Φ hΦ
  let A := G.obj ((Φ a).obj X)
  let B := G.obj ((Φ b).obj X)
  let A' := (F.functor a).obj X
  let B' := (F.functor b).obj X
  let u : B⟦m⟧ ≅ A := ((L.postcomp G).shiftIso m a b hab).app X
  let v : B'⟦m⟧ ≅ A' := (F.shiftIso m a b hab).app X
  let α : A ≅ A' := (hΦ a).app X
  let β : B⟦m⟧ ≅ B'⟦m⟧ := (CategoryTheory.shiftFunctor E m).mapIso ((hΦ b).app X)
  have hc : u.hom ≫ α.hom = β.hom ≫ v.hom :=
    congr_app (e.hom.comm m a b hab) X
  have hs : ((L.postcomp G).shiftIso m a b hab).inv.app X =
      ShiftedHom.map ((L.shiftIso m a b hab).inv.app X) G := by
    simp only [postcomp_shiftIso_inv_app, ShiftedHom.map]
  have hInv : u.inv = α.hom ≫ v.inv ≫ β.inv := by
    apply (cancel_epi u.hom).1
    have hComm : u.hom ≫ α.hom ≫ v.inv ≫ β.inv = (β.hom ≫ v.hom) ≫ v.inv ≫ β.inv :=
      Eq.trans (Category.assoc u.hom α.hom (v.inv ≫ β.inv)).symm
        (congrArg (fun k : B⟦m⟧ ⟶ A' => k ≫ v.inv ≫ β.inv) hc)
    have hCancel : (β.hom ≫ v.hom) ≫ v.inv ≫ β.inv = 𝟙 (B⟦m⟧) :=
      Eq.trans (Category.assoc β.hom v.hom (v.inv ≫ β.inv))
        (Eq.trans (congrArg (fun k : B'⟦m⟧ ⟶ B⟦m⟧ => β.hom ≫ k)
          (v.hom_inv_id_assoc β.inv)) β.hom_inv_id)
    exact Eq.trans u.hom_inv_id (Eq.trans hComm hCancel).symm
  change ShiftedHom.map ((L.shiftIso m a b hab).inv.app X) G = α.hom ≫ v.inv ≫ β.inv
  exact Eq.trans hs.symm hInv

end CategoryTheory.SingleFunctors
