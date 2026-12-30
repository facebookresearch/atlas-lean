/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.FramePreservingFunctorModels

/-!
# Checking a framing square on objects

Naturality is already part of the input isomorphisms. To construct a frame-preserving functor
it suffices to check the compatibility equation on each object.
-/

@[expose] public section

namespace MathlibExt.CategoryTheory.FramePreservingFunctorModels.FrameMap

open _root_.CategoryTheory

universe uA uB uC uD uX uY vA vB vC vD vX vY
variable {A : Type uA} [Category.{vA} A] {B : Type uB} [Category.{vB} B]
  {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
  {X : Type uX} [Category.{vX} X] {Y : Type uY} [Category.{vY} Y]

/-- Assemble a framed map from the componentwise commuting squares. -/
def ofComponents {i : A ⥤ B} {r : A ⥤ C} {s : B ⥤ D} {t : C ⥤ D}
    {square : i ⋙ s ≅ r ⋙ t} {x : X ⥤ A} {y : Y ⥤ B} {tx : X ⥤ C} {ty : Y ⥤ D} {z : X ⥤ D}
    {fx : x ⋙ r ≅ tx} {fy : y ⋙ s ≅ ty} {reg : tx ⋙ t ≅ z} {target : ∀ F : X ⥤ Y, F ⋙ ty ≅ z}
    (F : X ⥤ Y) (act : F ⋙ y ≅ x ⋙ i)
    (w : ∀ P, fy.hom.app (F.obj P) ≫ (target F).hom.app P =
      s.map (act.hom.app P) ≫ square.hom.app (x.obj P) ≫ t.map (fx.hom.app P) ≫ reg.hom.app P) :
    FrameMap i r s t square x y tx ty z fx fy reg target where
  functor := F
  onActions := act
  onFrames := by
    apply NatTrans.ext
    funext P
    simpa only [NatTrans.comp_app, Functor.associator_hom_app, Functor.associator_inv_app,
      Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app,
      Functor.whiskerRight_app, Category.id_comp] using w P

/-- Replacing the regular comparison by an equal one leaves the framed functor unchanged. -/
def withRegular {i : A ⥤ B} {r : A ⥤ C} {s : B ⥤ D} {t : C ⥤ D}
    {square : i ⋙ s ≅ r ⋙ t} {x : X ⥤ A} {y : Y ⥤ B} {tx : X ⥤ C} {ty : Y ⥤ D} {z : X ⥤ D}
    {fx : x ⋙ r ≅ tx} {fy : y ⋙ s ≅ ty} {reg reg' : tx ⋙ t ≅ z}
    {target : ∀ F : X ⥤ Y, F ⋙ ty ≅ z} (M : FrameMap i r s t square x y tx ty z fx fy reg target)
    (h : reg = reg') : FrameMap i r s t square x y tx ty z fx fy reg' target where
  functor := M.functor
  onActions := M.onActions
  onFrames := by subst reg'; exact M.onFrames

end MathlibExt.CategoryTheory.FramePreservingFunctorModels.FrameMap
