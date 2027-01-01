/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.WittDiscTorsorModels

/-!
# Restriction of actions on slice sites

A map between representables changes the structure arrow of a test without changing its domain.
Writing restriction in this form makes it strictly compatible with pointwise composition. On a
represented morphism it is definitionally the original action pullback.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.WittFramedTorsorRestriction

open _root_.CategoryTheory _root_.AlgebraicGeometry WittDiscTorsorModels Opposite
open MathlibExt.CategoryTheory.SheafTorsorGroupoids

variable {B : Type} [CommRing B] {X Y Z : Over (Spec (.of B))}

/-- Apply a transformation between representables to the structure map of each test. -/
def siteMap (r : yoneda.obj Y ⟶ yoneda.obj X) : Over Y ⥤ Over X where
  obj T := Over.mk (r.app (op T.left) T.hom)
  map {T U} f := Over.homMk f.left (by
    change f.left ≫ r.app (op U.left) U.hom = r.app (op T.left) T.hom
    rw [← Over.w f]
    exact (r.naturality_apply f.left.op U.hom).symm)

/-- The functor on slice sites is continuous: by Yoneda it is an ordinary postcomposition. -/
instance siteMapContinuous (r : yoneda.obj Y ⟶ yoneda.obj X) :
    (siteMap r).IsContinuous (topology B Y) (topology B X) := by
  obtain ⟨f, rfl⟩ := yoneda.map_surjective r
  exact inferInstanceAs ((Over.map f).IsContinuous (topology B Y) (topology B X))

variable (G : Over (Spec (.of B))) [GrpObj G]

/-- Restriction of an action along a morphism between the representable functors of two tests. -/
def restrictAction (r : yoneda.obj Y ⟶ yoneda.obj X) :
    Action (topology B X) (groupSheaf B G X) ⥤ Action (topology B Y) (groupSheaf B G Y) where
  obj P :=
    { sheaf := ((siteMap r).sheafPushforwardContinuous (Type 1) _ _).obj P.sheaf
      action := Functor.whiskerLeft (siteMap r).op P.action
      unit T x := P.unit ((siteMap r).op.obj T) x
      associative T x g h := P.associative ((siteMap r).op.obj T) x g h }
  map e := ⟨((siteMap r).sheafPushforwardContinuous (Type 1) _ _).map e.val,
    fun T x g ↦ e.property ((siteMap r).op.obj T) x g⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The equality of two test maps acts on sections by the corresponding change of test. -/
theorem restrictAction_congr_app {r s : yoneda.obj Y ⟶ yoneda.obj X} (h : r = s)
    (P : Action (topology B X) (groupSheaf B G X)) (T : (Over Y)ᵒᵖ) :
    ((eqToHom (congrArg (fun a ↦ (restrictAction G a).obj P) h)).val.hom.app T) =
      P.sheaf.obj.map (eqToHom (congrArg (fun a ↦ (siteMap a).obj T.unop) h.symm)).op := by
  subst s
  simp
  rfl

end MathlibExt.AlgebraicGeometry.WittFramedTorsorRestriction
