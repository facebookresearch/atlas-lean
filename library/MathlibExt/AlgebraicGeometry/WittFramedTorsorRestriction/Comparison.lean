/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.WittFramedTorsorRestriction.Slice

/-!
# The underlying sheaf comparison for a square of slice maps

Both the transported action and the native composite of sheaf isomorphisms use the map over the
base whose underlying test morphism is the identity.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.WittFramedTorsorRestriction

open _root_.CategoryTheory _root_.AlgebraicGeometry Opposite
open WittDiscTorsorModels MathlibExt.CategoryTheory.SheafTorsorGroupoids

variable {B : Type} [CommRing B] {X A Y C : Over (Spec (.of B))}
  (a : A ⟶ X) (b : C ⟶ Y) (i : Y ⟶ X) (t : C ⟶ A) (w : b ≫ i = t ≫ a)
  (G : Over (Spec (.of B))) [GrpObj G]

/-- The two composites restrict actions along equal maps of representables. -/
theorem squareEq (h : yoneda.map b ≫ yoneda.map i = yoneda.map t ≫ yoneda.map a) :
    actionPullback G i ⋙ actionPullback G b = actionPullback G a ⋙ actionPullback G t :=
  congrArg (restrictAction G) h

/-- The action isomorphism for two equal paths between tests. -/
def squareIso (h : yoneda.map b ≫ yoneda.map i = yoneda.map t ≫ yoneda.map a) :
    actionPullback G i ⋙ actionPullback G b ≅ actionPullback G a ⋙ actionPullback G t :=
  eqToIso (squareEq a b i t G h)

/-- Evaluate a functor equality on an action and forget equivariance. -/
private theorem underlyingApp {U : Type*} [Category* U]
    {F H : U ⥤ Action (topology B Y) (groupSheaf B G Y)} (e : F ≅ H) (q : F = H)
    (he : e = eqToIso q) (P : U) {m : (F.obj P).sheaf ⟶ (H.obj P).sheaf}
    (hm : (eqToHom (Functor.congr_obj q P)).val = m) : (e.hom.app P).val = m := by
  subst e
  rw [eqToIso.hom, eqToHom_app]
  exact hm

/-- Transport of actions around a square agrees on underlying sheaves with the native
comparison through pullback along each composite. -/
theorem square_hom (h : yoneda.map b ≫ yoneda.map i = yoneda.map t ≫ yoneda.map a)
    (e : actionPullback G i ⋙ actionPullback G b ≅ actionPullback G a ⋙ actionPullback G t)
    (he : e = squareIso a b i t G h) (P : Action (topology B X) (groupSheaf B G X)) :
    (e.hom.app P).val =
      (((baseTopology B).overMapPullbackComp (Type 1) b i).hom.app P.sheaf ≫
        ((baseTopology B).overMapPullbackCongr (Type 1) w).hom.app P.sheaf ≫
        ((baseTopology B).overMapPullbackComp (Type 1) t a).inv.app P.sheaf) := by
  refine underlyingApp G e (squareEq a b i t G h) he P ?_
  change (eqToHom (congrArg (fun r ↦ (restrictAction G r).obj P) h)).val = _
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext T
  rw [restrictAction_congr_app G h]
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    GrothendieckTopology.overMapPullbackComp_hom_app_hom_app,
    GrothendieckTopology.overMapPullbackCongr_hom_app_hom_app,
    GrothendieckTopology.overMapPullbackComp_inv_app_hom_app]
  let m := (Over.mapComp b i).hom.app T.unop
  let n := (Over.mapCongr (b ≫ i) (t ≫ a) w).inv.app T.unop
  let l := (Over.mapComp t a).inv.app T.unop
  calc
    _ = P.sheaf.obj.map (l ≫ n ≫ m).op := by
      apply congrArg P.sheaf.obj.map
      apply congrArg Quiver.Hom.op
      apply Over.OverMorphism.ext
      simp [l, n, m]
      rfl
    _ = _ := by
      simp only [op_comp, Functor.map_comp, Category.assoc, l, n, m]
      rfl

end MathlibExt.AlgebraicGeometry.WittFramedTorsorRestriction
