/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.WittFramedTorsorRestriction.Coherence

/-!
# Identifying the maps of identity and composite squares

These comparisons allow the horizontal maps of the square to be given by a functor which
preserves identity and composition propositionally.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.WittFramedTorsorRestriction

open _root_.CategoryTheory _root_.AlgebraicGeometry

variable {B : Type} [CommRing B] (G : Over (Spec (.of B))) [GrpObj G]
  {X Y Z A C D : Over (Spec (.of B))} (a : A ⟶ X) (b : C ⟶ Y) (d : D ⟶ Z)

/-- The identity comparison for maps identified with the two identity transformations. -/
def framedIdOfEq {i : yoneda.obj X ⟶ yoneda.obj X} {t : yoneda.obj A ⟶ yoneda.obj A}
    (w : yoneda.map a ≫ i = t ≫ yoneda.map a) (hi : i = 𝟙 _) (ht : t = 𝟙 _) :
    restrictFramed G a a i t w ≅ 𝟭 _ := by
  subst i t
  exact restrictFramedId G a

/-- The composition comparison for maps identified with the two composite transformations. -/
def framedCompOfEq {i : yoneda.obj Y ⟶ yoneda.obj X} {t : yoneda.obj C ⟶ yoneda.obj A}
    {j : yoneda.obj Z ⟶ yoneda.obj Y} {u : yoneda.obj D ⟶ yoneda.obj C}
    {ij : yoneda.obj Z ⟶ yoneda.obj X} {tu : yoneda.obj D ⟶ yoneda.obj A}
    (w : yoneda.map b ≫ i = t ≫ yoneda.map a) (v : yoneda.map d ≫ j = u ≫ yoneda.map b)
    (wv : yoneda.map d ≫ ij = tu ≫ yoneda.map a) (hi : ij = j ≫ i) (ht : tu = u ≫ t) :
    restrictFramed G a b i t w ⋙ restrictFramed G b d j u v ≅ restrictFramed G a d ij tu wv := by
  subst ij tu
  exact restrictFramedComp G a b d i t j u w v wv

end MathlibExt.AlgebraicGeometry.WittFramedTorsorRestriction
