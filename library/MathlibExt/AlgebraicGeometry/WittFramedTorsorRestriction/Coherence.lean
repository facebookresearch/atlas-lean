/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.WittFramedTorsorRestriction.Frame

/-!
# Identity and composition of framed restrictions

The identifications on the two slice sites give the fibre comparisons for the identity square
and for two successive squares.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.WittFramedTorsorRestriction

open _root_.CategoryTheory _root_.AlgebraicGeometry WittDiscTorsorModels
open MathlibExt.CategoryTheory.FramedFibre

variable {B : Type} [CommRing B] (G : Over (Spec (.of B))) [GrpObj G]
  {X Y Z A C D : Over (Spec (.of B))} (a : A ⟶ X) (b : C ⟶ Y) (d : D ⟶ Z)

/-- Successive framed restrictions are isomorphic to restriction along the outer rectangle. -/
def restrictFramedComp (i : yoneda.obj Y ⟶ yoneda.obj X) (t : yoneda.obj C ⟶ yoneda.obj A)
    (j : yoneda.obj Z ⟶ yoneda.obj Y) (u : yoneda.obj D ⟶ yoneda.obj C)
    (w : yoneda.map b ≫ i = t ≫ yoneda.map a) (v : yoneda.map d ≫ j = u ≫ yoneda.map b)
    (wv : yoneda.map d ≫ (j ≫ i) = (u ≫ t) ≫ yoneda.map a) :
    restrictFramed G a b i t w ⋙ restrictFramed G b d j u v ≅
      restrictFramed G a d (j ≫ i) (u ≫ t) wv :=
  mapCompOfEq (restrictTorsor G i) (restrictAction G t) (restrictTorsor G j) (restrictAction G u)
    (restrictTorsor G (j ≫ i)) (restrictAction G (u ≫ t)) rfl rfl
    (torsorSquare G a b i t w) (torsorSquare G b d j u v) (torsorSquare G a d _ _ wv)
    (rfl : (restrictAction G t).obj (regularAction B G A) = regularAction B G C)
    (rfl : (restrictAction G u).obj (regularAction B G C) = regularAction B G D) rfl

end MathlibExt.AlgebraicGeometry.WittFramedTorsorRestriction
