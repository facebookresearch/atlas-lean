/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.WittFramedTorsorRestriction.Fibre
public import MathlibExt.AlgebraicGeometry.WittFramedTorsorRestriction.Torsors

/-!
# Pullback of a framed torsor along a commutative square

Let `B` be a commutative ring and `G` a group object over `Spec B`. For maps `a : A ⟶ X` and
`b : C ⟶ Y` of schemes over `B`, a commuting square between their representable functors induces
a functor from `G`-torsors framed along `a` to those framed along `b`. The underlying action
restricts along the map from the representable of `Y` to that of `X`. The identity square induces
a functor naturally isomorphic to the identity.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.WittFramedTorsorRestriction

open _root_.CategoryTheory _root_.AlgebraicGeometry WittDiscTorsorModels
open MathlibExt.CategoryTheory.FramedFibre

variable {B : Type} [CommRing B] (G : Over (Spec (.of B))) [GrpObj G]
  {X Y A C : Over (Spec (.of B))} (a : A ⟶ X) (b : C ⟶ Y)
  (i : yoneda.obj Y ⟶ yoneda.obj X) (t : yoneda.obj C ⟶ yoneda.obj A)
  (w : yoneda.map b ≫ i = t ≫ yoneda.map a)

include w in
/-- Forgetting a restricted torsor and restricting it to the puncture sends its action around
   the same square as first restricting to the puncture and then changing base. -/
theorem torsorSquare : restrictTorsor G i ⋙ torsorActions B G Y ⋙ actionPullback G b =
    (torsorActions B G X ⋙ actionPullback G a) ⋙ restrictAction G t :=
  congrArg (fun r ↦ torsorActions B G X ⋙ restrictAction G r) w

/-- The functor transporting torsors and their specified frames around the restriction square. -/
def restrictFramed : FramedGroupoid B G a ⥤ FramedGroupoid B G b :=
  map (restrictTorsor G i) (restrictAction G t) (torsorSquare G a b i t w)
    (rfl : (restrictAction G t).obj (regularAction B G A) = regularAction B G C)

/-- Restriction along an identity square is isomorphic to the identity on framed torsors. -/
def restrictFramedId : restrictFramed G a a (𝟙 _) (𝟙 _) (by simp) ≅ 𝟭 _ :=
  mapId (torsorActions B G X ⋙ actionPullback G a) (regularAction B G A)

end MathlibExt.AlgebraicGeometry.WittFramedTorsorRestriction
