/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.WittFramedTorsorRestriction.Frame

/-!
# Transport on a square of coefficient schemes

On a square of actual coefficient schemes, the maps between representables used for transport
are precisely postcomposition by the given scheme morphisms.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.WittFramedTorsorRestriction

open _root_.CategoryTheory _root_.AlgebraicGeometry WittDiscTorsorModels

variable {B : Type} [CommRing B] (G : Over (Spec (.of B))) [GrpObj G]
  {X Y A C : Over (Spec (.of B))} (a : A ⟶ X) (b : C ⟶ Y) (i : Y ⟶ X) (t : C ⟶ A)
  (w : yoneda.map b ≫ yoneda.map i = yoneda.map t ≫ yoneda.map a)

/-- Native restriction on a square of coefficient schemes. -/
def nativeFunctor : FramedGroupoid B G a ⥤ FramedGroupoid B G b :=
  restrictFramed G a b (yoneda.map i) (yoneda.map t) w

end MathlibExt.AlgebraicGeometry.WittFramedTorsorRestriction
