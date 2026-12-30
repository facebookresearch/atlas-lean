/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.WittFramedTorsorRestriction.FrameHom
public import MathlibExt.AlgebraicGeometry.WittFramedTorsorRestriction.Normalized
public import MathlibExt.AlgebraicGeometry.WittFramedTorsorRestriction.Projections

/-!
# Framing compatibility over coefficient schemes

Both endpoint comparisons come from the identity on the underlying test, so transport along
an actual square of coefficient schemes preserves its displayed frame.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.WittFramedTorsorRestriction

open _root_.CategoryTheory _root_.AlgebraicGeometry WittDiscTorsorModels
open MathlibExt.CategoryTheory.FramedFibre

variable {B : Type} [CommRing B] (G : Over (Spec (.of B))) [GrpObj G]
  {X Y A C : Over (Spec (.of B))} (a : A ⟶ X) (b : C ⟶ Y) (i : Y ⟶ X) (t : C ⟶ A)
  (w : yoneda.map b ≫ yoneda.map i = yoneda.map t ≫ yoneda.map a)

/-- The integral action projection of the native framed functor is the restricted action. -/
theorem nativeOnActions : nativeFunctor G a b i t w ⋙
    actions (torsorActions B G Y) (actionPullback G b) (regularAction B G C) =
    actions (torsorActions B G X) (actionPullback G a) (regularAction B G A) ⋙
      actionPullback G i := rfl

/-- The framed transport and its comparison of action and frame projections. -/
def nativeTransport :=
  transport (torsorActions B G X) (torsorActions B G Y) (actionPullback G a) (actionPullback G b)
    (actionPullback G i) (actionPullback G t) (restrictTorsor G (yoneda.map i))
    (regularEq t G) (torsorSquare G a b (yoneda.map i) (yoneda.map t) w) (squareEq a b i t G w)
    (nativeOnActions G a b i t w) (regularIso t G) (regularIso_hom t G)

/-- The functor in the frame-preservation witness is the native pullback functor. -/
theorem nativeTransport_functor : (nativeTransport G a b i t w).functor =
    nativeFunctor G a b i t w := rfl

end MathlibExt.AlgebraicGeometry.WittFramedTorsorRestriction
