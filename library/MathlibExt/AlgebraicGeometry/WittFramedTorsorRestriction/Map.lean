/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.WittFramedTorsorRestriction.Square
public import MathlibExt.AlgebraicGeometry.WittFramedTorsorRestriction.Transport

/-!
# The restriction functor and its framing square

Fix a prime `p`, a commutative ring `k`, a commutative `W(k)`-algebra `B` with an element `π`,
and a group object `G` over `Spec B`. A map of perfect `k`-algebras `R → S` gives a functor
from framed `G`-torsors on the Witt disc of `R` to those on the disc of `S`. Its integral action
is the pullback action, and its `π`-localized frame is the pullback of the given trivialization.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.WittFramedTorsorRestriction

open _root_.CategoryTheory _root_.AlgebraicGeometry
open RelativeWittLoopTests WittDiscTorsorModels WittFramingComparisonModels

variable {p : ℕ} [Fact p.Prime] {k B : Type} [CommRing k] [CommRing B]
  [Algebra (WittVector p k) B] (pi : B) (G : Over (Spec (.of B))) [GrpObj G]
  {R S : PerfectAlgebra p k} (f : R ⟶ S)

/-- Pullback on the actual framed groupoids of the Witt discs. -/
def discFunctor : WittFramedTorsors B G p k pi R ⥤ WittFramedTorsors B G p k pi S :=
  nativeFunctor G (localization p k B pi R) (localization p k B pi S)
    (integralTestMap p k B f) (rationalTestMap p k B pi f) (discSquare pi f)

open MathlibExt.CategoryTheory.FramedFibre

/-- On the Witt discs the constant-functor comparison has the prescribed regular components. -/
theorem discRegularTargets (E : RegularRestriction p k B pi G f) :
    regularTargets (torsorActions B G (integralTest p k B R) ⋙
      actionPullback G (localization p k B pi R))
      (actionPullback G (rationalTestMap p k B pi f)) E.comparison = E.targets :=
  regularTargets_eq _ _ E.comparison E.targets (fun _ ↦ rfl)

/-- Pullback commutes with the integral action projection and the specified punctured frame. -/
def discFramedMap : FramedRestriction p k B pi G f (discActionSquare pi f G) (discRegular pi f G) :=
  (nativeTransport G (localization p k B pi R) (localization p k B pi S)
    (integralTestMap p k B f) (rationalTestMap p k B pi f) (discSquare pi f)).withRegular
      (discRegularTargets pi G f (discRegular pi f G))

/-- Extracting the functor from the frame-preservation data gives the constructed pullback. -/
theorem discFramedMap_functor : (discFramedMap pi G f).functor = discFunctor pi G f :=
  nativeTransport_functor G (localization p k B pi R) (localization p k B pi S)
    (integralTestMap p k B f) (rationalTestMap p k B pi f) (discSquare pi f)

end MathlibExt.AlgebraicGeometry.WittFramedTorsorRestriction
