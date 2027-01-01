/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.WittFramedTorsorRestriction.Normalized
public import MathlibExt.AlgebraicGeometry.WittFramingComparisonModels

/-!
# The native Witt localization square on actions

Let `p` be prime, `k` a commutative ring, `B` a commutative `W(k)`-algebra with an element `π`,
and `G` a group object over `Spec B`. For a map of perfect `k`-algebras `R → S`, the integral
and `π`-localized Witt maps give a square of pullbacks on `G`-actions. Both underlying sheaf maps
are the native pullback comparisons, and the regular action restricts identically on sections.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.WittFramedTorsorRestriction

open _root_.CategoryTheory _root_.AlgebraicGeometry Opposite
open RelativeWittLoopTests WittDiscTorsorModels WittFramingComparisonModels
open MathlibExt.CategoryTheory.SheafTorsorGroupoids

variable {p : ℕ} [Fact p.Prime] {k B : Type} [CommRing k] [CommRing B]
  [Algebra (WittVector p k) B] (pi : B) {R S : PerfectAlgebra p k} (f : R ⟶ S)

/-- The naturality of Witt localization, on representable functors of the two discs. -/
theorem discSquare : yoneda.map (localization p k B pi S) ≫ yoneda.map (integralTestMap p k B f) =
    yoneda.map (rationalTestMap p k B pi f) ≫ yoneda.map (localization p k B pi R) := by
  rw [← yoneda.map_comp, ← yoneda.map_comp]
  exact congrArg yoneda.map ((localizations p k B pi).naturality f.op).symm

variable (G : Over (Spec (.of B))) [GrpObj G]

/-- The square on actions, normalized by the sheaf restriction square in both directions. -/
def discActionSquare : ActionRestrictionSquare p k B pi G f := by
  let a := localization p k B pi R
  let b := localization p k B pi S
  let i := integralTestMap p k B f
  let t := rationalTestMap p k B pi f
  have w : b ≫ i = t ≫ a := ((localizations p k B pi).naturality f.op).symm
  have h : yoneda.map b ≫ yoneda.map i = yoneda.map t ≫ yoneda.map a := discSquare pi f
  let make (e : actionPullback G i ⋙ actionPullback G b ≅ actionPullback G a ⋙ actionPullback G t)
      (he : e = squareIso a b i t G h) : ActionRestrictionSquare p k B pi G f :=
    ⟨e, square_hom a b i t w G h e he, fun P ↦ squareIso_inv a b i t G h w P e he⟩
  exact make (squareIso a b i t G h) rfl

/-- The regular action of the punctured disc restricts identically on sections. -/
def discRegular : RegularRestriction p k B pi G f where
  comparison := regularIso (rationalTestMap p k B pi f) G
  identity_on_sections := regularIso_sections (rationalTestMap p k B pi f) G

end MathlibExt.AlgebraicGeometry.WittFramedTorsorRestriction
