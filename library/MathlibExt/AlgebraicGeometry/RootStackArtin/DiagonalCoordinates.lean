/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.RootStackArtin.ComparisonNaturality

/-!
# Coordinates on the native diagonal presheaf

For two roots over the same scheme, their framed reindexings give a natural description of the
native diagonal presheaf by its section and power equations.
-/

@[expose] public noncomputable section

namespace AlgebraicGeometry.RootStackArtin
namespace DiagonalCoordinates
open CategoryTheory _root_.AlgebraicGeometry Opposite
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.LineBundleTaskContracts
open MathlibExt.AlgebraicGeometry.RootStacks RootCoordinatePullback FramedCoordinates RootScalars
open RootNaturality ComparisonCoordinates
open RootArrows
universe u
variable {X : Scheme.{u}} {L : X.Modules} {s : Section L} {n : ℕ} (R : RootStack L s n)
variable {T W : Over X} (p : W ⟶ T) (x y : R.pseudofunctor.obj (.mk (op T)))

variable (e : structureModule T.left ≅ (rootObj R x).module) (f : structureModule T.left ≅
    (rootObj R y).module)

/-- Both coordinate equations are computed before pullback. -/
def nativeCoords : (R.pseudofunctor.presheafHom x y).obj (op (Over.mk p)) ≃
    {z : Γ(W.left, ⊤)ˣ // z.val * p.left.appTop (sectionCoord (rootObj R x) e) = p.left.appTop
      (sectionCoord (rootObj R y) f) ∧
      z.val ^ n = p.left.appTop (ratio (powerBasis (rootObj R x) e) (powerBasis (rootObj R y)
        f)).val} := by
  let Q := R.reindexing p
  let A := rootObj R x
  let B := rootObj R y
  let c := homCoords (Q.functor.obj A) (Q.functor.obj B) (frame Q A e) (frame Q B f)
  exact (homEquiv R p p x y).trans (c.trans (Equiv.subtypeEquivRight fun z ↦ by
    rw [pull_section, pull_section, pull_ratio]; rfl))

/-- The coordinates of a root isomorphism commute with arbitrary base change. -/
lemma nativeCoords_pull {Z : Over X} (k : Z ⟶ W) (h : (pull R p).obj x ⟶ (pull R p).obj y) :
    (nativeCoords R (k ≫ p) x y e f (Pseudofunctor.LocallyDiscreteOpToCat.pullHom h k (k ≫ p)
      (k ≫ p))).val =
      Units.map k.left.appTop.hom.toMonoidHom (nativeCoords R p x y e f h).val := by
  exact ComparisonCoordinates.raw_pull R p p x y e f k _ _ rfl rfl h

end DiagonalCoordinates
end AlgebraicGeometry.RootStackArtin
