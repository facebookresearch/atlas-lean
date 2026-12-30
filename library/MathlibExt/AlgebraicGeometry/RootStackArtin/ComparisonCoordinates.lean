/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.RootStackArtin.FrameEquations
public import MathlibExt.AlgebraicGeometry.RootStackArtin.RootNaturality

/-!
# Root comparison coordinates on a common chart

For roots over different schemes factoring through one framed chart, a comparison arrow is a
unit respecting the two pulled-back section coordinates and power coefficients.
-/

@[expose] public noncomputable section

namespace AlgebraicGeometry.RootStackArtin
namespace ComparisonCoordinates
open CategoryTheory _root_.AlgebraicGeometry Opposite GeneralStackGeometry
open MathlibExt.AlgebraicGeometry.RootStacks MathlibExt.AlgebraicGeometry.LineBundleTaskContracts
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries RootNaturality RootScalars
open FramedCoordinates
open RootCoordinatePullback FrameEquations RootArrows
open Pseudofunctor.LocallyDiscreteOpToCat
universe u
variable {X : Scheme.{u}} {L : X.Modules} {s : Section L} {n : ℕ} (R : RootStack L s n)
variable {B U T W : Over X} (a : W ⟶ U) (p : W ⟶ T) (x : R.toRelativeStack.Fibre U)
    (y : R.toRelativeStack.Fibre T)
/-- The actual root corresponding to a point in the supplied pseudofunctor. -/
abbrev rootObj {V : Over X} (z : R.toRelativeStack.Fibre V) := (R.fibre V).functor.obj z
variable (e : structureModule U.left ≅ (rootObj R x).module) (f : structureModule T.left ≅
    (rootObj R y).module)

/-- Scalar coordinates for isomorphisms, with the two roots allowed to live over different
parameter schemes. -/
def raw := (homEquiv R a p x y).trans
  (homCoords _ _ (frame (R.reindexing a) (rootObj R x) e) (frame (R.reindexing p) (rootObj R y) f))

variable (l : U ⟶ B) (r : T ⟶ B) (b : structureModule B.left ≅ (BaseFrames.pb B.hom).obj L)

/-- The equality on the powers of units is equivalent to equality after multiplying by the target
coefficient. -/
lemma pow_iff {S : Type*} [CommRing S] {z : Sˣ} (q l r : Sˣ) {k : ℕ} (h : q * r = l) :
    z.val ^ k = q.val ↔ z ^ k * r = l := by
  rw [← h, mul_left_inj, ← Units.val_pow_eq_pow_val, Units.ext_iff]

/-- An arrow is an invertible scalar; its two equations use the coordinates on the original
parameter schemes. The common base need only be framed along the specified chart. -/
def coords (h : a ≫ l = p ≫ r) : ((pull R a).obj x ⟶ (pull R p).obj y) ≃
    {z : Γ(W.left, ⊤)ˣ // z.val * a.left.appTop (sectionCoord (rootObj R x) e) = p.left.appTop
      (sectionCoord (rootObj R y) f) ∧
      z ^ n * Units.map p.left.appTop.hom.toMonoidHom (coeff r b (rootObj R y) f) =
        Units.map a.left.appTop.hom.toMonoidHom (coeff l b (rootObj R x) e)} := by
  let M := (R.reindexing a).functor.obj (rootObj R x)
  let N := (R.reindexing p).functor.obj (rootObj R y)
  let E := frame (R.reindexing a) (rootObj R x) e
  let G := frame (R.reindexing p) (rootObj R y) f
  have hp := coeff_pull p r b (R.reindexing p) (rootObj R y) f
  have ha := coeff_pull a l b (R.reindexing a) (rootObj R x) e
  refine (raw R a p x y e f).trans (Equiv.subtypeEquivRight fun z ↦ ?_)
  rw [pull_section, pull_section, ← hp, ← ha]
  apply and_congr_right'
  apply pow_iff
  unfold coeff
  rw [h]
  exact ratio_chain _ _ _

end ComparisonCoordinates
end AlgebraicGeometry.RootStackArtin
