/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.RootStackArtin.FramedRoot
public import MathlibExt.AlgebraicGeometry.RootStackArtin.FrameProjection
public import MathlibExt.AlgebraicGeometry.RootStackArtin.RelativeAffinePoints

/-!
# The relative multiplicative group

Base change of the Laurent spectrum represents invertible regular functions on test schemes.
Its projection is smooth and surjective.
-/

@[expose] public noncomputable section

namespace AlgebraicGeometry.RootStackArtin
namespace RelativeFrames
open CategoryTheory _root_.AlgebraicGeometry Opposite LaurentPolynomial RelativeAffinePoints
universe u

/-- Algebra maps out of Laurent polynomials are equivalent to units in the target. -/
def algebraUnits {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] :
    (LaurentPolynomial A →ₐ[A] B) ≃ Bˣ where
  toFun h := Units.map h.toMonoidHom (unitOfInvertible (T 1))
  invFun := FramedRoot.coeffMap
  left_inv h := by
    apply FramedRoot.coeff_ext
    change LaurentPolynomial.eval₂ _ _ (T 1) = _
    rw [eval₂_T, zpow_one]; rfl
  right_inv z := by
    apply Units.ext
    change LaurentPolynomial.eval₂ _ z (T 1) = _
    rw [eval₂_T, zpow_one]

/-- The base change of the Laurent spectrum to the parameter scheme. -/
abbrev Gm (Y : Scheme.{u}) : Over Y := schemeOver Y (LaurentPolynomial Γ(Y, ⊤))

/-- The functor of points of the multiplicative group on the slice. -/
def points {Y : Scheme.{u}} (V : Over Y) : (V ⟶ Gm Y) ≃ Γ(V.left, ⊤)ˣ := by
  letI alg := algebraOn Y V
  exact (RelativeAffinePoints.points Y _ V).trans algebraUnits

/-- Precomposition pulls back the invertible regular function of a point. -/
lemma points_comp {Y : Scheme.{u}} {V W : Over Y} (k : V ⟶ W) (z : W ⟶ Gm Y) :
    points V (k ≫ z) = Units.map k.left.appTop.hom.toMonoidHom (points W z) := by
  apply Units.ext
  exact points_map Y _ k z (T 1)

/-- The multiplicative group is smooth over its base. -/
lemma smooth (Y : Scheme.{u}) : Smooth (Gm Y).hom :=
  MorphismProperty.of_isPullback (P := @Smooth) (IsPullback.of_hasPullback
    (FrameProjection.projection Γ(Y, ⊤)) Y.toSpecΓ) (FrameProjection.smooth Γ(Y, ⊤))

/-- The multiplicative group is surjective over its base. -/
lemma surjective (Y : Scheme.{u}) : Surjective (Gm Y).hom :=
  MorphismProperty.of_isPullback (P := @Surjective) (IsPullback.of_hasPullback
    (FrameProjection.projection Γ(Y, ⊤)) Y.toSpecΓ) (FrameProjection.surjective Γ(Y, ⊤))

end RelativeFrames
end AlgebraicGeometry.RootStackArtin
