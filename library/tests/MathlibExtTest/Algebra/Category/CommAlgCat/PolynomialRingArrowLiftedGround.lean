/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.CommAlgCat.PolynomialRingArrowLiftedGround
public import Mathlib.Data.ZMod.Basic

/-!
# Original universe0 ground and universe1 polynomial-resolution comparison

The original ground is ℤ in universe0. The original algebra carriers are
lifted integers and mod4 in universe1. Native coefficient equivalence
compares the actual original integral polynomial comonad with the stable
ring-arrow model. Its coefficient C7 becomes C_(up7), its original
variable is retained, and the original ground point evaluates7 to3 modulo4.
The genuine nonidentity algebra reduction map commutes with the whole
augmented natural isomorphism.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open scoped Simplicial

namespace CommAlgCat.PolynomialRingArrowLiftedGroundTest

open PolynomialRingArrowLiftedGround

def sourceAlgebra : CommAlgCat.{1} ℤ := CommAlgCat.of ℤ (ULift.{1} ℤ)

def quotientAlgebra : CommAlgCat.{1} ℤ := CommAlgCat.of ℤ (ULift.{1} (ZMod 4))

def actualPrimitiveIso := (comonadFunctorIso ℤ).app quotientAlgebra

def actualAugmentedIso := (resolutionNatIso ℤ).app quotientAlgebra

theorem actualCoefficientSeven_image :
    actualPrimitiveIso.hom.right.hom (MvPolynomial.C (7 : ℤ)) =
      MvPolynomial.C (ULift.up (7 : ℤ) : ULift.{1} ℤ) := by
  change MvPolynomial.map (ULift.ringEquiv (R := ℤ)).symm.toRingHom
    (MvPolynomial.C (7 : ℤ)) = _
  rw [MvPolynomial.map_C]
  rfl

theorem actualOriginalVariable_image :
    actualPrimitiveIso.hom.right.hom
      (MvPolynomial.X (ULift.up (2 : ZMod 4) : quotientAlgebra)) =
        MvPolynomial.X (ULift.up (2 : ZMod 4) : quotientAlgebra) := by
  change MvPolynomial.map (ULift.ringEquiv (R := ℤ)).symm.toRingHom
    (MvPolynomial.X (ULift.up (2 : ZMod 4) : quotientAlgebra)) = _
  rw [MvPolynomial.map_X]
  rfl

theorem originalGroundSeven_evaluation :
    ((toArrow ℤ).obj quotientAlgebra).hom.hom (ULift.up (7 : ℤ) : ULift.{1} ℤ) =
      ULift.up (3 : ZMod 4) := by
  apply ULift.ext
  change (7 : ZMod 4) = 3
  decide

def reductionRingMap : sourceAlgebra →+* quotientAlgebra :=
  (Int.castRingHom (ULift.{1} (ZMod 4))).comp (ULift.ringEquiv (R := ℤ)).toRingHom

def originalReduction : sourceAlgebra ⟶ quotientAlgebra :=
  CommAlgCat.ofHom
    { toRingHom := reductionRingMap
      commutes' r := by
        change reductionRingMap (r : sourceAlgebra) = (r : quotientAlgebra)
        exact map_intCast reductionRingMap r }

/-- The same original nonidentity reduction commutes with the whole original augmented comparison. -/
theorem originalReduction_augmented_naturality :
    (((polynomialResolutionFunctor ℤ) ⋙
      (SimplicialObject.Augmented.whiskering (CommAlgCat.{1} ℤ)
        (Arrow CommRingCat.{1})).obj (toArrow ℤ)).map originalReduction) ≫
          (resolutionNatIso ℤ).hom.app quotientAlgebra =
      (resolutionNatIso ℤ).hom.app sourceAlgebra ≫
        (toArrow ℤ ⋙ PolynomialRingArrow.resolutionFunctor).map originalReduction :=
  (resolutionNatIso ℤ).hom.naturality originalReduction

/-- Every original simplicial operator is retained by the actual comparison. -/
theorem actualAllOperators_commute {i j : SimplexCategoryᵒᵖ} (θ : i ⟶ j) :
    ((((polynomialResolutionFunctor ℤ) ⋙
      (SimplicialObject.Augmented.whiskering (CommAlgCat.{1} ℤ)
        (Arrow CommRingCat.{1})).obj (toArrow ℤ)).obj quotientAlgebra).left.map θ) ≫
          actualAugmentedIso.hom.left.app j =
      actualAugmentedIso.hom.left.app i ≫
        ((toArrow ℤ ⋙ PolynomialRingArrow.resolutionFunctor).obj quotientAlgebra).left.map θ :=
  actualAugmentedIso.hom.left.naturality θ

end CommAlgCat.PolynomialRingArrowLiftedGroundTest

end
