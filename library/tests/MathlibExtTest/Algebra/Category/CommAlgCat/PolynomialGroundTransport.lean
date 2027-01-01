/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.CommAlgCat.PolynomialGroundTransport
public import MathlibExtTest.Algebra.Category.CommAlgCat.PolynomialRingArrow
public import MathlibExtTest.Algebra.Category.CommAlgCat.PolynomialRingArrowFixedGround

/-!
# Actual ground change between the existing polynomial resolution models

The original square ℤ→ℤ/4 with polynomial targets is transported through
the earned whole fixed-ground comparison. The resulting maps are between
the existing CommAlgCat polynomial levels. Their actual formal variable
C7 maps to C3 and their nonzero coefficient C4 is killed. Original ground
and augmentation squares and every original operator commute. A separate
ℤ[X]→ℤ/4 evaluation client checks agreement with the native fixed-ground
map. No polynomial comparison or coherence certificate is input.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open scoped Simplicial

namespace CommAlgCat.PolynomialGroundTransportTest

open PolynomialGroundTransport

def sourceAlgebra : CommAlgCat.{0} ℤ := CommAlgCat.of ℤ PolynomialRingArrowTest.P

def targetAlgebra : CommAlgCat.{0} PolynomialRingArrowTest.S :=
  CommAlgCat.of PolynomialRingArrowTest.S PolynomialRingArrowTest.Q

/-- The original ring square, with its existing-model endpoints made explicit. -/
def originalSquare :
    (PolynomialRingArrowFixedGround.toArrow ℤ).obj sourceAlgebra ⟶
      (PolynomialRingArrowFixedGround.toArrow PolynomialRingArrowTest.S).obj targetAlgebra :=
  PolynomialRingArrowTest.actualSquare

/-- The original square supplies the actual existing-model augmented map. -/
def actualResolutionMap := resolutionMap
  (k := ℤ) (A := sourceAlgebra) (K := PolynomialRingArrowTest.S) (B := targetAlgebra)
  originalSquare

def degreeZeroRingMap := ringMap
  (k := ℤ) (A := sourceAlgebra) (K := PolynomialRingArrowTest.S) (B := targetAlgebra)
  originalSquare (op ⦋0⦌)

theorem actualVariableSeven_image :
    degreeZeroRingMap (MvPolynomial.X (MvPolynomial.C (7 : ℤ) : PolynomialRingArrowTest.P)) =
      MvPolynomial.X (MvPolynomial.C (3 : PolynomialRingArrowTest.S) :
        PolynomialRingArrowTest.Q) := by
  let F : MvPolynomial PolynomialRingArrowTest.P ℤ →+*
      MvPolynomial PolynomialRingArrowTest.Q PolynomialRingArrowTest.S := degreeZeroRingMap
  have hF : F = PolynomialRingArrow.polynomialMap
      (Int.castRingHom PolynomialRingArrowTest.S) PolynomialRingArrowTest.coefficientChange :=
    ringMap_zero (k := ℤ) (A := sourceAlgebra)
      (K := PolynomialRingArrowTest.S) (B := targetAlgebra) originalSquare
  have hx := PolynomialRingArrow.polynomialMap_X
    (Int.castRingHom PolynomialRingArrowTest.S) PolynomialRingArrowTest.coefficientChange
      (MvPolynomial.C (7 : ℤ) : PolynomialRingArrowTest.P)
  have hC : PolynomialRingArrowTest.coefficientChange (MvPolynomial.C (7 : ℤ)) =
      (MvPolynomial.C (3 : PolynomialRingArrowTest.S) : PolynomialRingArrowTest.Q) := by
    exact PolynomialRingArrow.polynomialMap_C
      (Int.castRingHom PolynomialRingArrowTest.S) (fun x => x) 7
  exact (RingHom.congr_fun hF _).trans (hx.trans (congrArg MvPolynomial.X hC))

theorem actualCoefficientFour_image :
    degreeZeroRingMap (MvPolynomial.C (4 : ℤ) : MvPolynomial PolynomialRingArrowTest.P ℤ) =
      0 := by
  let F : MvPolynomial PolynomialRingArrowTest.P ℤ →+*
      MvPolynomial PolynomialRingArrowTest.Q PolynomialRingArrowTest.S := degreeZeroRingMap
  have hF : F = PolynomialRingArrow.polynomialMap
      (Int.castRingHom PolynomialRingArrowTest.S) PolynomialRingArrowTest.coefficientChange :=
    ringMap_zero (k := ℤ) (A := sourceAlgebra)
      (K := PolynomialRingArrowTest.S) (B := targetAlgebra) originalSquare
  have hC := PolynomialRingArrow.polynomialMap_C
    (Int.castRingHom PolynomialRingArrowTest.S) PolynomialRingArrowTest.coefficientChange 4
  have hz : (MvPolynomial.C ((4 : ℤ) : PolynomialRingArrowTest.S) :
      MvPolynomial PolynomialRingArrowTest.Q PolynomialRingArrowTest.S) = 0 := by
    change MvPolynomial.C (0 : PolynomialRingArrowTest.S) = 0
    exact map_zero _
  exact (RingHom.congr_fun hF _).trans (hC.trans hz)

theorem actualCoefficientFour_ne_zero :
    (MvPolynomial.C (4 : ℤ) : MvPolynomial PolynomialRingArrowTest.P ℤ) ≠ 0 :=
  PolynomialRingArrowTest.actualCoefficientFour_ne_zero

theorem actualAllOperators_commute {i j : SimplexCategoryᵒᵖ} (θ : i ⟶ j) :
    (ringMap (k := ℤ) (A := sourceAlgebra) (K := PolynomialRingArrowTest.S) (B := targetAlgebra)
      originalSquare j).comp
        ((polynomialResolution ℤ sourceAlgebra).left.map θ).hom.toRingHom =
      ((polynomialResolution PolynomialRingArrowTest.S targetAlgebra).left.map θ).hom.toRingHom.comp
        (ringMap (k := ℤ) (A := sourceAlgebra) (K := PolynomialRingArrowTest.S) (B := targetAlgebra)
      originalSquare i) :=
  ringMap_naturality (A := sourceAlgebra) (B := targetAlgebra)
    originalSquare θ

/-- All actual polynomial levels retain the original ℤ→ℤ/4 structural square. -/
theorem actualGroundSquare (i : SimplexCategoryᵒᵖ) :
    (ringMap (k := ℤ) (A := sourceAlgebra) (K := PolynomialRingArrowTest.S) (B := targetAlgebra)
      originalSquare i).comp
      (algebraMap ℤ ((polynomialResolution ℤ sourceAlgebra).left.obj i)) =
        (algebraMap PolynomialRingArrowTest.S
          ((polynomialResolution PolynomialRingArrowTest.S targetAlgebra).left.obj i)).comp
            (Int.castRingHom PolynomialRingArrowTest.S) :=
  ringMap_ground_commutes (A := sourceAlgebra) (B := targetAlgebra)
    originalSquare i

/-- All actual polynomial levels retain the original augmentation triangle. -/
theorem actualAugmentationSquare (i : SimplexCategoryᵒᵖ) :
    PolynomialRingArrowTest.coefficientChange.comp
      ((polynomialResolution ℤ sourceAlgebra).hom.app i).hom.toRingHom =
        ((polynomialResolution PolynomialRingArrowTest.S targetAlgebra).hom.app i).hom.toRingHom.comp
          (ringMap (k := ℤ) (A := sourceAlgebra) (K := PolynomialRingArrowTest.S) (B := targetAlgebra)
      originalSquare i) :=
  ringMap_augmentation_commutes (A := sourceAlgebra) (B := targetAlgebra)
    originalSquare i

/-- Original evaluation ℤ[X]→ℤ/4 yields the same map as the native fixed-ground model. -/
theorem originalEvaluation_fixed_ground_agreement :
    resolutionMap ((PolynomialRingArrowFixedGround.toArrow ℤ).map
      PolynomialRingArrowFixedGroundTest.originalAlgebraMap) =
        ((SimplicialObject.Augmented.whiskering (CommAlgCat.{0} ℤ)
          (Arrow CommRingCat.{0})).obj (PolynomialRingArrowFixedGround.toArrow ℤ)).map
            ((polynomialResolutionFunctor ℤ).map
              PolynomialRingArrowFixedGroundTest.originalAlgebraMap) :=
  resolutionMap_fixed_ground PolynomialRingArrowFixedGroundTest.originalAlgebraMap

end CommAlgCat.PolynomialGroundTransportTest

end
