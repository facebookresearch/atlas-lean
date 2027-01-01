/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.CommAlgCat.PolynomialRingArrowFixedGround
public import Mathlib.Data.ZMod.Basic

/-!
# Whole actual fixed-ground polynomial-model comparison for a quotient

The real algebra is mod4 over the integral ground. The actual primitive
functor/comonad equations produce the whole augmented resolution comparison
between the native fixed-ground CommAlgCat model and the variable-ground
ring-arrow model. Its inverse is computed from the native component
isomorphisms. No resolution comparison or coherence certificate is input.
The client retains every original simplicial operator and the augmentation.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open scoped Simplicial

namespace CommAlgCat.PolynomialRingArrowFixedGroundTest

open PolynomialRingArrowFixedGround

def algebra : CommAlgCat.{0} ℤ := CommAlgCat.of ℤ (ZMod 4)

def actualComparison := resolutionComparison ℤ algebra

def actualIso := resolutionIso ℤ algebra

def polynomialAlgebra : CommAlgCat.{0} ℤ := CommAlgCat.of ℤ (MvPolynomial Unit ℤ)

def originalAlgebraMap : polynomialAlgebra ⟶ algebra :=
  CommAlgCat.ofHom (MvPolynomial.aeval (fun _ : Unit => (0 : ZMod 4)))

/-- A genuine original algebra map commutes with the whole comparison, in addition to simplex operators. -/
theorem originalAlgebraMap_comparison_naturality :
    ((SimplicialObject.Augmented.whiskering (CommAlgCat.{0} ℤ) (Arrow CommRingCat.{0})).obj
        (toArrow ℤ)).map ((CommAlgCat.polynomialResolutionFunctor ℤ).map originalAlgebraMap) ≫
          resolutionComparison ℤ algebra =
      resolutionComparison ℤ polynomialAlgebra ≫
        PolynomialRingArrow.resolutionFunctor.map ((toArrow ℤ).map originalAlgebraMap) :=
  resolutionComparison_naturality ℤ originalAlgebraMap

/-- All actual original simplicial operators commute with the whole comparison. -/
theorem actualAllOperators_commute {i j : SimplexCategoryᵒᵖ} (θ : i ⟶ j) :
    ((((SimplicialObject.Augmented.whiskering (CommAlgCat.{0} ℤ)
        (Arrow CommRingCat.{0})).obj (toArrow ℤ)).obj
      (CommAlgCat.polynomialResolution ℤ algebra)).left.map θ) ≫
        actualComparison.left.app j =
      actualComparison.left.app i ≫
        (PolynomialRingArrow.resolutionFunctor.obj ((toArrow ℤ).obj algebra)).left.map θ :=
  actualComparison.left.naturality θ

/-- The native augmented comparison retains its actual original point equation. -/
theorem actualAugmentation_commutes :
    actualComparison.left ≫
        (PolynomialRingArrow.resolutionFunctor.obj ((toArrow ℤ).obj algebra)).hom =
      (((SimplicialObject.Augmented.whiskering (CommAlgCat.{0} ℤ)
          (Arrow CommRingCat.{0})).obj (toArrow ℤ)).obj
        (CommAlgCat.polynomialResolution ℤ algebra)).hom ≫
          (SimplicialObject.const (Arrow CommRingCat.{0})).map actualComparison.right :=
  actualComparison.w

theorem actualIso_left_inverse : actualIso.hom ≫ actualIso.inv = 𝟙 _ :=
  actualIso.hom_inv_id

end CommAlgCat.PolynomialRingArrowFixedGroundTest

end
