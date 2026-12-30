/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import MathlibExt.Algebra.Category.CommAlgCat.CotangentTargetTransport
public import MathlibExt.RingTheory.Kaehler.CoefficientRingSquare
public import Mathlib.RingTheory.Kaehler.Polynomial
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.Data.ZMod.Basic

/-!
# Nontrivial cotangent target transport along ℤ → ℤ/4

The source algebra over either coefficient target is the same ℤ[X], augmented
by X↦0. The coefficient map of the square given by ℤ → ℤ/4 and the identities of ℤ
and ℤ[X] takes the source differential coefficient 7 to the nonzero coefficient 3
modulo four, while the nonzero source coefficient 4 is killed.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace CommAlgCat.CotangentTargetTransportTest

abbrev P := MvPolynomial Unit ℤ

abbrev source : CommAlgCat.{0} ℤ := CommAlgCat.of ℤ ℤ
abbrev target : CommAlgCat.{0} ℤ := CommAlgCat.of ℤ (ZMod 4)
def quotientMap : source ⟶ target := CommAlgCat.ofHom (Algebra.ofId ℤ (ZMod 4))

def sourceEvaluation : P →ₐ[ℤ] ℤ := MvPolynomial.aeval (fun _ : Unit => (0 : ℤ))
abbrev sourcePolynomial : Over source := Over.mk (CommAlgCat.ofHom sourceEvaluation)
abbrev targetPolynomial : Over target := (Over.map quotientMap).obj sourcePolynomial

/-- The variable in the actual source-algebra object retained by Over.map. -/
abbrev polynomialGenerator : sourcePolynomial.left := (MvPolynomial.X () : P)

abbrev targetGenerator : targetPolynomial.left := polynomialGenerator

local instance : Algebra P ℤ := cotangentAlgebra.{0, 0} ℤ source sourcePolynomial
local instance : Algebra P (ZMod 4) := cotangentAlgebra.{0, 0} ℤ target targetPolynomial

local instance : Module ℤ (cotangent.{0, 0} ℤ source sourcePolynomial) :=
  (cotangent.{0, 0} ℤ source sourcePolynomial).isModule

local instance : Module (ZMod 4) (cotangent.{0, 0} ℤ target targetPolynomial) :=
  (cotangent.{0, 0} ℤ target targetPolynomial).isModule

/-- The native polynomial basis of the actual source cotangent module. -/
def sourceBasis : Module.Basis Unit ℤ (cotangent.{0, 0} ℤ source sourcePolynomial) := by
  change Module.Basis Unit ℤ (ℤ ⊗[P] KaehlerDifferential ℤ P)
  exact (KaehlerDifferential.mvPolynomialBasis ℤ Unit).baseChange ℤ

/-- The same native polynomial basis after the actual quotient augmentation. -/
def targetBasis : Module.Basis Unit (ZMod 4) (cotangent.{0, 0} ℤ target targetPolynomial) := by
  change Module.Basis Unit (ZMod 4) ((ZMod 4) ⊗[P] KaehlerDifferential ℤ P)
  exact (KaehlerDifferential.mvPolynomialBasis ℤ Unit).baseChange (ZMod 4)

def sourceCoordinate : cotangent.{0, 0} ℤ source sourcePolynomial →ₗ[ℤ] ℤ :=
  (Finsupp.lapply ()).comp sourceBasis.repr.toLinearMap

def targetCoordinate : cotangent.{0, 0} ℤ target targetPolynomial →ₗ[ZMod 4] ZMod 4 :=
  (Finsupp.lapply ()).comp targetBasis.repr.toLinearMap

@[simp]
theorem sourceCoordinate_tensor (a : ℤ) :
    sourceCoordinate (cotangentTensor.{0, 0} ℤ source sourcePolynomial a polynomialGenerator) = a := by
  have hBasis : sourceBasis () =
      cotangentTensor.{0, 0} ℤ source sourcePolynomial 1 polynomialGenerator := by
    change ((KaehlerDifferential.mvPolynomialBasis ℤ Unit).baseChange ℤ) () =
      (1 : ℤ) ⊗ₜ[P] KaehlerDifferential.D ℤ P (MvPolynomial.X ())
    rw [Module.Basis.baseChange_apply, KaehlerDifferential.mvPolynomialBasis_apply]
  have hTensor : cotangentTensor.{0, 0} ℤ source sourcePolynomial a polynomialGenerator =
      a • sourceBasis () := by
    rw [hBasis]
    change a ⊗ₜ[P] KaehlerDifferential.D ℤ P (MvPolynomial.X ()) =
      a • ((1 : ℤ) ⊗ₜ[P] KaehlerDifferential.D ℤ P (MvPolynomial.X ()))
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [hTensor]
  simp [sourceCoordinate]

@[simp]
theorem targetCoordinate_tensor (a : ZMod 4) :
    targetCoordinate (cotangentTensor.{0, 0} ℤ target targetPolynomial a targetGenerator) = a := by
  have hBasis : targetBasis () =
      cotangentTensor.{0, 0} ℤ target targetPolynomial 1 targetGenerator := by
    change ((KaehlerDifferential.mvPolynomialBasis ℤ Unit).baseChange (ZMod 4)) () =
      (1 : ZMod 4) ⊗ₜ[P] KaehlerDifferential.D ℤ P (MvPolynomial.X ())
    rw [Module.Basis.baseChange_apply, KaehlerDifferential.mvPolynomialBasis_apply]
  have hTensor : cotangentTensor.{0, 0} ℤ target targetPolynomial a targetGenerator =
      a • targetBasis () := by
    rw [hBasis]
    change a ⊗ₜ[P] KaehlerDifferential.D ℤ P (MvPolynomial.X ()) =
      a • ((1 : ZMod 4) ⊗ₜ[P] KaehlerDifferential.D ℤ P (MvPolynomial.X ()))
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [hTensor]
  simp [targetCoordinate]

/-- The coefficient square given by ℤ → ℤ/4 and the identities of ℤ and ℤ[X]. -/
def targetSquare : KaehlerDifferential.CoefficientRingSquare ℤ ℤ P P ℤ (ZMod 4) where
  ground := RingHom.id ℤ
  algebra := RingHom.id P
  coefficient := quotientMap.hom.toRingHom
  ground_commutes := rfl
  augmentation_commutes := rfl

/-- The coefficient map of `targetSquare` on the actual cotangent modules. -/
def targetMap (x : cotangent.{0, 0} ℤ source sourcePolynomial) :
    cotangent.{0, 0} ℤ target targetPolynomial :=
  KaehlerDifferential.coefficientMapOfRingSquare targetSquare x

theorem targetMap_tensor (a : ℤ) :
    targetMap (cotangentTensor.{0, 0} ℤ source sourcePolynomial a polynomialGenerator) =
      cotangentTensor.{0, 0} ℤ target targetPolynomial (quotientMap.hom a) targetGenerator :=
  KaehlerDifferential.coefficientMapOfRingSquare_tmul_D targetSquare a (MvPolynomial.X () : P)

def sourceSeven : cotangent.{0, 0} ℤ source sourcePolynomial :=
  cotangentTensor.{0, 0} ℤ source sourcePolynomial 7 polynomialGenerator

def sourceFour : cotangent.{0, 0} ℤ source sourcePolynomial :=
  cotangentTensor.{0, 0} ℤ source sourcePolynomial 4 polynomialGenerator

theorem sourceFour_ne_zero : sourceFour ≠ 0 := by
  intro h
  have h' : (4 : ℤ) = 0 :=
    (sourceCoordinate_tensor 4).symm.trans
      ((congrArg sourceCoordinate h).trans sourceCoordinate.map_zero)
  exact (by decide : (4 : ℤ) ≠ 0) h'

theorem targetSeven_coordinate :
    targetCoordinate (targetMap sourceSeven) = 3 := by
  have hMap := targetMap_tensor 7
  have h7 : quotientMap.hom (7 : ℤ) = (3 : ZMod 4) :=
    (map_natCast quotientMap.hom 7).trans (by decide : (7 : ZMod 4) = 3)
  exact (congrArg targetCoordinate hMap).trans
    ((targetCoordinate_tensor (quotientMap.hom 7)).trans h7)

theorem targetSeven_ne_zero :
    targetMap sourceSeven ≠ 0 := by
  intro h
  have h' : (3 : ZMod 4) = 0 :=
    targetSeven_coordinate.symm.trans ((congrArg targetCoordinate h).trans targetCoordinate.map_zero)
  exact (by decide : (3 : ZMod 4) ≠ 0) h'

theorem targetFour_eq_zero :
    targetMap sourceFour = 0 := by
  have hMap := targetMap_tensor 4
  have h4 : quotientMap.hom (4 : ℤ) = (0 : ZMod 4) :=
    (map_natCast quotientMap.hom 4).trans (by decide : (4 : ZMod 4) = 0)
  have hZero : cotangentTensor.{0, 0} ℤ target targetPolynomial
      (quotientMap.hom 4) targetGenerator = 0 := by
    rw [h4]
    change (0 : ZMod 4) ⊗ₜ[P] KaehlerDifferential.D ℤ P (MvPolynomial.X ()) = 0
    exact TensorProduct.zero_tmul _ _
  exact hMap.trans hZero

end CommAlgCat.CotangentTargetTransportTest

end
