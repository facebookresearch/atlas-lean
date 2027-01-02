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

public import MathlibExt.RingTheory.Kaehler.CoefficientRingSquare
public import Mathlib.RingTheory.Kaehler.Polynomial
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.Data.ZMod.Basic

/-!
# An actual ground-changing polynomial-to-quotient cotangent client

The ground map is ℤ→ℤ/4, both augmentations evaluate X at zero, and the
polynomial map sends X to 3X. The genuine coefficient-square map sends its
actual differential tensor to the nonzero 3 multiple; a source coefficient
4 is killed. These are computations of the actual map across ground rings,
not higher AQ claims about the quotient algebra.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace CommAlgCat.CotangentRingSquareTest

abbrev S := ZMod 4
abbrev P := MvPolynomial Unit ℤ
abbrev Q := MvPolynomial Unit S

def sourceAugmentation : P →ₐ[ℤ] ℤ := MvPolynomial.aeval (fun _ : Unit => (0 : ℤ))
def targetAugmentation : Q →ₐ[S] S := MvPolynomial.aeval (fun _ : Unit => (0 : S))

abbrev sourceCoefficientAlgebra : Algebra P ℤ := sourceAugmentation.toRingHom.toAlgebra
abbrev targetCoefficientAlgebra : Algebra Q S := targetAugmentation.toRingHom.toAlgebra
attribute [local instance] sourceCoefficientAlgebra targetCoefficientAlgebra

theorem targetCoefficientScalarTower : IsScalarTower S Q S :=
  IsScalarTower.of_algHom targetAugmentation
theorem sourceCoefficientScalarTower : IsScalarTower ℤ P ℤ :=
  IsScalarTower.of_algHom sourceAugmentation
attribute [local instance] targetCoefficientScalarTower sourceCoefficientScalarTower

local instance : Module ℤ (KaehlerDifferential.Coefficient ℤ P ℤ) := TensorProduct.leftModule

/-- The actual polynomial operator changes coefficients and sends X to 3X. -/
def polynomialGroundMap : P →+* Q :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Int.castRingHom S))
    (fun _ : Unit => (3 : Q) * MvPolynomial.X ())

theorem polynomialGroundMap_ground :
    polynomialGroundMap.comp (algebraMap ℤ P) =
      (algebraMap S Q).comp (Int.castRingHom S) := by
  ext r
  simp [polynomialGroundMap]

theorem polynomialGroundMap_augmentation :
    (Int.castRingHom S).comp (algebraMap P ℤ) =
      (algebraMap Q S).comp polynomialGroundMap := by
  change (Int.castRingHom S).comp sourceAugmentation.toRingHom =
    targetAugmentation.toRingHom.comp polynomialGroundMap
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [sourceAugmentation, targetAugmentation, polynomialGroundMap]
  · intro i
    simp [sourceAugmentation, targetAugmentation, polynomialGroundMap]

/-- Only the actual three maps and their commuting equations are input data. -/
def groundSquare : KaehlerDifferential.CoefficientRingSquare ℤ S P Q ℤ S where
  ground := Int.castRingHom S
  algebra := polynomialGroundMap
  coefficient := Int.castRingHom S
  ground_commutes := polynomialGroundMap_ground
  augmentation_commutes := polynomialGroundMap_augmentation

def sourceDifferential : KaehlerDifferential.Coefficient ℤ P ℤ :=
  (1 : ℤ) ⊗ₜ[P] KaehlerDifferential.D ℤ P (MvPolynomial.X ())

def targetDifferential : KaehlerDifferential.Coefficient S Q S :=
  (1 : S) ⊗ₜ[Q] KaehlerDifferential.D S Q (MvPolynomial.X ())

def targetBasis : Module.Basis Unit S (KaehlerDifferential.Coefficient S Q S) :=
  (KaehlerDifferential.mvPolynomialBasis S Unit).baseChange S

theorem targetBasis_differential : targetBasis () = targetDifferential := by
  rw [targetBasis, Module.Basis.baseChange_apply, KaehlerDifferential.mvPolynomialBasis_apply]
  rfl

def targetCoordinate : KaehlerDifferential.Coefficient S Q S →ₗ[S] S :=
  (Finsupp.lapply ()).comp targetBasis.repr.toLinearMap

@[simp]
theorem targetCoordinate_differential : targetCoordinate targetDifferential = 1 := by
  rw [← targetBasis_differential]
  simp [targetCoordinate]

theorem groundSquare_differential :
    KaehlerDifferential.coefficientMapOfRingSquare groundSquare sourceDifferential =
      (3 : S) • targetDifferential := by
  rw [sourceDifferential, KaehlerDifferential.coefficientMapOfRingSquare_tmul_D]
  change (1 : S) ⊗ₜ[Q] KaehlerDifferential.D S Q
    (polynomialGroundMap (MvPolynomial.X ())) = (3 : S) • targetDifferential
  have hp : polynomialGroundMap (MvPolynomial.X ()) = (3 : Q) * MvPolynomial.X () := by
    change MvPolynomial.eval₂ (MvPolynomial.C.comp (Int.castRingHom S))
      (fun _ : Unit => (3 : Q) * MvPolynomial.X ()) (MvPolynomial.X ()) = _
    exact MvPolynomial.eval₂_X _ _ _
  have h3 : KaehlerDifferential.D S Q (3 : Q) = 0 := by
    exact (KaehlerDifferential.D S Q).map_natCast 3
  rw [hp, Derivation.leibniz, h3, smul_zero, add_zero, TensorProduct.tmul_smul,
    ← IsScalarTower.algebraMap_smul (R := Q) (A := S)]
  have hcast : algebraMap Q S (3 : Q) = (3 : S) := map_natCast (algebraMap Q S) 3
  rw [hcast]
  rfl

theorem groundSquare_differential_ne_zero :
    KaehlerDifferential.coefficientMapOfRingSquare groundSquare sourceDifferential ≠ 0 := by
  intro h
  have h' := congrArg targetCoordinate h
  rw [groundSquare_differential, map_smul, targetCoordinate_differential,
    map_zero, smul_eq_mul, mul_one] at h'
  exact (by decide : (3 : S) ≠ 0) h'

/-- A genuinely nonzero source coefficient can be killed by the ground/coefficient square. -/
theorem groundSquare_coefficient_four :
    KaehlerDifferential.coefficientMapOfRingSquare groundSquare
      ((4 : ℤ) ⊗ₜ[P] KaehlerDifferential.D ℤ P (MvPolynomial.X ())) = 0 := by
  rw [KaehlerDifferential.coefficientMapOfRingSquare_tmul_D]
  change (0 : S) ⊗ₜ[Q] _ = 0
  exact TensorProduct.zero_tmul _ _

def sourceBasis : Module.Basis Unit ℤ (KaehlerDifferential.Coefficient ℤ P ℤ) :=
  (KaehlerDifferential.mvPolynomialBasis ℤ Unit).baseChange ℤ

theorem sourceBasis_differential : sourceBasis () = sourceDifferential := by
  rw [sourceBasis, Module.Basis.baseChange_apply, KaehlerDifferential.mvPolynomialBasis_apply]
  rfl

def sourceCoordinate : KaehlerDifferential.Coefficient ℤ P ℤ →ₗ[ℤ] ℤ :=
  (Finsupp.lapply ()).comp sourceBasis.repr.toLinearMap

@[simp]
theorem sourceCoordinate_differential : sourceCoordinate sourceDifferential = 1 := by
  rw [← sourceBasis_differential]
  simp [sourceCoordinate]

/-- The element killed by the actual square is itself nonzero in the source differential module. -/
theorem sourceFourDifferential_ne_zero :
    ((4 : ℤ) ⊗ₜ[P] KaehlerDifferential.D ℤ P (MvPolynomial.X ())) ≠ 0 := by
  intro h
  have h' := congrArg sourceCoordinate h
  rw [TensorProduct.tmul_eq_smul_one_tmul] at h'
  change sourceCoordinate ((4 : ℤ) • sourceDifferential) = sourceCoordinate 0 at h'
  rw [map_smul, sourceCoordinate_differential, map_zero, smul_eq_mul, mul_one] at h'
  exact (by decide : (4 : ℤ) ≠ 0) h'

end CommAlgCat.CotangentRingSquareTest

end
