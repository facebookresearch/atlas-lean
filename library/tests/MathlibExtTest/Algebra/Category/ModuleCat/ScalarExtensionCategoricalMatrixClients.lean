/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.AlgebraScalarExtension
public import MathlibExt.Algebra.Category.ModuleCat.AlgebraScalarExtensionAdjunction
public import MathlibExt.Algebra.Category.ModuleCat.OuterMiddleFunctor
public import MathlibExt.Algebra.Category.ModuleCat.AlgebraScalarExtensionCompare
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic

/-!
# Categorical scalar-extension clients with matrix coefficients

The public adjunction unit retains a nonzero integer pair. Its counit multiplies
two integer matrix units in the correct noncommutative order. The public
outer-functor coordinate square uses a nonidentity coefficient map and a detected
nonzero pure tensor. A commutative specialization checks the public comparison
with native extension of scalars on a nonzero scalar tensor.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.ScalarExtensionCategoricalMatrix

open CategoryTheory Limits MulOpposite
open scoped TensorProduct ChangeOfRings

/-- The noncommutative target algebra is the two-by-two integer matrix ring. -/
abbrev MatrixRing := Matrix (Fin 2) (Fin 2) ℤ

/-- The original coefficient object is a pair of integers. -/
abbrev pairObject : ModuleCat ℤ := ModuleCat.of ℤ (ℤ × ℤ)

/-- The regular matrix module is the original counit target. -/
abbrev matrixObject : ModuleCat MatrixRing := ModuleCat.of MatrixRing MatrixRing

/-- The original upper matrix unit. -/
def upperUnit : MatrixRing := !![0, 1; 0, 0]

/-- The original lower matrix unit. -/
def lowerUnit : MatrixRing := !![0, 0; 1, 0]

/-- The two original matrix units do not commute. -/
theorem matrixUnits_do_not_commute : upperUnit * lowerUnit ≠ lowerUnit * upperUnit := by
  intro h
  have h₀ := congrArg (fun m : MatrixRing => m 0 0) h
  norm_num [upperUnit, lowerUnit, Matrix.mul_apply, Fin.sum_univ_two] at h₀

/-- The public categorical unit sends the original integer pair to its unit tensor. -/
theorem matrixAdjunction_unit_pair :
    (ModuleCat.algebraScalarExtensionRestrictAdj ℤ MatrixRing).unit.app pairObject (2, 3) =
      (1 : MatrixRing) ⊗ₜ[ℤ] (2, 3 : ℤ × ℤ) :=
  ModuleCat.algebraScalarExtensionRestrictAdj_unit_apply ℤ MatrixRing pairObject (2, 3)

/-- The original unit tensor is detected by the upper-left matrix coefficient. -/
def upperLeftEntry : MatrixRing →ₗ[ℤ] ℤ where
  toFun m := m 0 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Tensor mapping and the integer tensor unit give a functional on the unit's actual target. -/
def unitPairDetector : MatrixRing ⊗[ℤ] (ℤ × ℤ) →ₗ[ℤ] ℤ :=
  (TensorProduct.lid ℤ ℤ).toLinearMap.comp
    (TensorProduct.map upperLeftEntry (LinearMap.fst ℤ ℤ ℤ))

/-- The public adjunction unit has the original nonzero first coordinate. -/
theorem matrixAdjunction_unit_detected :
    unitPairDetector
      ((ModuleCat.algebraScalarExtensionRestrictAdj ℤ MatrixRing).unit.app pairObject
        (2, 3)) = 2 := by
  rw [matrixAdjunction_unit_pair]
  simp [unitPairDetector, upperLeftEntry]

/-- The actual categorical unit value is nonzero. -/
theorem matrixAdjunction_unit_nonzero :
    (ModuleCat.algebraScalarExtensionRestrictAdj ℤ MatrixRing).unit.app pairObject (2, 3) ≠ 0 := by
  intro h
  have hd := matrixAdjunction_unit_detected
  rw [h, map_zero] at hd
  norm_num at hd

/-- The public categorical counit uses the original matrix multiplication order. -/
theorem matrixAdjunction_counit_upper_lower :
    (ModuleCat.algebraScalarExtensionRestrictAdj ℤ MatrixRing).counit.app matrixObject
      (upperUnit ⊗ₜ[ℤ]
        (show (ModuleCat.restrictScalars (algebraMap ℤ MatrixRing)).obj matrixObject from
          lowerUnit)) = upperUnit * lowerUnit :=
  ModuleCat.algebraScalarExtensionRestrictAdj_counit_tmul ℤ MatrixRing matrixObject
    upperUnit lowerUnit

/-- Reversing the two matrix factors gives the other original counit product. -/
theorem matrixAdjunction_counit_lower_upper :
    (ModuleCat.algebraScalarExtensionRestrictAdj ℤ MatrixRing).counit.app matrixObject
      (lowerUnit ⊗ₜ[ℤ]
        (show (ModuleCat.restrictScalars (algebraMap ℤ MatrixRing)).obj matrixObject from
          upperUnit)) = lowerUnit * upperUnit :=
  ModuleCat.algebraScalarExtensionRestrictAdj_counit_tmul ℤ MatrixRing matrixObject
    lowerUnit upperUnit

/-- The correct counit order retains the original upper-left unit coordinate. -/
theorem matrixAdjunction_counit_coordinate :
    ((ModuleCat.algebraScalarExtensionRestrictAdj ℤ MatrixRing).counit.app matrixObject
      (upperUnit ⊗ₜ[ℤ]
        (show (ModuleCat.restrictScalars (algebraMap ℤ MatrixRing)).obj matrixObject from
          lowerUnit))) 0 0 = 1 := by
  rw [matrixAdjunction_counit_upper_lower]
  norm_num [upperUnit, lowerUnit, Matrix.mul_apply, Fin.sum_univ_two]

/-- The reversed counit order has zero in the same original coordinate. -/
theorem matrixAdjunction_wrong_order_coordinate :
    ((ModuleCat.algebraScalarExtensionRestrictAdj ℤ MatrixRing).counit.app matrixObject
      (lowerUnit ⊗ₜ[ℤ]
        (show (ModuleCat.restrictScalars (algebraMap ℤ MatrixRing)).obj matrixObject from
          upperUnit))) 0 0 = 0 := by
  rw [matrixAdjunction_counit_lower_upper]
  norm_num [upperUnit, lowerUnit, Matrix.mul_apply, Fin.sum_univ_two]

/-- The coefficient morphism scales the two original coordinates differently. -/
def pairCoefficient : pairObject ⟶ pairObject :=
  ModuleCat.ofHom (((2 : ℤ) • LinearMap.fst ℤ ℤ ℤ).prod
    ((3 : ℤ) • LinearMap.snd ℤ ℤ ℤ))

/-- The nonidentity coefficient morphism retains both changed integer coordinates. -/
theorem pairCoefficient_apply : pairCoefficient (2, 3) = (4, 9 : ℤ × ℤ) := rfl

/-- The coefficient morphism is not the original identity. -/
theorem pairCoefficient_not_identity : pairCoefficient ≠ 𝟙 pairObject := by
  intro h
  have hp := congrArg (fun f : pairObject ⟶ pairObject => f (2, 3)) h
  rw [pairCoefficient_apply] at hp
  change (4, 9 : ℤ × ℤ) = (2, 3) at hp
  norm_num at hp

/-- The original enveloping tensor has nonidentity outer factors and two middle coordinates. -/
def outerInput : (TensorProduct.OuterMiddleAction.outerFunctor ℤ MatrixRing).obj pairObject :=
  upperUnit ⊗ₜ[ℤ] ((2, 3 : ℤ × ℤ) ⊗ₜ[ℤ] lowerUnit)

/-- The public outer-functor map retains the original nonidentity coefficient formula. -/
theorem outerFunctor_coefficient_value :
    (TensorProduct.OuterMiddleAction.outerFunctor ℤ MatrixRing).map pairCoefficient outerInput =
      upperUnit ⊗ₜ[ℤ] ((4, 9 : ℤ × ℤ) ⊗ₜ[ℤ] lowerUnit) := by
  rw [outerInput, TensorProduct.OuterMiddleAction.outerFunctor_map_tmul, pairCoefficient_apply]

/-- The public natural coordinate retains the original enveloping matrix tensor. -/
theorem outerFunctor_coordinate_value :
    (TensorProduct.OuterMiddleAction.outerFunctorCoordinateIso ℤ MatrixRing).hom.app pairObject
      outerInput = (upperUnit ⊗ₜ[ℤ] op lowerUnit) ⊗ₜ[ℤ] (2, 3 : ℤ × ℤ) := by
  rw [outerInput, TensorProduct.OuterMiddleAction.outerFunctorCoordinateIso_hom_tmul]

/-- Coordinate after the public outer map retains the changed original middle pair. -/
theorem coordinate_after_outer_map :
    (TensorProduct.OuterMiddleAction.outerFunctorCoordinateIso ℤ MatrixRing).hom.app pairObject
      ((TensorProduct.OuterMiddleAction.outerFunctor ℤ MatrixRing).map pairCoefficient outerInput) =
      (upperUnit ⊗ₜ[ℤ] op lowerUnit) ⊗ₜ[ℤ] (4, 9 : ℤ × ℤ) := by
  rw [outerFunctor_coefficient_value,
    TensorProduct.OuterMiddleAction.outerFunctorCoordinateIso_hom_tmul]

/-- Scalar extension after the public coordinate has the same original coefficient tensor. -/
theorem scalar_map_after_coordinate :
    (ModuleCat.algebraScalarExtension ℤ (MatrixRing ⊗[ℤ] MatrixRingᵐᵒᵖ)).map pairCoefficient
      ((TensorProduct.OuterMiddleAction.outerFunctorCoordinateIso ℤ MatrixRing).hom.app pairObject
        outerInput) = (upperUnit ⊗ₜ[ℤ] op lowerUnit) ⊗ₜ[ℤ] (4, 9 : ℤ × ℤ) := by
  rw [outerFunctor_coordinate_value, ModuleCat.AlgebraScalarExtension.map_tmul,
    pairCoefficient_apply]

/-- The actual public natural transformation satisfies the coordinate square on the pure input. -/
theorem categorical_coordinate_square :
    (TensorProduct.OuterMiddleAction.outerFunctorCoordinateIso ℤ MatrixRing).hom.app pairObject
      ((TensorProduct.OuterMiddleAction.outerFunctor ℤ MatrixRing).map pairCoefficient outerInput) =
      (ModuleCat.algebraScalarExtension ℤ (MatrixRing ⊗[ℤ] MatrixRingᵐᵒᵖ)).map pairCoefficient
        ((TensorProduct.OuterMiddleAction.outerFunctorCoordinateIso ℤ MatrixRing).hom.app pairObject
          outerInput) := by
  have h := (TensorProduct.OuterMiddleAction.outerFunctorCoordinateIso ℤ MatrixRing).hom.naturality
    pairCoefficient
  exact congrArg (fun f => f outerInput) h

/-- The original upper matrix entry is an integer-linear coefficient functional. -/
def upperEntry : MatrixRing →ₗ[ℤ] ℤ where
  toFun m := m 0 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The original lower opposite matrix entry is an independent coefficient functional. -/
def lowerOppositeEntry : MatrixRingᵐᵒᵖ →ₗ[ℤ] ℤ where
  toFun m := (unop m) 1 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The native tensor multiplication detects the original enveloping matrix coefficient. -/
def envelopingDetector : MatrixRing ⊗[ℤ] MatrixRingᵐᵒᵖ →ₗ[ℤ] ℤ :=
  (LinearMap.mul' ℤ ℤ).comp (TensorProduct.map upperEntry lowerOppositeEntry)

/-- Tensor mapping detects the first changed middle coordinate of the categorical square. -/
def coordinateDetector :
    (MatrixRing ⊗[ℤ] MatrixRingᵐᵒᵖ) ⊗[ℤ] (ℤ × ℤ) →ₗ[ℤ] ℤ :=
  (TensorProduct.lid ℤ ℤ).toLinearMap.comp
    (TensorProduct.map envelopingDetector (LinearMap.fst ℤ ℤ ℤ))

/-- The computed output of the categorical square has original nonzero coordinate four. -/
theorem categorical_coordinate_detected :
    coordinateDetector ((upperUnit ⊗ₜ[ℤ] op lowerUnit) ⊗ₜ[ℤ] (4, 9 : ℤ × ℤ)) = 4 := by
  simp [coordinateDetector, envelopingDetector, upperEntry, lowerOppositeEntry,
    upperUnit, lowerUnit]

/-- The public categorical square is exercised on a nonzero output tensor. -/
theorem categorical_coordinate_output_nonzero :
    (upperUnit ⊗ₜ[ℤ] op lowerUnit) ⊗ₜ[ℤ] (4, 9 : ℤ × ℤ) ≠ 0 := by
  intro h
  have hd := categorical_coordinate_detected
  rw [h, map_zero] at hd
  norm_num at hd

/-- The commutative comparison's public pure-tensor rule applies to the original scalar five. -/
theorem commutative_compare_pure_tensor :
    (ModuleCat.algebraScalarExtensionIsoExtendScalars ℤ ℤ).hom.app pairObject
      ((5 : ℤ) ⊗ₜ[ℤ] (2, 3 : ℤ × ℤ)) =
      (5 : ℤ) ⊗ₜ[ℤ, algebraMap ℤ ℤ] (2, 3 : ℤ × ℤ) :=
  ModuleCat.algebraScalarExtensionIsoExtendScalars_hom_tmul ℤ ℤ pairObject 5 (2, 3)

/-- The original commutative scalar tensor is nonzero before the comparison. -/
theorem commutative_input_tensor_nonzero :
    (5 : ℤ) ⊗ₜ[ℤ] (2, 3 : ℤ × ℤ) ≠ 0 := by
  intro h
  have ht := congrArg (TensorProduct.lid ℤ (ℤ × ℤ)) h
  norm_num at ht

/-- The public comparison carries the original nonzero tensor to a nonzero native tensor. -/
theorem commutative_native_tensor_nonzero :
    (5 : ℤ) ⊗ₜ[ℤ, algebraMap ℤ ℤ] (2, 3 : ℤ × ℤ) ≠ 0 := by
  intro h
  have hi := (ModuleCat.mono_iff_injective
    ((ModuleCat.algebraScalarExtensionIsoExtendScalars ℤ ℤ).hom.app pairObject)).1
      (inferInstance : Mono ((ModuleCat.algebraScalarExtensionIsoExtendScalars ℤ ℤ).hom.app
        pairObject))
  apply commutative_input_tensor_nonzero
  apply hi
  rw [commutative_compare_pure_tensor, h, map_zero]

end MathlibExtTest.ScalarExtensionCategoricalMatrix
