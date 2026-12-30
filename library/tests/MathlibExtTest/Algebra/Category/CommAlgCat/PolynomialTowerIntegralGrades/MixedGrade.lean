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

public import MathlibExtTest.Algebra.Category.CommAlgCat.PolynomialTowerIntegralGrades.Model

/-!
# The nonzero mixed quotient grade of the integral polynomial tower
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace MathlibExtTest.PolynomialTowerIntegralGrades

attribute [local instance] canonicalRelativeAlgebra canonicalScalarTower

def mixedTensor : (⋀[A]^1 Base) ⊗[A] (⋀[A]^1 Relative) := baseOne ⊗ₜ[A] relativeOne

def mixedDetector : ((⋀[A]^1 Base) ⊗[A] (⋀[A]^1 Relative)) →ₗ[A] A :=
  (TensorProduct.lid A A).toLinearMap.comp
    (TensorProduct.map baseOneCoordinate relativeOneCoordinate)

theorem mixedTensor_detection : mixedDetector mixedTensor = 1 := by
  simp [mixedDetector, mixedTensor, baseOneCoordinate, relativeOneCoordinate,
    baseCoordinate, relativeCoordinate, baseOne, relativeOne]

theorem mixedTensor_ne_zero : mixedTensor ≠ 0 := by
  intro h
  have h' := mixedTensor_detection
  rw [h, map_zero] at h'
  exact zero_ne_one h'

/-- The original quotient class, constructed through the actual native stage section. -/
def mixedClass : CommAlgCat.PolynomialTower.associatedForms basePresentation relativePresentation 2 1 :=
  @exteriorPower.ProductFiltration.transportedMixedClass.{0, 0, 0, 0}
    A (inferInstance : CommRing A)
    Base (inferInstance : AddCommGroup Base) (inferInstance : Module A Base)
    Relative (inferInstance : AddCommGroup Relative) (inferInstance : Module A Relative)
    Absolute (inferInstance : AddCommGroup Absolute) (inferInstance : Module A Absolute)
    ordinaryCoordinates
    2 1 (by decide) mixedTensor

/-- The actual quotient grade map retains the original nonzero mixed tensor. -/
theorem mixedClass_coordinate :
    CommAlgCat.PolynomialTower.associatedFormsEquiv basePresentation relativePresentation
        2 1 (by decide) mixedClass = mixedTensor :=
  @exteriorPower.ProductFiltration.transportedMixedClass_equiv.{0, 0, 0, 0}
    A (inferInstance : CommRing A)
    Base (inferInstance : AddCommGroup Base) (inferInstance : Module A Base)
    Relative (inferInstance : AddCommGroup Relative) (inferInstance : Module A Relative)
    Absolute (inferInstance : AddCommGroup Absolute) (inferInstance : Module A Absolute)
    ordinaryCoordinates
    2 1 (by decide) mixedTensor

theorem mixedClass_ne_zero : mixedClass ≠ 0 := by
  intro h
  let e := CommAlgCat.PolynomialTower.associatedFormsEquiv basePresentation relativePresentation 2 1 (by decide)
  have hc : e mixedClass = mixedTensor := mixedClass_coordinate
  exact mixedTensor_ne_zero (hc.symm.trans ((congrArg e h).trans e.map_zero))

end MathlibExtTest.PolynomialTowerIntegralGrades

end
