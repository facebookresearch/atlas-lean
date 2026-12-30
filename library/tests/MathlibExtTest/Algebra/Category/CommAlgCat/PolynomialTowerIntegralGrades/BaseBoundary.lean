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
# The base boundary grade of the integral polynomial tower
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace MathlibExtTest.PolynomialTowerIntegralGrades

attribute [local instance] canonicalRelativeAlgebra canonicalScalarTower

/-- The j=0 weight boundary retains the actual regular relative module. -/
def baseBoundaryTensor : (⋀[A]^1 Base) ⊗[A] (⋀[A]^0 Relative) :=
  baseOne ⊗ₜ[A] relativeZeroUnit

def baseBoundaryDetector :
    ((⋀[A]^1 Base) ⊗[A] (⋀[A]^0 Relative)) →ₗ[A] A :=
  (TensorProduct.lid A A).toLinearMap.comp
    (TensorProduct.map baseOneCoordinate (exteriorPower.zeroEquiv A Relative).toLinearMap)

theorem baseBoundary_detection : baseBoundaryDetector baseBoundaryTensor = 1 := by
  simp [baseBoundaryDetector, baseBoundaryTensor, relativeZeroUnit,
    baseOneCoordinate, baseCoordinate, baseOne]

theorem baseBoundary_ne_zero : baseBoundaryTensor ≠ 0 := by
  intro h
  have h' := baseBoundary_detection
  rw [h, map_zero] at h'
  exact zero_ne_one h'

def baseBoundaryClass :
    CommAlgCat.PolynomialTower.associatedForms basePresentation relativePresentation 1 1 :=
  @exteriorPower.ProductFiltration.transportedMixedClass.{0, 0, 0, 0}
    A (inferInstance : CommRing A)
    Base (inferInstance : AddCommGroup Base) (inferInstance : Module A Base)
    Relative (inferInstance : AddCommGroup Relative) (inferInstance : Module A Relative)
    Absolute (inferInstance : AddCommGroup Absolute) (inferInstance : Module A Absolute)
    ordinaryCoordinates
    1 1 (by decide) baseBoundaryTensor

theorem baseBoundaryClass_ne_zero : baseBoundaryClass ≠ 0 := by
  intro h
  let e := CommAlgCat.PolynomialTower.associatedFormsEquiv basePresentation relativePresentation 1 1 (by decide)
  have hc : e baseBoundaryClass = baseBoundaryTensor :=
    @exteriorPower.ProductFiltration.transportedMixedClass_equiv.{0, 0, 0, 0}
      A (inferInstance : CommRing A)
      Base (inferInstance : AddCommGroup Base) (inferInstance : Module A Base)
      Relative (inferInstance : AddCommGroup Relative) (inferInstance : Module A Relative)
      Absolute (inferInstance : AddCommGroup Absolute) (inferInstance : Module A Absolute)
      ordinaryCoordinates
      1 1 (by decide) baseBoundaryTensor
  exact baseBoundary_ne_zero (hc.symm.trans ((congrArg e h).trans e.map_zero))

end MathlibExtTest.PolynomialTowerIntegralGrades

end
