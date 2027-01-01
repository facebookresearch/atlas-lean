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
# The relative boundary grade of the integral polynomial tower
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace MathlibExtTest.PolynomialTowerIntegralGrades

attribute [local instance] canonicalRelativeAlgebra canonicalScalarTower

/-- The i=0 weight boundary retains the actual regular base module. -/
def relativeBoundaryTensor : (⋀[A]^0 Base) ⊗[A] (⋀[A]^1 Relative) :=
  baseZeroUnit ⊗ₜ[A] relativeOne

def relativeBoundaryDetector :
    ((⋀[A]^0 Base) ⊗[A] (⋀[A]^1 Relative)) →ₗ[A] A :=
  (TensorProduct.lid A A).toLinearMap.comp
    (TensorProduct.map (exteriorPower.zeroEquiv A Base).toLinearMap relativeOneCoordinate)

theorem relativeBoundary_detection : relativeBoundaryDetector relativeBoundaryTensor = 1 := by
  simp [relativeBoundaryDetector, relativeBoundaryTensor, baseZeroUnit,
    relativeOneCoordinate, relativeCoordinate, relativeOne]

theorem relativeBoundary_ne_zero : relativeBoundaryTensor ≠ 0 := by
  intro h
  have h' := relativeBoundary_detection
  rw [h, map_zero] at h'
  exact zero_ne_one h'

def relativeBoundaryClass :
    CommAlgCat.PolynomialTower.associatedForms basePresentation relativePresentation 1 0 :=
  @exteriorPower.ProductFiltration.transportedMixedClass.{0, 0, 0, 0}
    A (inferInstance : CommRing A)
    Base (inferInstance : AddCommGroup Base) (inferInstance : Module A Base)
    Relative (inferInstance : AddCommGroup Relative) (inferInstance : Module A Relative)
    Absolute (inferInstance : AddCommGroup Absolute) (inferInstance : Module A Absolute)
    ordinaryCoordinates
    1 0 (by decide) relativeBoundaryTensor

theorem relativeBoundaryClass_ne_zero : relativeBoundaryClass ≠ 0 := by
  intro h
  let e := CommAlgCat.PolynomialTower.associatedFormsEquiv basePresentation relativePresentation 1 0 (by decide)
  have hc : e relativeBoundaryClass = relativeBoundaryTensor :=
    @exteriorPower.ProductFiltration.transportedMixedClass_equiv.{0, 0, 0, 0}
      A (inferInstance : CommRing A)
      Base (inferInstance : AddCommGroup Base) (inferInstance : Module A Base)
      Relative (inferInstance : AddCommGroup Relative) (inferInstance : Module A Relative)
      Absolute (inferInstance : AddCommGroup Absolute) (inferInstance : Module A Absolute)
      ordinaryCoordinates
      1 0 (by decide) relativeBoundaryTensor
  exact relativeBoundary_ne_zero (hc.symm.trans ((congrArg e h).trans e.map_zero))

end MathlibExtTest.PolynomialTowerIntegralGrades

end
