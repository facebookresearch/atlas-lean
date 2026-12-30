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

public import MathlibExt.Algebra.Category.CommAlgCat.PolynomialTower.Forms
public import Mathlib.RingTheory.Extension.Generators
public import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Data.Int.Cast.Lemmas

/-!
# Integral polynomial tower and ordinary form coordinates
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace MathlibExtTest.PolynomialTowerIntegralGrades

abbrev K := MvPolynomial (Fin 2) ℤ
abbrev A := MvPolynomial (Fin 2) K

/-- The original coefficient extension uses the same canonical polynomial algebra as its native generators. -/
@[instance_reducible]
def canonicalRelativeAlgebra : Algebra K A := AddMonoidAlgebra.algebra

attribute [local instance] canonicalRelativeAlgebra

/-- The direct integer algebra map agrees with the one through the coefficient polynomial ring. -/
theorem canonicalScalarTower : IsScalarTower ℤ K A :=
  IsScalarTower.of_algebraMap_eq' (R := ℤ) (S := K) (A := A)
    (RingHom.ext_int (algebraMap ℤ A) ((algebraMap K A).comp (algebraMap ℤ K)))

attribute [local instance] canonicalScalarTower

def basePresentation : Algebra.Generators ℤ K (Fin 2) :=
  Algebra.Generators.mvPolynomial ℤ (Fin 2)

def relativePresentation : Algebra.Generators K A (Fin 2) :=
  Algebra.Generators.mvPolynomial K (Fin 2)

abbrev Base := CommAlgCat.PolynomialTower.baseForms (A := A) basePresentation
abbrev Relative := CommAlgCat.PolynomialTower.relativeForms relativePresentation
abbrev Absolute := CommAlgCat.PolynomialTower.absoluteForms basePresentation relativePresentation

/-- The original ordinary coordinate map with all three native module objects fixed. -/
def ordinaryCoordinates : Absolute ≃ₗ[A] Base × Relative :=
  CommAlgCat.PolynomialTower.ordinaryEquiv basePresentation relativePresentation


def baseBasis : Module.Basis (Fin 2) A Base := basePresentation.cotangentSpaceBasis.baseChange A
def relativeBasis : Module.Basis (Fin 2) A Relative := by
  change Module.Basis (Fin 2) A relativePresentation.toExtension.CotangentSpace
  exact relativePresentation.cotangentSpaceBasis

def baseCoordinate : Base →ₗ[A] A :=
  (Finsupp.lapply (0 : Fin 2)).comp baseBasis.repr.toLinearMap

def relativeCoordinate : Relative →ₗ[A] A :=
  (Finsupp.lapply (0 : Fin 2)).comp relativeBasis.repr.toLinearMap

def baseOne : ⋀[A]^1 Base := (exteriorPower.oneEquiv A Base).symm (baseBasis 0)
def relativeOne : ⋀[A]^1 Relative := (exteriorPower.oneEquiv A Relative).symm (relativeBasis 0)
def baseZeroUnit : ⋀[A]^0 Base := (exteriorPower.zeroEquiv A Base).symm 1
def relativeZeroUnit : ⋀[A]^0 Relative := (exteriorPower.zeroEquiv A Relative).symm 1

def baseOneCoordinate : (⋀[A]^1 Base) →ₗ[A] A :=
  baseCoordinate.comp (exteriorPower.oneEquiv A Base).toLinearMap

def relativeOneCoordinate : (⋀[A]^1 Relative) →ₗ[A] A :=
  relativeCoordinate.comp (exteriorPower.oneEquiv A Relative).toLinearMap

/-- The original relative algebra is flat over K by native polynomial freeness. -/
theorem relative_flat : Module.Flat K A := inferInstance

/-- The original base form map is killed by the actual relative projection. -/
theorem ordinary_base_projection :
    CommAlgCat.PolynomialTower.relativeMap basePresentation relativePresentation
        (CommAlgCat.PolynomialTower.baseMap basePresentation relativePresentation (baseBasis 0)) = 0 := by
  rw [CommAlgCat.PolynomialTower.relativeMap_ordinaryEquiv,
    CommAlgCat.PolynomialTower.ordinaryEquiv_baseMap]

end MathlibExtTest.PolynomialTowerIntegralGrades

end
