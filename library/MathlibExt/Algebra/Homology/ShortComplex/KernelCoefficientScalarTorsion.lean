/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.ScalarTorsionSharpBoundary
public import MathlibExt.Algebra.Homology.ShortComplex.KernelCoefficientDefectRows

/-!
# Scalar torsion of the published coefficient-defect row

For an additive coefficient functor F and monic native kernel comparison κ, the
published source/combined/comparison defect row is short exact in abelian groups.
Scalar multiplication on that actual row gives the six-term torsion/mod-scalar
sequence and its connecting boundary. Original-source, original-row and natural
coefficient diagrams may be inserted through their published defect-row maps.
No preservation of kernel by F or projectivity of a mapped source is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD

namespace CategoryTheory.ShortComplex.KernelCoefficientDefects

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  {S : ShortComplex C} [HasKernel S.g] (P : C)
  (F : C ⥤ D) [F.Additive] [HasKernel (F.map S.g)]
  [Mono (kernelComparison S.g F)] (n : ℤ)

/-- Apply the native scalar snake construction to the three-defect short exact row. -/
def coefficientDefectScalarSnake : ShortComplex.SnakeInput AddCommGrpCat.{vD} :=
  ScalarTorsion.snakeInput (defectShortComplex (S := S) P F)
    (defectShortComplex_shortExact (S := S) P F) n

/-- The six-term scalar sequence of the coefficient defect row is exact. -/
theorem coefficientDefectScalarSequence_exact :
    (coefficientDefectScalarSnake (S := S) P F n).composableArrows.Exact :=
  (coefficientDefectScalarSnake (S := S) P F n).snake_lemma

/-- Its boundary is the connecting map from comparison torsion to source-mod-scalar. -/
def coefficientDefectScalarBoundary :
    (ScalarTorsion.torsionRow (defectShortComplex (S := S) P F) n).X₃ ⟶
      (ScalarTorsion.quotientRow (defectShortComplex (S := S) P F) n).X₁ :=
  ScalarTorsion.boundary (defectShortComplex (S := S) P F)
    (defectShortComplex_shortExact (S := S) P F) n

/-- A primitive in the combined quotient computes the scalar boundary class. -/
theorem coefficientDefectScalarBoundary_primitive {A : AddCommGrpCat.{vD}}
    (x₃ : A ⟶ (ScalarTorsion.torsionRow (defectShortComplex (S := S) P F) n).X₃)
    (x₂ : A ⟶ (defectShortComplex (S := S) P F).X₂)
    (x₁ : A ⟶ (defectShortComplex (S := S) P F).X₁)
    (h₂ : x₂ ≫ (defectShortComplex (S := S) P F).g =
      x₃ ≫ (kernel.ι (ScalarTorsion.scalarHom (defectShortComplex (S := S) P F) n)).τ₃)
    (h₁ : x₁ ≫ (defectShortComplex (S := S) P F).f = x₂ ≫ n • 𝟙 _) :
    x₃ ≫ coefficientDefectScalarBoundary (S := S) P F n =
      x₁ ≫ (cokernel.π
        (ScalarTorsion.scalarHom (defectShortComplex (S := S) P F) n)).τ₁ := by
  exact ScalarTorsion.boundary_primitive (defectShortComplex (S := S) P F)
    (defectShortComplex_shortExact (S := S) P F) n x₃ x₂ x₁ h₂ h₁

/-- The defect scalar boundary is monic exactly when its final torsion-row map vanishes. -/
theorem coefficientDefectScalarBoundary_mono_iff :
    Mono (coefficientDefectScalarBoundary (S := S) P F n) ↔
      (ScalarTorsion.torsionRow (defectShortComplex (S := S) P F) n).g = 0 :=
  ScalarTorsion.boundary_mono_iff_torsion_map_zero (defectShortComplex (S := S) P F)
    (defectShortComplex_shortExact (S := S) P F) n

/-- The defect scalar boundary is epic exactly when its first quotient-row map vanishes. -/
theorem coefficientDefectScalarBoundary_epi_iff :
    Epi (coefficientDefectScalarBoundary (S := S) P F n) ↔
      (ScalarTorsion.quotientRow (defectShortComplex (S := S) P F) n).f = 0 :=
  ScalarTorsion.boundary_epi_iff_quotient_map_zero (defectShortComplex (S := S) P F)
    (defectShortComplex_shortExact (S := S) P F) n

end CategoryTheory.ShortComplex.KernelCoefficientDefects
