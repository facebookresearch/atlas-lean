/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.KernelCoefficientDefectRowMaps
public import MathlibExt.Algebra.Homology.ShortComplex.KernelCoefficientComparisonCokernel

/-!
# Original-row naturality of categorical comparison cokernels

The native square between κ_S and κ_T induces a map coker κ_S → coker κ_T.
For the same original row map φ, the fixed-source comparison-defect readout
commutes with this cokernel map. The proof is the actual cokernel characteristic
formula, with no preservation of cokernels by F assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD

namespace CategoryTheory.ShortComplex.KernelCoefficientDefects

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {S T : ShortComplex C} (P : C) (F : C ⥤ D) [F.Additive]

/-- The original row map gives the categorical cokernel map coker κ_S → coker κ_T. -/
def comparisonCokernelRowMap (φ : S ⟶ T) :
    cokernel (kernelComparison S.g F) ⟶ cokernel (kernelComparison T.g F) :=
  cokernel.map (kernelComparison S.g F) (kernelComparison T.g F)
    (F.map (kernel.map S.g T.g φ.τ₂ φ.τ₃ φ.comm₂₃.symm))
    (kernel.map (F.map S.g) (F.map T.g) (F.map φ.τ₂) (F.map φ.τ₃)
      (by rw [← F.map_comp, φ.comm₂₃.symm, F.map_comp]))
    (kernelComparison_row_square F φ).symm

/-- The native cokernel projection identifies the actual induced row map. -/
@[reassoc]
theorem comparisonCokernelRowMap_π (φ : S ⟶ T) :
    cokernel.π (kernelComparison S.g F) ≫ comparisonCokernelRowMap F φ =
      kernel.map (F.map S.g) (F.map T.g) (F.map φ.τ₂) (F.map φ.τ₃)
        (by rw [← F.map_comp, φ.comm₂₃.symm, F.map_comp]) ≫
          cokernel.π (kernelComparison T.g F) := by
  exact cokernel.π_desc _ _ _

/-- The comparison-defect readout is natural under the original row map φ. -/
theorem comparisonCokernelReadout_row (φ : S ⟶ T)
    (x : comparisonDefect (S := S) P F) :
    comparisonCokernelReadout (S := T) P F (comparisonDefectRowMap P F φ x) =
      comparisonCokernelReadout (S := S) P F x ≫ comparisonCokernelRowMap F φ := by
  refine QuotientAddGroup.induction_on x ?_
  intro k
  rw [comparisonDefectRowMap_mk, comparisonCokernelReadout_mk,
    comparisonCokernelReadout_mk]
  simpa only [Category.assoc] using
    congrArg (fun f => k ≫ f) (comparisonCokernelRowMap_π F φ).symm

/-- The combined coefficient readout is natural under the same original row map. -/
theorem coefficientCokernelReadout_row (φ : S ⟶ T)
    (x : (F.obj P ⟶ kernel (F.map S.g)) ⧸
      (kernelFiberCoefficientHomMap (S := S) P F).range) :
    coefficientCokernelReadout (S := T) P F (coefficientDefectRowMap P F φ x) =
      coefficientCokernelReadout (S := S) P F x ≫ comparisonCokernelRowMap F φ := by
  refine QuotientAddGroup.induction_on x ?_
  intro k
  rw [coefficientDefectRowMap_mk, coefficientCokernelReadout_mk,
    coefficientCokernelReadout_mk]
  simpa only [Category.assoc] using
    congrArg (fun f => k ≫ f) (comparisonCokernelRowMap_π F φ).symm

end CategoryTheory.ShortComplex.KernelCoefficientDefects
