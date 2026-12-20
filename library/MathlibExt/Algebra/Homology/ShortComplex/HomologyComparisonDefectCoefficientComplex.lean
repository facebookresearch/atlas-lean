/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.HomologyComparisonDefectExactNaturality

/-!
# A complex of original coefficients gives complexes of defect maps

Three right exact coefficient functors and two original transformations with
zero composite give kernel and cokernel defect complexes at every row. They
also give a complex in the category of canonical exact kernel rows. Its three
horizontal rows are exact by their native kernel universal properties.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits

universe uC vC uD vD

namespace CategoryTheory.ShortComplex.HomologyComparisonDefect

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F G H : C ⥤ D) [F.Additive] [G.Additive] [H.Additive]
  [PreservesFiniteColimits F] [PreservesFiniteColimits G] [PreservesFiniteColimits H]
  (S : ShortComplex C) (τ : F ⟶ G) (σ : G ⟶ H) (h : τ ≫ σ = 0)

/-- The original zero composite gives a kernel-defect short complex. -/
def kernelCoefficientComplex : ShortComplex D :=
  ShortComplex.mk (coefficientKernel F G S τ) (coefficientKernel G H S σ) (by
    rw [← coefficientKernel_comp, h, coefficientKernel_zero])

/-- The original zero composite also gives a cokernel-defect short complex. -/
def cokernelCoefficientComplex : ShortComplex D :=
  ShortComplex.mk (coefficientCokernel F G S τ) (coefficientCokernel G H S σ) (by
    rw [← coefficientCokernel_comp, h, coefficientCokernel_zero])

/-- Homology of the original mapped coefficient transformations has zero composite. -/
lemma coefficientHomology_comp_zero :
    homologyMap (S.mapNatTrans τ) ≫ homologyMap (S.mapNatTrans σ) = 0 := by
  have hc : S.mapNatTrans (τ ≫ σ) = S.mapNatTrans τ ≫ S.mapNatTrans σ := by
    apply ShortComplex.hom_ext <;> rfl
  have hz : S.mapNatTrans (0 : F ⟶ H) = 0 := by
    apply ShortComplex.hom_ext <;> rfl
  rw [← homologyMap_comp, ← hc, h, hz, homologyMap_zero]

/-- The two original transformations form a complex of canonical exact kernel rows. -/
def kernelRowsCoefficientComplex : ShortComplex (ShortComplex D) :=
  ShortComplex.mk (kernelRowCoefficient F G S τ) (kernelRowCoefficient G H S σ) (by
    apply ShortComplex.hom_ext
    · change coefficientKernel F G S τ ≫ coefficientKernel G H S σ = 0
      rw [← coefficientKernel_comp, h, coefficientKernel_zero]
    · change τ.app S.homology ≫ σ.app S.homology = 0
      have hv := congrArg (fun ν : F ⟶ H => ν.app S.homology) h
      change τ.app S.homology ≫ σ.app S.homology = 0 at hv
      exact hv
    · change homologyMap (S.mapNatTrans τ) ≫ homologyMap (S.mapNatTrans σ) = 0
      exact coefficientHomology_comp_zero F G H S τ σ h)

/-- The first horizontal row of the coefficient diagram is the actual exact kernel row. -/
lemma kernelRowsCoefficientComplex_first_exact :
    (kernelRowsCoefficientComplex F G H S τ σ h).X₁.Exact := kernelRow_exact F S

/-- The middle horizontal row is the actual exact row of the middle coefficient functor. -/
lemma kernelRowsCoefficientComplex_middle_exact :
    (kernelRowsCoefficientComplex F G H S τ σ h).X₂.Exact := kernelRow_exact G S

/-- The last horizontal row is the actual exact row of the last coefficient functor. -/
lemma kernelRowsCoefficientComplex_last_exact :
    (kernelRowsCoefficientComplex F G H S τ σ h).X₃.Exact := kernelRow_exact H S

/-- The same original transformations form a complex of canonical exact cokernel rows. -/
def cokernelRowsCoefficientComplex : ShortComplex (ShortComplex D) :=
  ShortComplex.mk (cokernelRowCoefficient F G S τ) (cokernelRowCoefficient G H S σ) (by
    apply ShortComplex.hom_ext
    · change τ.app S.homology ≫ σ.app S.homology = 0
      have hv := congrArg (fun ν : F ⟶ H => ν.app S.homology) h
      change τ.app S.homology ≫ σ.app S.homology = 0 at hv
      exact hv
    · change homologyMap (S.mapNatTrans τ) ≫ homologyMap (S.mapNatTrans σ) = 0
      exact coefficientHomology_comp_zero F G H S τ σ h
    · change coefficientCokernel F G S τ ≫ coefficientCokernel G H S σ = 0
      rw [← coefficientCokernel_comp, h, coefficientCokernel_zero])

/-- The three horizontal cokernel rows are the native exact sequences of their comparisons. -/
lemma cokernelRowsCoefficientComplex_rows_exact :
    (cokernelRowsCoefficientComplex F G H S τ σ h).X₁.Exact ∧
      (cokernelRowsCoefficientComplex F G H S τ σ h).X₂.Exact ∧
      (cokernelRowsCoefficientComplex F G H S τ σ h).X₃.Exact :=
  ⟨cokernelRow_exact F S, cokernelRow_exact G S, cokernelRow_exact H S⟩

end CategoryTheory.ShortComplex.HomologyComparisonDefect
