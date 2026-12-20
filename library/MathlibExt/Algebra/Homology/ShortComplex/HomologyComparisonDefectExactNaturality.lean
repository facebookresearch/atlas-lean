/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.HomologyComparisonDefectExactRows
public import MathlibExt.Algebra.Homology.ShortComplex.HomologyComparisonDefectNaturalTransformation

/-!
# Natural coefficient diagrams of exact defect rows

The canonical kernel and cokernel rows vary functorially with the original short
complex. An arbitrary coefficient transformation gives a natural diagram of
these exact rows. The original coefficient and mapped homology components make
both squares commute, including for noninvertible transformations.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits

universe uC vC uD vD

namespace CategoryTheory.ShortComplex.HomologyComparisonDefect

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F G : C ⥤ D) [F.Additive] [G.Additive]
  [PreservesFiniteColimits F] [PreservesFiniteColimits G]

/-- Exact kernel rows form a functor on the original category of short complexes. -/
def kernelRowFunctor : ShortComplex C ⥤ ShortComplex D where
  obj S := kernelRow F S
  map φ := kernelRowMap F φ
  map_id _ := kernelRowMap_id F
  map_comp φ ρ := kernelRowMap_comp F φ ρ

/-- Exact cokernel rows form another functor on that same category. -/
def cokernelRowFunctor : ShortComplex C ⥤ ShortComplex D where
  obj S := cokernelRow F S
  map φ := cokernelRowMap F φ
  map_id _ := cokernelRowMap_id F
  map_comp φ ρ := cokernelRowMap_comp F φ ρ

/-- Every object of the kernel-row functor is exact. -/
lemma kernelRowFunctor_obj_exact (S : ShortComplex C) : ((kernelRowFunctor F).obj S).Exact :=
  kernelRow_exact F S

/-- Every object of the cokernel-row functor is exact. -/
lemma cokernelRowFunctor_obj_exact (S : ShortComplex C) : ((cokernelRowFunctor F).obj S).Exact :=
  cokernelRow_exact F S

/-- Original coefficient components give a diagram between exact kernel rows. -/
def kernelRowCoefficient (S : ShortComplex C) (τ : F ⟶ G) :
    kernelRow F S ⟶ kernelRow G S where
  τ₁ := coefficientKernel F G S τ
  τ₂ := τ.app S.homology
  τ₃ := homologyMap (S.mapNatTrans τ)
  comm₁₂ := coefficientKernel_ι F G S τ
  comm₂₃ := (homologyCokernelComparison_coefficient_naturality S F G τ).symm

/-- The same original coefficient components give a diagram between exact cokernel rows. -/
def cokernelRowCoefficient (S : ShortComplex C) (τ : F ⟶ G) :
    cokernelRow F S ⟶ cokernelRow G S where
  τ₁ := τ.app S.homology
  τ₂ := homologyMap (S.mapNatTrans τ)
  τ₃ := coefficientCokernel F G S τ
  comm₁₂ := (homologyCokernelComparison_coefficient_naturality S F G τ).symm
  comm₂₃ := (π_coefficientCokernel F G S τ).symm

/-- The coefficient diagram of exact kernel rows is natural in the original row. -/
def kernelRowCoefficientNatTrans (τ : F ⟶ G) : kernelRowFunctor F ⟶ kernelRowFunctor G where
  app S := kernelRowCoefficient F G S τ
  naturality {S T} φ := by
    apply ShortComplex.hom_ext
    · exact mapKernel_coefficientKernel F G τ φ
    · exact τ.naturality (homologyMap φ)
    · exact coefficientHomologySquare F G τ φ

/-- The coefficient diagram of exact cokernel rows is natural in the original row. -/
def cokernelRowCoefficientNatTrans (τ : F ⟶ G) :
    cokernelRowFunctor F ⟶ cokernelRowFunctor G where
  app S := cokernelRowCoefficient F G S τ
  naturality {S T} φ := by
    apply ShortComplex.hom_ext
    · exact τ.naturality (homologyMap φ)
    · exact coefficientHomologySquare F G τ φ
    · exact mapCokernel_coefficientCokernel F G τ φ

/-- The first coordinate of the exact kernel diagram is the actual kernel-defect transport. -/
@[simp]
lemma kernelRowCoefficient_τ₁ (S : ShortComplex C) (τ : F ⟶ G) :
    (kernelRowCoefficient F G S τ).τ₁ = coefficientKernel F G S τ := rfl

/-- The last coordinate of the exact cokernel diagram is the actual cokernel-defect transport. -/
@[simp]
lemma cokernelRowCoefficient_τ₃ (S : ShortComplex C) (τ : F ⟶ G) :
    (cokernelRowCoefficient F G S τ).τ₃ = coefficientCokernel F G S τ := rfl

end CategoryTheory.ShortComplex.HomologyComparisonDefect
