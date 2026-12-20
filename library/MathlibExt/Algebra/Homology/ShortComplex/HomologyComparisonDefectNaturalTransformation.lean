/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.HomologyComparisonDefectFunctor
public import MathlibExt.Algebra.Homology.ShortComplex.HomologyComparisonDefectMixed

/-!
# Natural coefficient maps between defect functors

Right exactness supplies the comparisons at every row. Their native kernel and
cokernel maps form natural transformations of defect functors. Identity, zero
and composition laws retain the corresponding original coefficient maps.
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

/-- An original coefficient transformation acts naturally on the kernel-defect functors. -/
def kernelCoefficientNatTrans (τ : F ⟶ G) : kernelFunctor F ⟶ kernelFunctor G where
  app S := coefficientKernel F G S τ
  naturality φ := mapKernel_coefficientKernel F G τ φ

/-- It also acts naturally on the cokernel-defect functors. -/
def cokernelCoefficientNatTrans (τ : F ⟶ G) : cokernelFunctor F ⟶ cokernelFunctor G where
  app S := coefficientCokernel F G S τ
  naturality φ := mapCokernel_coefficientCokernel F G τ φ

/-- The kernel transformation has the native coefficient-square map as each component. -/
@[simp]
lemma kernelCoefficientNatTrans_app (τ : F ⟶ G) (S : ShortComplex C) :
    (kernelCoefficientNatTrans F G τ).app S = coefficientKernel F G S τ := rfl

/-- The cokernel transformation has the corresponding native cokernel map as its component. -/
@[simp]
lemma cokernelCoefficientNatTrans_app (τ : F ⟶ G) (S : ShortComplex C) :
    (cokernelCoefficientNatTrans F G τ).app S = coefficientCokernel F G S τ := rfl

/-- The original identity coefficient induces the identity kernel transformation. -/
@[simp]
lemma kernelCoefficientNatTrans_id :
    kernelCoefficientNatTrans F F (𝟙 F) = 𝟙 (kernelFunctor F) := by
  apply NatTrans.ext
  funext S
  exact coefficientKernel_id F S

/-- The original identity coefficient induces the identity cokernel transformation. -/
@[simp]
lemma cokernelCoefficientNatTrans_id :
    cokernelCoefficientNatTrans F F (𝟙 F) = 𝟙 (cokernelFunctor F) := by
  apply NatTrans.ext
  funext S
  exact coefficientCokernel_id F S

/-- The zero coefficient induces the zero kernel transformation. -/
@[simp]
lemma kernelCoefficientNatTrans_zero : kernelCoefficientNatTrans F G 0 = 0 := by
  apply NatTrans.ext
  funext S
  exact coefficientKernel_zero F G S

/-- The zero coefficient induces the zero cokernel transformation. -/
@[simp]
lemma cokernelCoefficientNatTrans_zero : cokernelCoefficientNatTrans F G 0 = 0 := by
  apply NatTrans.ext
  funext S
  exact coefficientCokernel_zero F G S

variable (H : C ⥤ D) [H.Additive] [PreservesFiniteColimits H]

/-- Coefficient composition is retained by the natural kernel action. -/
@[reassoc]
lemma kernelCoefficientNatTrans_comp (τ : F ⟶ G) (σ : G ⟶ H) :
    kernelCoefficientNatTrans F H (τ ≫ σ) =
      kernelCoefficientNatTrans F G τ ≫ kernelCoefficientNatTrans G H σ := by
  apply NatTrans.ext
  funext S
  exact coefficientKernel_comp F G S H τ σ

/-- Coefficient composition is retained by the natural cokernel action. -/
@[reassoc]
lemma cokernelCoefficientNatTrans_comp (τ : F ⟶ G) (σ : G ⟶ H) :
    cokernelCoefficientNatTrans F H (τ ≫ σ) =
      cokernelCoefficientNatTrans F G τ ≫ cokernelCoefficientNatTrans G H σ := by
  apply NatTrans.ext
  funext S
  exact coefficientCokernel_comp F G S H τ σ

end CategoryTheory.ShortComplex.HomologyComparisonDefect
