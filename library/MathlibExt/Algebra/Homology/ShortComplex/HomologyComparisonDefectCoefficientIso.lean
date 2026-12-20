/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.HomologyComparisonDefectNaturalTransformation

/-!
# Original coefficient isomorphisms transport both defects

The two directions of an actual coefficient isomorphism induce inverse maps on
kernel and cokernel defects. These inverses follow from the original identity
and composition equations. No homology comparison is assumed invertible.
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

/-- An actual coefficient isomorphism gives an isomorphism of kernel-defect objects. -/
def kernelCoefficientIso (e : F ≅ G) (S : ShortComplex C) : kernelObj F S ≅ kernelObj G S where
  hom := coefficientKernel F G S e.hom
  inv := coefficientKernel G F S e.inv
  hom_inv_id := by
    rw [← coefficientKernel_comp, e.hom_inv_id, coefficientKernel_id]
  inv_hom_id := by
    rw [← coefficientKernel_comp, e.inv_hom_id, coefficientKernel_id]

/-- The same actual coefficient isomorphism gives an isomorphism of cokernel-defect objects. -/
def cokernelCoefficientIso (e : F ≅ G) (S : ShortComplex C) :
    cokernelObj F S ≅ cokernelObj G S where
  hom := coefficientCokernel F G S e.hom
  inv := coefficientCokernel G F S e.inv
  hom_inv_id := by
    rw [← coefficientCokernel_comp, e.hom_inv_id, coefficientCokernel_id]
  inv_hom_id := by
    rw [← coefficientCokernel_comp, e.inv_hom_id, coefficientCokernel_id]

/-- Kernel-defect functors are naturally isomorphic along the original coefficient isomorphism. -/
def kernelCoefficientNatIso (e : F ≅ G) : kernelFunctor F ≅ kernelFunctor G where
  hom := kernelCoefficientNatTrans F G e.hom
  inv := kernelCoefficientNatTrans G F e.inv
  hom_inv_id := by
    rw [← kernelCoefficientNatTrans_comp, e.hom_inv_id, kernelCoefficientNatTrans_id]
  inv_hom_id := by
    rw [← kernelCoefficientNatTrans_comp, e.inv_hom_id, kernelCoefficientNatTrans_id]

/-- Cokernel-defect functors have the corresponding natural isomorphism. -/
def cokernelCoefficientNatIso (e : F ≅ G) : cokernelFunctor F ≅ cokernelFunctor G where
  hom := cokernelCoefficientNatTrans F G e.hom
  inv := cokernelCoefficientNatTrans G F e.inv
  hom_inv_id := by
    rw [← cokernelCoefficientNatTrans_comp, e.hom_inv_id, cokernelCoefficientNatTrans_id]
  inv_hom_id := by
    rw [← cokernelCoefficientNatTrans_comp, e.inv_hom_id, cokernelCoefficientNatTrans_id]

/-- The kernel natural-isomorphism component retains the original coefficient kernel map. -/
@[simp]
lemma kernelCoefficientNatIso_hom_app (e : F ≅ G) (S : ShortComplex C) :
    (kernelCoefficientNatIso F G e).hom.app S = coefficientKernel F G S e.hom := rfl

/-- The cokernel natural-isomorphism component retains the original coefficient cokernel map. -/
@[simp]
lemma cokernelCoefficientNatIso_hom_app (e : F ≅ G) (S : ShortComplex C) :
    (cokernelCoefficientNatIso F G e).hom.app S = coefficientCokernel F G S e.hom := rfl

end CategoryTheory.ShortComplex.HomologyComparisonDefect
