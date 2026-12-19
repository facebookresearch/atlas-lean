/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.ProductArrowKernelCokernelCharts
public import MathlibExt.CategoryTheory.Limits.ProductArrowMonoEpiCriteria

/-!
# Actual component naturality of native product-arrow kernel and cokernel charts

For original product arrows f,g and an actual square f;q=p;g, native
kernel.map and cokernel.map commute with the actual component charts. The
original first and second component squares give the corresponding native maps,
and inclusion/projection characteristics plus cancellation earn the chart squares.
No expected component-model maps or coefficient preservation outcomes are supplied.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  [HasZeroMorphisms (C × D)] [HasZeroObject C] [HasZeroObject D]
  {X Y X' Y' : C × D} (f : X ⟶ Y) (g : X' ⟶ Y')
  (p : X ⟶ X') (q : Y ⟶ Y') (hpq : f ≫ q = p ≫ g)

/-- **Native original product kernel maps commute with the actual component chart.**
For f,g,p,q and the original square, compose native kernel.map with the
g target chart, or compose the f chart with the two component native kernel
maps. Original component square equations and actual inclusion characteristics
prove equality, without a chosen kernel comparison or expected chart-natural map.

Source: derived here.
-/
theorem productArrowKernelIso_naturality
    [HasKernel f] [HasKernel g] [HasKernel f.1] [HasKernel f.2]
    [HasKernel g.1] [HasKernel g.2] :
    kernel.map f g p q hpq ≫ (productArrowKernelIso g).hom =
      (productArrowKernelIso f).hom ≫
        ((kernel.map f.1 g.1 p.1 q.1 (congrArg Prod.fst hpq),
          kernel.map f.2 g.2 p.2 q.2 (congrArg Prod.snd hpq)) :
          (kernel f.1,kernel f.2) ⟶ (kernel g.1,kernel g.2)) := by
  letI := mono_product_arrow_of_components ((kernel.ι g.1,kernel.ι g.2) : (kernel g.1,kernel g.2)
    ⟶ X')
  apply (cancel_mono ((kernel.ι g.1,kernel.ι g.2) : (kernel g.1,kernel g.2) ⟶ X')).mp
  rw [Category.assoc, productArrowKernelIso_hom_ι]
  simp only [kernel.map, kernel.lift_ι, Category.assoc, productArrowKernelIso_hom_ι_assoc]

/-- **Native original product cokernel maps commute with the actual component chart.**
For the same original square, cokernel.map followed by the g chart agrees
with the f chart followed by the component cokernel-map pair. Actual projection
characteristics and original component squares prove the comparison, preserving
original quotient directions without expected model-naturality hypotheses.

Source: derived here.
-/
theorem productArrowCokernelIso_naturality
    [HasCokernel f] [HasCokernel g] [HasCokernel f.1] [HasCokernel f.2]
    [HasCokernel g.1] [HasCokernel g.2] :
    cokernel.map f g p q hpq ≫ (productArrowCokernelIso g).hom =
      (productArrowCokernelIso f).hom ≫
        ((cokernel.map f.1 g.1 p.1 q.1 (congrArg Prod.fst hpq),
          cokernel.map f.2 g.2 p.2 q.2 (congrArg Prod.snd hpq)) :
          (cokernel f.1,cokernel f.2) ⟶ (cokernel g.1,cokernel g.2)) := by
  apply (cancel_epi (cokernel.π f)).mp
  simp only [Category.assoc, cokernel.map, cokernel.π_desc, cokernel.π_desc_assoc,
    productArrowCokernelIso_π_hom,
    productArrowCokernelIso_π_hom_assoc]

end CategoryTheory.Limits
