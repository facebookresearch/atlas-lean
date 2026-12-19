/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.CokernelComparisonDefectCoefficientMaps

/-!
# Actual composition of coefficient transformations on native comparison defects

For original τ:F→G,υ:G→H, native comparison-defect kernel/cokernel maps
respect actual vertical coefficient composition. Original inclusion/projection
characteristics reduce both routes to τ_Q;υ_Q, preserving the native comparison
objects and opposite directions. These laws earn a real coefficient diagram
of comparison defects, without a desired defect model or expected composition
outcome assumed as data.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  (F G H : C ⥤ D)
  [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] [H.PreservesZeroMorphisms]
  (τ : F ⟶ G) (υ : G ⟶ H) {X Y : C} (f : X ⟶ Y)

/-- **Actual coefficient kernel-defect maps respect original transformation composition.**
For f,F,G,H with actual original/image/comparison kernels, the composed defect
maps followed by kerκH inclusion have original value inclusion;τ(ker f);υ(ker f).
Native coefficient composite has the same value, so inclusion monicity proves
the actual diagram law without expected defect or coefficient-model outcomes.

Source: derived here.
-/
theorem kernelComparisonDefectCoefficientMap_comp
    [HasKernel f] [HasKernel (F.map f)] [HasKernel (G.map f)] [HasKernel (H.map f)]
    [HasKernel (kernelComparison f F)] [HasKernel (kernelComparison f G)]
    [HasKernel (kernelComparison f H)] :
    kernelComparisonDefectCoefficientMap F H (τ ≫ υ) f =
      kernelComparisonDefectCoefficientMap F G τ f ≫
        kernelComparisonDefectCoefficientMap G H υ f := by
  apply (cancel_mono (kernel.ι (kernelComparison f H))).mp
  simp only [Category.assoc, kernelComparisonDefectCoefficientMap_ι,
    kernelComparisonDefectCoefficientMap_ι_assoc, NatTrans.comp_app]

/-- **Actual coefficient cokernel-defect maps respect original transformation composition.**
For f and actual cokernels, precompose the two defect routes by πκF.
Both reduce to τ(coker f);υ(coker f);πκH, using the original native
projection characteristics and actual transformation composition. Epimorphic π proves
the diagram law, with no desired quotient/defect model outcome assumed.

Source: derived here.
-/
theorem cokernelComparisonDefectCoefficientMap_comp
    [HasCokernel f] [HasCokernel (F.map f)] [HasCokernel (G.map f)] [HasCokernel (H.map f)]
    [HasCokernel (cokernelComparison f F)] [HasCokernel (cokernelComparison f G)]
    [HasCokernel (cokernelComparison f H)] :
    cokernelComparisonDefectCoefficientMap F H (τ ≫ υ) f =
      cokernelComparisonDefectCoefficientMap F G τ f ≫
        cokernelComparisonDefectCoefficientMap G H υ f := by
  apply (cancel_epi (cokernel.π (cokernelComparison f F))).mp
  simp only [Category.assoc, cokernelComparisonDefectCoefficientMap_π,
    cokernelComparisonDefectCoefficientMap_π_assoc, NatTrans.comp_app]

end CategoryTheory.Limits
