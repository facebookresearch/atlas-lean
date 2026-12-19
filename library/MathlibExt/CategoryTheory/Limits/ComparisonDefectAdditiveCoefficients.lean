/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.ComparisonDefectZeroCoefficients

/-!
# Additivity of actual comparison-defect coefficient maps

For a preadditive target, an actual sum τ+υ of coefficient transformations
induces the sum of its maps on all four comparison defects. Native
inclusion/projection cancellation proves the two direct maps; the opposite
maps additionally use additivity of native intermediate kernel/cokernel maps.
No additive or exactness assumption on the coefficient functors is needed
beyond their stated preservation of zero morphisms.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  (F G : C ⥤ D) [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
  (τ υ : F ⟶ G) {X Y : C} (f : X ⟶ Y)

/-- **Actual sums of coefficients act additively on the kernel of the kernel comparison.**
For τ,υ:F→G and original f, the inclusion characteristic of τ+υ is
ικF;(τ+υ) at ker f. Preadditive composition distributes this sum, so
native kernel inclusion cancellation identifies the map with the sum.

Source: derived here.
-/
theorem kernelComparisonDefectCoefficientMap_add
    [HasKernel f] [HasKernel (F.map f)] [HasKernel (G.map f)]
    [HasKernel (kernelComparison f F)] [HasKernel (kernelComparison f G)] :
    kernelComparisonDefectCoefficientMap F G (τ + υ) f =
      kernelComparisonDefectCoefficientMap F G τ f +
        kernelComparisonDefectCoefficientMap F G υ f := by
  apply (cancel_mono (kernel.ι (kernelComparison f G))).mp
  simp only [Preadditive.add_comp, kernelComparisonDefectCoefficientMap_ι,
    NatTrans.app_add, Preadditive.comp_add]

/-- **Actual sums of coefficients act additively on the cokernel of the cokernel comparison.**
For τ,υ and f, the projection characteristic of τ+υ is its component
at coker f followed by πκG. Preadditive distribution and epimorphic πκF
prove that the actual defect map is the sum of the two coefficient maps.

Source: derived here.
-/
theorem cokernelComparisonDefectCoefficientMap_add
    [HasCokernel f] [HasCokernel (F.map f)] [HasCokernel (G.map f)]
    [HasCokernel (cokernelComparison f F)] [HasCokernel (cokernelComparison f G)] :
    cokernelComparisonDefectCoefficientMap F G (τ + υ) f =
      cokernelComparisonDefectCoefficientMap F G τ f +
        cokernelComparisonDefectCoefficientMap F G υ f := by
  apply (cancel_epi (cokernel.π (cokernelComparison f F))).mp
  simp only [Preadditive.comp_add, cokernelComparisonDefectCoefficientMap_π,
    NatTrans.app_add, Preadditive.add_comp]

/-- **Actual sums of coefficients act additively on the cokernel of the kernel comparison.**
For τ,υ and f, native kernel inclusion proves additivity of the target
kernel maps of their components. Applying the actual opposite-defect π
characteristic and preadditive distribution proves additivity on cokerκker.

Source: derived here.
-/
theorem kernelComparisonCokernelCoefficientMap_add
    [HasKernel f] [HasKernel (F.map f)] [HasKernel (G.map f)]
    [HasCokernel (kernelComparison f F)] [HasCokernel (kernelComparison f G)] :
    kernelComparisonCokernelCoefficientMap F G (τ + υ) f =
      kernelComparisonCokernelCoefficientMap F G τ f +
        kernelComparisonCokernelCoefficientMap F G υ f := by
  have hk :
      kernel.map (F.map f) (G.map f) ((τ + υ).app X) ((τ + υ).app Y)
          ((τ + υ).naturality f) =
        kernel.map (F.map f) (G.map f) (τ.app X) (τ.app Y) (τ.naturality f) +
          kernel.map (F.map f) (G.map f) (υ.app X) (υ.app Y) (υ.naturality f) := by
    apply (cancel_mono (kernel.ι (G.map f))).mp
    simp only [Preadditive.add_comp, kernel.lift_ι, NatTrans.app_add, Preadditive.comp_add]
  apply (cancel_epi (cokernel.π (kernelComparison f F))).mp
  simp only [Preadditive.comp_add, kernelComparisonCokernelCoefficientMap_π]
  rw [hk, Preadditive.add_comp]

/-- **Actual sums of coefficients act additively on the kernel of the cokernel comparison.**
For τ,υ and f, native cokernel projection proves additivity of the input
cokernel maps. The opposite-defect ι characteristic and preadditive
composition then prove additivity of the actual map on kerκcoker.

Source: derived here.
-/
theorem cokernelComparisonKernelCoefficientMap_add
    [HasCokernel f] [HasCokernel (F.map f)] [HasCokernel (G.map f)]
    [HasKernel (cokernelComparison f F)] [HasKernel (cokernelComparison f G)] :
    cokernelComparisonKernelCoefficientMap F G (τ + υ) f =
      cokernelComparisonKernelCoefficientMap F G τ f +
        cokernelComparisonKernelCoefficientMap F G υ f := by
  have hc :
      cokernel.map (F.map f) (G.map f) ((τ + υ).app X) ((τ + υ).app Y)
          ((τ + υ).naturality f) =
        cokernel.map (F.map f) (G.map f) (τ.app X) (τ.app Y) (τ.naturality f) +
          cokernel.map (F.map f) (G.map f) (υ.app X) (υ.app Y) (υ.naturality f) := by
    apply (cancel_epi (cokernel.π (F.map f))).mp
    simp only [Preadditive.comp_add, cokernel.π_map, NatTrans.app_add, Preadditive.add_comp]
  apply (cancel_mono (kernel.ι (cokernelComparison f G))).mp
  simp only [Preadditive.add_comp, cokernelComparisonKernelCoefficientMap_ι]
  rw [hc, Preadditive.comp_add]

end CategoryTheory.Limits
