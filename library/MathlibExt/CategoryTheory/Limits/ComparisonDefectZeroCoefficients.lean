/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.OppositeComparisonDefectCoefficientMaps
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory

/-!
# Zero coefficient transformations on actual comparison defects

In a preadditive target, the zero coefficient transformation induces zero
on all four kernels and cokernels of kernelComparison and cokernelComparison.
The two opposite maps use native kernel.map_zero/cokernel.map_zero for their
intermediate arrows. Actual inclusion or projection cancellation proves the
result, without a supplied defect-vanishing hypothesis.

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
  {X Y : C} (f : X ⟶ Y)

/-- **Zero coefficients induce zero on the kernel of the kernel comparison.**
For zero-preserving F,G:C→D with D preadditive and original f, the
inclusion characteristic of the coefficient map at τ=0 contains a zero
component. Native kernel inclusion cancellation gives the zero defect map.

Source: derived here.
-/
theorem kernelComparisonDefectCoefficientMap_zero
    [HasKernel f] [HasKernel (F.map f)] [HasKernel (G.map f)]
    [HasKernel (kernelComparison f F)] [HasKernel (kernelComparison f G)] :
    kernelComparisonDefectCoefficientMap F G 0 f = 0 := by
  apply (cancel_mono (kernel.ι (kernelComparison f G))).mp
  simp only [kernelComparisonDefectCoefficientMap_ι, NatTrans.app_zero,
    comp_zero, zero_comp]

/-- **Zero coefficients induce zero on the cokernel of the cokernel comparison.**
For the same F,G and f with actual cokernels, the projection characteristic
of τ=0 is zero. Native cokernel projection cancellation gives the actual
zero defect map, with no assumed coefficient exactness.

Source: derived here.
-/
theorem cokernelComparisonDefectCoefficientMap_zero
    [HasCokernel f] [HasCokernel (F.map f)] [HasCokernel (G.map f)]
    [HasCokernel (cokernelComparison f F)] [HasCokernel (cokernelComparison f G)] :
    cokernelComparisonDefectCoefficientMap F G 0 f = 0 := by
  apply (cancel_epi (cokernel.π (cokernelComparison f F))).mp
  simp only [cokernelComparisonDefectCoefficientMap_π, NatTrans.app_zero,
    zero_comp, comp_zero]

/-- **Zero coefficients induce zero on the cokernel of the kernel comparison.**
For F,G,f, the target kernel map of zero components is zero by native
kernel.map_zero. The opposite defect π characteristic and epimorphic
projection then give the actual zero quotient map.

Source: derived here.
-/
theorem kernelComparisonCokernelCoefficientMap_zero
    [HasKernel f] [HasKernel (F.map f)] [HasKernel (G.map f)]
    [HasCokernel (kernelComparison f F)] [HasCokernel (kernelComparison f G)] :
    kernelComparisonCokernelCoefficientMap F G 0 f = 0 := by
  apply (cancel_epi (cokernel.π (kernelComparison f F))).mp
  simp only [kernelComparisonCokernelCoefficientMap_π, NatTrans.app_zero,
    kernel.map_zero, zero_comp, comp_zero]

/-- **Zero coefficients induce zero on the kernel of the cokernel comparison.**
For F,G,f, the source cokernel map of zero components is zero by native
cokernel.map_zero. The opposite defect ι characteristic and monomorphic
inclusion then give the actual zero kernel map.

Source: derived here.
-/
theorem cokernelComparisonKernelCoefficientMap_zero
    [HasCokernel f] [HasCokernel (F.map f)] [HasCokernel (G.map f)]
    [HasKernel (cokernelComparison f F)] [HasKernel (cokernelComparison f G)] :
    cokernelComparisonKernelCoefficientMap F G 0 f = 0 := by
  apply (cancel_mono (kernel.ι (cokernelComparison f G))).mp
  simp only [cokernelComparisonKernelCoefficientMap_ι, NatTrans.app_zero,
    cokernel.map_zero, comp_zero, zero_comp]

end CategoryTheory.Limits
