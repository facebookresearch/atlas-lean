/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.OppositeComparisonDefectCoefficientMaps

/-!
# Composition on opposite comparison defects

The coefficient maps on coker(kernelComparison) and ker(cokernelComparison)
respect identity and actual vertical composition. Native inclusion/projection
cancellation proves the intermediate kernel/cokernel map composition; it then
proves the defect composition. All maps are on the actual original comparisons.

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

/-- **Identity coefficients act identically on the kernel-comparison cokernel.**
For F,f and the actual opposite defect, the native target kernel map of
identity components is identity. Its π characteristic and epimorphic π give
the actual defect identity, without any comparison-preservation hypothesis.

Source: derived here.
-/
theorem kernelComparisonCokernelCoefficientMap_id
    [HasKernel f] [HasKernel (F.map f)] [HasCokernel (kernelComparison f F)] :
    kernelComparisonCokernelCoefficientMap F F (𝟙 F) f =
      𝟙 (cokernel (kernelComparison f F)) := by
  apply (cancel_epi (cokernel.π (kernelComparison f F))).mp
  simp only [kernelComparisonCokernelCoefficientMap_π, NatTrans.id_app,
    kernel.map_id, Category.id_comp, Category.comp_id]

/-- **Identity coefficients act identically on the cokernel-comparison kernel.**
For F,f and the actual opposite defect, the native source cokernel map of
identity components is identity. The ι characteristic and monomorphic ι
therefore prove the actual defect identity.

Source: derived here.
-/
theorem cokernelComparisonKernelCoefficientMap_id
    [HasCokernel f] [HasCokernel (F.map f)] [HasKernel (cokernelComparison f F)] :
    cokernelComparisonKernelCoefficientMap F F (𝟙 F) f =
      𝟙 (kernel (cokernelComparison f F)) := by
  apply (cancel_mono (kernel.ι (cokernelComparison f F))).mp
  simp only [cokernelComparisonKernelCoefficientMap_ι, NatTrans.id_app,
    cokernel.map_id, Category.comp_id, Category.id_comp]

/-- **Vertical coefficients compose on the actual kernel-comparison cokernel.**
For τ:F→G,υ:G→H and f, native kernel inclusion proves that the target
kernel map of τ;υ is the composite of the two target maps. Applying the
π characteristic then gives the actual opposite defect composition.

Source: derived here.
-/
theorem kernelComparisonCokernelCoefficientMap_comp
    [HasKernel f] [HasKernel (F.map f)] [HasKernel (G.map f)] [HasKernel (H.map f)]
    [HasCokernel (kernelComparison f F)] [HasCokernel (kernelComparison f G)]
    [HasCokernel (kernelComparison f H)] :
    kernelComparisonCokernelCoefficientMap F H (τ ≫ υ) f =
      kernelComparisonCokernelCoefficientMap F G τ f ≫
        kernelComparisonCokernelCoefficientMap G H υ f := by
  have hk :
      kernel.map (F.map f) (H.map f) ((τ ≫ υ).app X) ((τ ≫ υ).app Y)
          ((τ ≫ υ).naturality f) =
        kernel.map (F.map f) (G.map f) (τ.app X) (τ.app Y) (τ.naturality f) ≫
          kernel.map (G.map f) (H.map f) (υ.app X) (υ.app Y) (υ.naturality f) := by
    apply (cancel_mono (kernel.ι (H.map f))).mp
    simp only [Category.assoc, kernel.lift_ι, kernel.lift_ι_assoc, NatTrans.comp_app]
  apply (cancel_epi (cokernel.π (kernelComparison f F))).mp
  simp only [Category.assoc, kernelComparisonCokernelCoefficientMap_π,
    kernelComparisonCokernelCoefficientMap_π_assoc]
  rw [hk, Category.assoc]

/-- **Vertical coefficients compose on the actual cokernel-comparison kernel.**
For τ,υ and f, native cokernel projection proves that the source cokernel
map of τ;υ is the composite of the two source maps. The ι characteristic
then proves the opposite defect composition on the actual original objects.

Source: derived here.
-/
theorem cokernelComparisonKernelCoefficientMap_comp
    [HasCokernel f] [HasCokernel (F.map f)] [HasCokernel (G.map f)]
    [HasCokernel (H.map f)]
    [HasKernel (cokernelComparison f F)] [HasKernel (cokernelComparison f G)]
    [HasKernel (cokernelComparison f H)] :
    cokernelComparisonKernelCoefficientMap F H (τ ≫ υ) f =
      cokernelComparisonKernelCoefficientMap F G τ f ≫
        cokernelComparisonKernelCoefficientMap G H υ f := by
  have hc :
      cokernel.map (F.map f) (H.map f) ((τ ≫ υ).app X) ((τ ≫ υ).app Y)
          ((τ ≫ υ).naturality f) =
        cokernel.map (F.map f) (G.map f) (τ.app X) (τ.app Y) (τ.naturality f) ≫
          cokernel.map (G.map f) (H.map f) (υ.app X) (υ.app Y) (υ.naturality f) := by
    apply (cancel_epi (cokernel.π (F.map f))).mp
    simp only [Category.assoc, cokernel.π_map, cokernel.π_map_assoc, NatTrans.comp_app]
  apply (cancel_mono (kernel.ι (cokernelComparison f H))).mp
  simp only [Category.assoc, cokernelComparisonKernelCoefficientMap_ι,
    cokernelComparisonKernelCoefficientMap_ι_assoc]
  rw [hc, Category.assoc]

end CategoryTheory.Limits
