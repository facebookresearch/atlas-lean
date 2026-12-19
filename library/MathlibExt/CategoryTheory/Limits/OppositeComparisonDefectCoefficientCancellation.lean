/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.OppositeComparisonDefectCoefficientIsomorphisms

/-!
# Cancellation for actual coefficient-retract defect maps

For i:F→G,r:G→F with i;r=id_F, the induced opposite-defect maps also
compose to identities. Their forward maps are mono and their return maps
are epi, by cancellation against that actual split identity. These local
arrow properties require no global faithfulness of the coefficient functors
and introduce no new split-map factory.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  (F G : C ⥤ D) [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
  {X Y : C} (f : X ⟶ Y) (i : F ⟶ G) (r : G ⟶ F) (hir : i ≫ r = 𝟙 F)

include hir

/-- **The forward kernel-comparison cokernel map of a coefficient retract is mono.**
For actual i;r=id_F and original f, postcompose equal arrows into
cokerκker,F with the return defect map. The earned split identity reduces
them to the original arrows, giving Mono without a faithful functor premise.

Source: derived here.
-/
theorem kernelComparisonCokernelCoefficientMap_mono_of_retract
    [HasKernel f] [HasKernel (F.map f)] [HasKernel (G.map f)]
    [HasCokernel (kernelComparison f F)] [HasCokernel (kernelComparison f G)] :
    Mono (kernelComparisonCokernelCoefficientMap F G i f) where
  right_cancellation {Z} a b h := by
    have hh := congrArg (fun t => t ≫ kernelComparisonCokernelCoefficientMap G F r f) h
    simpa only [Category.assoc,
      kernelComparisonCokernelCoefficientMap_retract F G f i r hir, Category.comp_id] using hh

/-- **The return kernel-comparison cokernel map of a coefficient retract is epi.**
For actual i;r=id_F and f, precompose equal arrows out of cokerκker,F
with the forward defect map. Its split identity reduces the resulting
equality to the original arrows, giving Epi of the return map.

Source: derived here.
-/
theorem kernelComparisonCokernelCoefficientMap_epi_of_retract
    [HasKernel f] [HasKernel (F.map f)] [HasKernel (G.map f)]
    [HasCokernel (kernelComparison f F)] [HasCokernel (kernelComparison f G)] :
    Epi (kernelComparisonCokernelCoefficientMap G F r f) where
  left_cancellation {Z} a b h := by
    have hh := congrArg (fun t => kernelComparisonCokernelCoefficientMap F G i f ≫ t) h
    simpa only [← Category.assoc,
      kernelComparisonCokernelCoefficientMap_retract F G f i r hir, Category.id_comp] using hh

/-- **The forward cokernel-comparison kernel map of a coefficient retract is mono.**
For actual i;r=id_F and f, its return defect map is a left inverse of
the forward arrow on kerκcoker. Postcomposition by that return map proves
native Mono on the actual opposite kernel defect.

Source: derived here.
-/
theorem cokernelComparisonKernelCoefficientMap_mono_of_retract
    [HasCokernel f] [HasCokernel (F.map f)] [HasCokernel (G.map f)]
    [HasKernel (cokernelComparison f F)] [HasKernel (cokernelComparison f G)] :
    Mono (cokernelComparisonKernelCoefficientMap F G i f) where
  right_cancellation {Z} a b h := by
    have hh := congrArg (fun t => t ≫ cokernelComparisonKernelCoefficientMap G F r f) h
    simpa only [Category.assoc,
      cokernelComparisonKernelCoefficientMap_retract F G f i r hir, Category.comp_id] using hh

/-- **The return cokernel-comparison kernel map of a coefficient retract is epi.**
For actual i;r=id_F and f, precomposition by its forward defect map
reduces equality through the return arrow to equality on kerκcoker,F.
The structural split identity earns native Epi, with no exactness assumption.

Source: derived here.
-/
theorem cokernelComparisonKernelCoefficientMap_epi_of_retract
    [HasCokernel f] [HasCokernel (F.map f)] [HasCokernel (G.map f)]
    [HasKernel (cokernelComparison f F)] [HasKernel (cokernelComparison f G)] :
    Epi (cokernelComparisonKernelCoefficientMap G F r f) where
  left_cancellation {Z} a b h := by
    have hh := congrArg (fun t => cokernelComparisonKernelCoefficientMap F G i f ≫ t) h
    simpa only [← Category.assoc,
      cokernelComparisonKernelCoefficientMap_retract F G f i r hir, Category.id_comp] using hh

end CategoryTheory.Limits
