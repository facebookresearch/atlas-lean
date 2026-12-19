/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.OppositeComparisonDefectSourceMaps

/-!
# Identity and composition of source maps on opposite comparison defects

Native source-square maps on coker(kernelComparison) and
ker(cokernelComparison) respect identities and composition of original
arrow squares. The native intermediate kernel/cokernel maps compose by
universal-property cancellation; defect characteristics then prove the same
laws without a chosen defect chart or exactness hypothesis.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  (F : C ⥤ D) [F.PreservesZeroMorphisms]
  {X Y X' Y' X'' Y'' : C} (f : X ⟶ Y) (g : X' ⟶ Y') (h : X'' ⟶ Y'')
  (p : X ⟶ X') (q : Y ⟶ Y') (hpq : f ≫ q = p ≫ g)
  (p' : X' ⟶ X'') (q' : Y' ⟶ Y'') (hpq' : g ≫ q' = p' ≫ h)

/-- **The identity original square acts identically on the kernel-comparison cokernel.**
For F,f and the indicated (co)kernels, the native intermediate kernel
map of identity components is identity. Its defect projection
characteristic gives the identity map on the actual cokerκker.

Source: derived here.
-/
theorem kernelComparisonCokernelSourceMap_id
    [HasKernel f] [HasKernel (F.map f)] [HasCokernel (kernelComparison f F)] :
    kernelComparisonCokernelSourceMap F f f (𝟙 X) (𝟙 Y) (by simp) =
      𝟙 (cokernel (kernelComparison f F)) := by
  apply (cancel_epi (cokernel.π (kernelComparison f F))).mp
  simp only [kernelComparisonCokernelSourceMap_π, F.map_id, kernel.map_id,
    Category.id_comp, Category.comp_id]

/-- **The identity original square acts identically on the cokernel-comparison kernel.**
For F,f and the indicated (co)kernels, the native intermediate cokernel
map of identity components is identity. The defect inclusion
characteristic gives the identity map on the actual kerκcoker.

Source: derived here.
-/
theorem cokernelComparisonKernelSourceMap_id
    [HasCokernel f] [HasCokernel (F.map f)] [HasKernel (cokernelComparison f F)] :
    cokernelComparisonKernelSourceMap F f f (𝟙 X) (𝟙 Y) (by simp) =
      𝟙 (kernel (cokernelComparison f F)) := by
  apply (cancel_mono (kernel.ι (cokernelComparison f F))).mp
  simp only [cokernelComparisonKernelSourceMap_ι, F.map_id, cokernel.map_id,
    Category.comp_id, Category.id_comp]

/-- **Composite original squares compose on the kernel-comparison cokernel.**
For f→g→h with actual endpoint squares, the composite square has
components p;p' and q;q'. Native kernel inclusion proves the intermediate
map composition, and the actual defect projection characteristic proves
composition on cokerκker without a defect-model outcome premise.

Source: derived here.
-/
theorem kernelComparisonCokernelSourceMap_comp
    [HasKernel f] [HasKernel g] [HasKernel h]
    [HasKernel (F.map f)] [HasKernel (F.map g)] [HasKernel (F.map h)]
    [HasCokernel (kernelComparison f F)] [HasCokernel (kernelComparison g F)]
    [HasCokernel (kernelComparison h F)] :
    kernelComparisonCokernelSourceMap F f h (p ≫ p') (q ≫ q')
        (by rw [← Category.assoc, hpq, Category.assoc, hpq', ← Category.assoc]) =
      kernelComparisonCokernelSourceMap F f g p q hpq ≫
        kernelComparisonCokernelSourceMap F g h p' q' hpq' := by
  have hk :
      kernel.map (F.map f) (F.map h) (F.map (p ≫ p')) (F.map (q ≫ q'))
          (by rw [← F.map_comp, ← Category.assoc, hpq, Category.assoc, hpq',
            ← Category.assoc, F.map_comp]) =
        kernel.map (F.map f) (F.map g) (F.map p) (F.map q)
            (by rw [← F.map_comp, hpq, F.map_comp]) ≫
          kernel.map (F.map g) (F.map h) (F.map p') (F.map q')
            (by rw [← F.map_comp, hpq', F.map_comp]) := by
    apply (cancel_mono (kernel.ι (F.map h))).mp
    simp only [Category.assoc, kernel.lift_ι, kernel.lift_ι_assoc, F.map_comp]
  apply (cancel_epi (cokernel.π (kernelComparison f F))).mp
  simp only [Category.assoc, kernelComparisonCokernelSourceMap_π,
    kernelComparisonCokernelSourceMap_π_assoc]
  rw [hk, Category.assoc]

/-- **Composite original squares compose on the cokernel-comparison kernel.**
For the same f→g→h squares, native cokernel projection proves the
intermediate map composition after applying F. The actual defect
inclusion characteristic then proves composition on kerκcoker, retaining
all original maps and only their genuine square equations.

Source: derived here.
-/
theorem cokernelComparisonKernelSourceMap_comp
    [HasCokernel f] [HasCokernel g] [HasCokernel h]
    [HasCokernel (F.map f)] [HasCokernel (F.map g)] [HasCokernel (F.map h)]
    [HasKernel (cokernelComparison f F)] [HasKernel (cokernelComparison g F)]
    [HasKernel (cokernelComparison h F)] :
    cokernelComparisonKernelSourceMap F f h (p ≫ p') (q ≫ q')
        (by rw [← Category.assoc, hpq, Category.assoc, hpq', ← Category.assoc]) =
      cokernelComparisonKernelSourceMap F f g p q hpq ≫
        cokernelComparisonKernelSourceMap F g h p' q' hpq' := by
  have hc :
      cokernel.map (F.map f) (F.map h) (F.map (p ≫ p')) (F.map (q ≫ q'))
          (by rw [← F.map_comp, ← Category.assoc, hpq, Category.assoc, hpq',
            ← Category.assoc, F.map_comp]) =
        cokernel.map (F.map f) (F.map g) (F.map p) (F.map q)
            (by rw [← F.map_comp, hpq, F.map_comp]) ≫
          cokernel.map (F.map g) (F.map h) (F.map p') (F.map q')
            (by rw [← F.map_comp, hpq', F.map_comp]) := by
    apply (cancel_epi (cokernel.π (F.map f))).mp
    simp only [Category.assoc, cokernel.π_map, cokernel.π_map_assoc, F.map_comp]
  apply (cancel_mono (kernel.ι (cokernelComparison h F))).mp
  simp only [Category.assoc, cokernelComparisonKernelSourceMap_ι,
    cokernelComparisonKernelSourceMap_ι_assoc]
  rw [hc, Category.assoc]

end CategoryTheory.Limits
