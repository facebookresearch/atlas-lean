/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.ComparisonDefectCoefficientIsomorphisms

/-!
# Structural coefficient retracts on actual comparison defects

For coefficient maps i:F→G and r:G→F with i;r=id_F, the actual kernel
and cokernel defect maps also compose to identities. A vanishing defect of G
therefore descends to F. These are structural consequences of coefficient
naturality; neither comparison preservation nor a chosen defect model is
assumed, and no new retract factory is introduced.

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
  (i : F ⟶ G) (r : G ⟶ F) (hir : i ≫ r = 𝟙 F) {X Y : C} (f : X ⟶ Y)

include hir

/-- **A structural coefficient retract is a retract on the actual kernel-comparison defects.**
For i:F→G,r:G→F with i;r=id_F and original f, the two earned coefficient
defect maps compose to id on kerκF. The coefficient composition law and
identity law prove this split equation on the original comparison objects.

Source: derived here.
-/
theorem kernelComparisonDefectCoefficientMap_retract
    [HasKernel f] [HasKernel (F.map f)] [HasKernel (G.map f)]
    [HasKernel (kernelComparison f F)] [HasKernel (kernelComparison f G)] :
    kernelComparisonDefectCoefficientMap F G i f ≫
      kernelComparisonDefectCoefficientMap G F r f = 𝟙 (kernel (kernelComparison f F)) := by
  rw [← kernelComparisonDefectCoefficientMap_comp F G F i r f, hir,
    kernelComparisonDefectCoefficientMap_id]

/-- **A structural coefficient retract is a retract on the actual cokernel-comparison defects.**
For the same i,r and original f with the indicated cokernels, the two
coefficient defect maps compose to id on cokerκF. The opposite comparison
direction is retained, and no comparison isomorphism is needed.

Source: derived here.
-/
theorem cokernelComparisonDefectCoefficientMap_retract
    [HasCokernel f] [HasCokernel (F.map f)] [HasCokernel (G.map f)]
    [HasCokernel (cokernelComparison f F)] [HasCokernel (cokernelComparison f G)] :
    cokernelComparisonDefectCoefficientMap F G i f ≫
      cokernelComparisonDefectCoefficientMap G F r f =
        𝟙 (cokernel (cokernelComparison f F)) := by
  rw [← cokernelComparisonDefectCoefficientMap_comp F G F i r f, hir,
    cokernelComparisonDefectCoefficientMap_id]

/-- **Vanishing of the G kernel-comparison defect descends through a coefficient retract.**
For i;r=id_F and original f, if kerκG is a zero object then the retract
map into it is zero. The earned split identity forces id on kerκF to be
zero, which is native IsZero. No faithful or exact coefficient functor is required.

Source: derived here.
-/
theorem kernelComparisonDefect_isZero_of_coefficient_retract
    [HasKernel f] [HasKernel (F.map f)] [HasKernel (G.map f)]
    [HasKernel (kernelComparison f F)] [HasKernel (kernelComparison f G)]
    (hG : IsZero (kernel (kernelComparison f G))) :
    IsZero (kernel (kernelComparison f F)) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  rw [← kernelComparisonDefectCoefficientMap_retract F G i r hir f,
    hG.eq_zero_of_tgt (kernelComparisonDefectCoefficientMap F G i f), zero_comp]

/-- **Vanishing of the G cokernel-comparison defect descends through a coefficient retract.**
For i;r=id_F and original f, a zero cokerκG makes the map into it zero.
The coefficient defect split identity forces id on cokerκF to be zero;
native IsZero follows without any preservation-of-exactness assumption.

Source: derived here.
-/
theorem cokernelComparisonDefect_isZero_of_coefficient_retract
    [HasCokernel f] [HasCokernel (F.map f)] [HasCokernel (G.map f)]
    [HasCokernel (cokernelComparison f F)] [HasCokernel (cokernelComparison f G)]
    (hG : IsZero (cokernel (cokernelComparison f G))) :
    IsZero (cokernel (cokernelComparison f F)) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  rw [← cokernelComparisonDefectCoefficientMap_retract F G i r hir f,
    hG.eq_zero_of_tgt (cokernelComparisonDefectCoefficientMap F G i f), zero_comp]

end CategoryTheory.Limits
