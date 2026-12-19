/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.OppositeComparisonDefectSourceMaps

/-!
# Source and coefficient interchange on opposite comparison defects

For an original source square and an actual τ:F→G, first changing the
source then coefficients equals first changing coefficients then source on
coker(kernelComparison) and ker(cokernelComparison). Native intermediate
kernel/cokernel maps satisfy the mixed square by τ naturality at p or q.
The actual defect characteristics then prove the two interchange laws.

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
  (τ : F ⟶ G) {X Y X' Y' : C} (f : X ⟶ Y) (g : X' ⟶ Y')
  (p : X ⟶ X') (q : Y ⟶ Y') (hpq : f ≫ q = p ≫ g)

/-- **Source and coefficient maps commute on the actual kernel-comparison cokernel.**
For f,g,p,q,τ, the two intermediate native kernel-map routes agree after
inclusion by τ naturality at p. Precomposing the defect routes by πκf
then reduces them to those same maps, proving equality on the actual
opposite defect quotient without any exactness or expected-model premise.

Source: derived here.
-/
theorem kernelComparisonCokernel_source_coefficient_interchange
    [HasKernel f] [HasKernel g]
    [HasKernel (F.map f)] [HasKernel (F.map g)]
    [HasKernel (G.map f)] [HasKernel (G.map g)]
    [HasCokernel (kernelComparison f F)] [HasCokernel (kernelComparison g F)]
    [HasCokernel (kernelComparison f G)] [HasCokernel (kernelComparison g G)] :
    kernelComparisonCokernelSourceMap F f g p q hpq ≫
        kernelComparisonCokernelCoefficientMap F G τ g =
      kernelComparisonCokernelCoefficientMap F G τ f ≫
        kernelComparisonCokernelSourceMap G f g p q hpq := by
  have hk :
      kernel.map (F.map f) (F.map g) (F.map p) (F.map q)
          (by rw [← F.map_comp, hpq, F.map_comp]) ≫
        kernel.map (F.map g) (G.map g) (τ.app X') (τ.app Y') (τ.naturality g) =
      kernel.map (F.map f) (G.map f) (τ.app X) (τ.app Y) (τ.naturality f) ≫
        kernel.map (G.map f) (G.map g) (G.map p) (G.map q)
          (by rw [← G.map_comp, hpq, G.map_comp]) := by
    apply (cancel_mono (kernel.ι (G.map g))).mp
    simp only [Category.assoc, kernel.lift_ι, kernel.lift_ι_assoc]
    exact congrArg (fun h => kernel.ι (F.map f) ≫ h) (τ.naturality p)
  apply (cancel_epi (cokernel.π (kernelComparison f F))).mp
  simp only [Category.assoc, kernelComparisonCokernelSourceMap_π,
    kernelComparisonCokernelSourceMap_π_assoc, kernelComparisonCokernelCoefficientMap_π,
    kernelComparisonCokernelCoefficientMap_π_assoc]
  simpa only [Category.assoc] using
    congrArg (fun h => h ≫ cokernel.π (kernelComparison g G)) hk

/-- **Source and coefficient maps commute on the actual cokernel-comparison kernel.**
For the same square and τ, the two intermediate native cokernel-map routes
agree after projection by τ naturality at q. Postcomposing the defect
routes by ικg reduces them to that square, proving the actual mono-defect
interchange without preservation-of-cokernel or expected-kernel assumptions.

Source: derived here.
-/
theorem cokernelComparisonKernel_source_coefficient_interchange
    [HasCokernel f] [HasCokernel g]
    [HasCokernel (F.map f)] [HasCokernel (F.map g)]
    [HasCokernel (G.map f)] [HasCokernel (G.map g)]
    [HasKernel (cokernelComparison f F)] [HasKernel (cokernelComparison g F)]
    [HasKernel (cokernelComparison f G)] [HasKernel (cokernelComparison g G)] :
    cokernelComparisonKernelSourceMap F f g p q hpq ≫
        cokernelComparisonKernelCoefficientMap F G τ g =
      cokernelComparisonKernelCoefficientMap F G τ f ≫
        cokernelComparisonKernelSourceMap G f g p q hpq := by
  have hc :
      cokernel.map (F.map f) (F.map g) (F.map p) (F.map q)
          (by rw [← F.map_comp, hpq, F.map_comp]) ≫
        cokernel.map (F.map g) (G.map g) (τ.app X') (τ.app Y') (τ.naturality g) =
      cokernel.map (F.map f) (G.map f) (τ.app X) (τ.app Y) (τ.naturality f) ≫
        cokernel.map (G.map f) (G.map g) (G.map p) (G.map q)
          (by rw [← G.map_comp, hpq, G.map_comp]) := by
    apply (cancel_epi (cokernel.π (F.map f))).mp
    simp only [Category.assoc, cokernel.π_map, cokernel.π_map_assoc]
    simpa only [Category.assoc] using
      congrArg (fun h => h ≫ cokernel.π (G.map g)) (τ.naturality q)
  apply (cancel_mono (kernel.ι (cokernelComparison g G))).mp
  simp only [Category.assoc, cokernelComparisonKernelSourceMap_ι,
    cokernelComparisonKernelSourceMap_ι_assoc, cokernelComparisonKernelCoefficientMap_ι,
    cokernelComparisonKernelCoefficientMap_ι_assoc]
  simpa only [Category.assoc] using
    congrArg (fun h => kernel.ι (cokernelComparison f F) ≫ h) hc

end CategoryTheory.Limits
