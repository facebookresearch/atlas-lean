/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.OppositeComparisonDefectCoefficientMaps

/-!
# Original source squares on opposite comparison defects

An original arrow square f;q=p;g induces an actual square of kernel or
cokernel comparisons under F. Applying native cokernel.map to the former
and kernel.map to the latter gives source maps on their opposite defects.
The characteristics retain the original source map and do not assume
comparison preservation or an expected defect model.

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
  {X Y X' Y' : C} (f : X ⟶ Y) (g : X' ⟶ Y')
  (p : X ⟶ X') (q : Y ⟶ Y') (hpq : f ≫ q = p ≫ g)

/-- **An actual original source square maps the cokernel of the kernel comparison.**
For f,g,p,q and F, native comparison naturality gives the square between
κker(f,F),κker(g,F), with target the mapped native kernel square. Native
cokernel.map supplies the actual source map of their epi-defect quotients.

Source: derived here.
-/
def kernelComparisonCokernelSourceMap
    [HasKernel f] [HasKernel g] [HasKernel (F.map f)] [HasKernel (F.map g)]
    [HasCokernel (kernelComparison f F)] [HasCokernel (kernelComparison g F)] :
    cokernel (kernelComparison f F) ⟶ cokernel (kernelComparison g F) :=
  cokernel.map (kernelComparison f F) (kernelComparison g F)
    (F.map (kernel.map f g p q hpq))
    (kernel.map (F.map f) (F.map g) (F.map p) (F.map q)
      (by rw [← F.map_comp, hpq, F.map_comp]))
    (kernelComparison_comp_kernel_map f F g p q hpq)

/-- **The opposite kernel-comparison source map has its original quotient characteristic.**
For the same square, πκf followed by its source map equals the native
kernel map of Fp,Fq followed by πκg. This is the native cokernel descent
factorization on actual comparison arrows.

Source: derived here.
-/
@[reassoc] theorem kernelComparisonCokernelSourceMap_π
    [HasKernel f] [HasKernel g] [HasKernel (F.map f)] [HasKernel (F.map g)]
    [HasCokernel (kernelComparison f F)] [HasCokernel (kernelComparison g F)] :
    cokernel.π (kernelComparison f F) ≫ kernelComparisonCokernelSourceMap F f g p q hpq =
      kernel.map (F.map f) (F.map g) (F.map p) (F.map q)
          (by rw [← F.map_comp, hpq, F.map_comp]) ≫
        cokernel.π (kernelComparison g F) :=
  cokernel.π_desc _ _ _

/-- **An actual original source square maps the kernel of the cokernel comparison.**
For f,g,p,q and F, native comparison naturality supplies the opposite
κcoker square. Native kernel.map then gives its actual mono-defect source
map, with the original cokernel map as input and no exactness assumption.

Source: derived here.
-/
def cokernelComparisonKernelSourceMap
    [HasCokernel f] [HasCokernel g] [HasCokernel (F.map f)] [HasCokernel (F.map g)]
    [HasKernel (cokernelComparison f F)] [HasKernel (cokernelComparison g F)] :
    kernel (cokernelComparison f F) ⟶ kernel (cokernelComparison g F) :=
  kernel.map (cokernelComparison f F) (cokernelComparison g F)
    (cokernel.map (F.map f) (F.map g) (F.map p) (F.map q)
      (by rw [← F.map_comp, hpq, F.map_comp]))
    (F.map (cokernel.map f g p q hpq))
    (cokernel_map_comp_cokernelComparison f F g p q hpq).symm

/-- **The opposite cokernel-comparison source map has its original inclusion characteristic.**
For the same square, the source map followed by ικg equals ικf followed
by the native cokernel map of Fp,Fq. This is kernel lift factorization on
actual comparison arrows, preserving the original square direction.

Source: derived here.
-/
@[reassoc] theorem cokernelComparisonKernelSourceMap_ι
    [HasCokernel f] [HasCokernel g] [HasCokernel (F.map f)] [HasCokernel (F.map g)]
    [HasKernel (cokernelComparison f F)] [HasKernel (cokernelComparison g F)] :
    cokernelComparisonKernelSourceMap F f g p q hpq ≫ kernel.ι (cokernelComparison g F) =
      kernel.ι (cokernelComparison f F) ≫
        cokernel.map (F.map f) (F.map g) (F.map p) (F.map q)
          (by rw [← F.map_comp, hpq, F.map_comp]) :=
  kernel.lift_ι _ _ _

end CategoryTheory.Limits
