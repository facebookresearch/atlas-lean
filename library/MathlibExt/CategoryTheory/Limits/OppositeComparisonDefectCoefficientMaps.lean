/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.ComparisonDefectCoefficientComposition

/-!
# Opposite defects of actual kernel and cokernel comparisons

The cokernel of kernelComparison detects its failure to be epi, whereas
its kernel detects failure to be mono. Dually, the kernel of
cokernelComparison detects failure to be mono. Actual coefficient naturality
supplies maps on these opposite defects using native cokernel.map and
kernel.map. No exactness or comparison model is assumed.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits

open WeightedKernel

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  (F G : C ⥤ D) [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
  (τ : F ⟶ G) {X Y : C} (f : X ⟶ Y)

/-- **Actual coefficient naturality maps the cokernel of the kernel comparison.**
For τ:F→G and original f with the indicated kernels and cokernels, the
native κker square has target kernel.map(τX,τY). Native cokernel.map
therefore gives cokerκker,F→cokerκker,G, retaining the actual epi-defect
rather than assuming the kernel comparison to preserve exactness.

Source: derived here.
-/
def kernelComparisonCokernelCoefficientMap
    [HasKernel f] [HasKernel (F.map f)] [HasKernel (G.map f)]
    [HasCokernel (kernelComparison f F)] [HasCokernel (kernelComparison f G)] :
    cokernel (kernelComparison f F) ⟶ cokernel (kernelComparison f G) :=
  cokernel.map (kernelComparison f F) (kernelComparison f G)
    (τ.app (kernel f))
    (kernel.map (F.map f) (G.map f) (τ.app X) (τ.app Y) (τ.naturality f))
    (kernelComparison_natTrans f F G τ)

/-- **The opposite kernel-comparison defect map has the actual quotient characteristic.**
For the same τ,f, πκF followed by the defect map equals the native
kernel map of τX,τY followed by πκG. This is cokernel descent on the
original comparison arrows, with no expected quotient reader premise.

Source: derived here.
-/
@[reassoc] theorem kernelComparisonCokernelCoefficientMap_π
    [HasKernel f] [HasKernel (F.map f)] [HasKernel (G.map f)]
    [HasCokernel (kernelComparison f F)] [HasCokernel (kernelComparison f G)] :
    cokernel.π (kernelComparison f F) ≫ kernelComparisonCokernelCoefficientMap F G τ f =
      kernel.map (F.map f) (G.map f) (τ.app X) (τ.app Y) (τ.naturality f) ≫
        cokernel.π (kernelComparison f G) :=
  cokernel.π_desc _ _ _

/-- **Actual coefficient naturality maps the kernel of the cokernel comparison.**
For τ and original f, the native κcoker square has source the cokernel
map of τX,τY and target τ(coker f). Native kernel.map of that square
gives kerκcoker,F→kerκcoker,G, with the actual mono-defect direction.

Source: derived here.
-/
def cokernelComparisonKernelCoefficientMap
    [HasCokernel f] [HasCokernel (F.map f)] [HasCokernel (G.map f)]
    [HasKernel (cokernelComparison f F)] [HasKernel (cokernelComparison f G)] :
    kernel (cokernelComparison f F) ⟶ kernel (cokernelComparison f G) :=
  kernel.map (cokernelComparison f F) (cokernelComparison f G)
    (cokernel.map (F.map f) (G.map f) (τ.app X) (τ.app Y) (τ.naturality f))
    (τ.app (cokernel f)) (cokernelComparison_natTrans F G τ f)

/-- **The opposite cokernel-comparison defect map has its actual inclusion characteristic.**
For τ,f, the defect map followed by ικG equals ικF followed by the
native cokernel map of τX,τY. This is kernel lift factorization on the
original comparison arrows, requiring no assumed comparison inverse.

Source: derived here.
-/
@[reassoc] theorem cokernelComparisonKernelCoefficientMap_ι
    [HasCokernel f] [HasCokernel (F.map f)] [HasCokernel (G.map f)]
    [HasKernel (cokernelComparison f F)] [HasKernel (cokernelComparison f G)] :
    cokernelComparisonKernelCoefficientMap F G τ f ≫ kernel.ι (cokernelComparison f G) =
      kernel.ι (cokernelComparison f F) ≫
        cokernel.map (F.map f) (G.map f) (τ.app X) (τ.app Y) (τ.naturality f) :=
  kernel.lift_ι _ _ _

end CategoryTheory.Limits
