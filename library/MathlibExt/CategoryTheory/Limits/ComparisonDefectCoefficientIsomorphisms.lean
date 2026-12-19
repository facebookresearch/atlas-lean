/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.ComparisonDefectCoefficientComposition

/-!
# Natural-isomorphism transport of actual comparison defects

For zero-preserving coefficient functors F,G and an actual e:F≅G, native
kernel.mapIso and cokernel.mapIso applied to the comparison square give
isomorphisms of its actual defects. Their forward maps are precisely the
coefficient maps of e.hom. Only the original and image (co)kernels are
required; no comparison-preservation or expected defect model is assumed.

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
  (e : F ≅ G) {X Y : C} (f : X ⟶ Y)

/-- **A natural coefficient isomorphism transports the actual kernel-comparison defect kernel.**
For e:F≅G and original f, its components give a native kernel isomorphism
between ker(Ff),ker(Gf). Together with e at ker(f), comparison naturality
gives a square of isomorphisms. Native kernel.mapIso of that square supplies
kerκF≅kerκG without assuming either κ to be an isomorphism.

Source: derived here.
-/
def kernelComparisonDefectCoefficientIso
    [HasKernel f] [HasKernel (F.map f)] [HasKernel (G.map f)]
    [HasKernel (kernelComparison f F)] [HasKernel (kernelComparison f G)] :
    kernel (kernelComparison f F) ≅ kernel (kernelComparison f G) :=
  kernel.mapIso (kernelComparison f F) (kernelComparison f G)
    (e.app (kernel f))
    (kernel.mapIso (F.map f) (G.map f) (e.app X) (e.app Y) (e.hom.naturality f))
    (kernelComparison_natTrans f F G e.hom)

/-- **The native defect isomorphism has the actual coefficient map as its forward arrow.**
For the same e,f and kernels, unfold native kernel.mapIso once. The forward
arrow is kernelComparisonDefectCoefficientMap for e.hom on the identical
comparison square; proof irrelevance identifies its compatibility proofs.

Source: derived here.
-/
theorem kernelComparisonDefectCoefficientIso_hom
    [HasKernel f] [HasKernel (F.map f)] [HasKernel (G.map f)]
    [HasKernel (kernelComparison f F)] [HasKernel (kernelComparison f G)] :
    (kernelComparisonDefectCoefficientIso F G e f).hom =
      kernelComparisonDefectCoefficientMap F G e.hom f := rfl

/-- **A natural coefficient isomorphism transports the actual cokernel-comparison defect cokernel.**
For e:F≅G and f, its components induce the native cokernel isomorphism
coker(Ff)≅coker(Gf). Comparison naturality and e at coker(f) form the
oppositely directed comparison square. Native cokernel.mapIso supplies
cokerκF≅cokerκG without requiring comparison preservation.

Source: derived here.
-/
def cokernelComparisonDefectCoefficientIso
    [HasCokernel f] [HasCokernel (F.map f)] [HasCokernel (G.map f)]
    [HasCokernel (cokernelComparison f F)] [HasCokernel (cokernelComparison f G)] :
    cokernel (cokernelComparison f F) ≅ cokernel (cokernelComparison f G) :=
  cokernel.mapIso (cokernelComparison f F) (cokernelComparison f G)
    (cokernel.mapIso (F.map f) (G.map f) (e.app X) (e.app Y) (e.hom.naturality f))
    (e.app (cokernel f)) (cokernelComparison_natTrans F G e.hom f)

/-- **The native cokernel-defect isomorphism has the coefficient map as its forward arrow.**
For the same e,f and cokernels, native cokernel.mapIso uses exactly the
coefficient square defining cokernelComparisonDefectCoefficientMap for e.hom.
Its forward arrow is therefore that map on the original comparison objects.

Source: derived here.
-/
theorem cokernelComparisonDefectCoefficientIso_hom
    [HasCokernel f] [HasCokernel (F.map f)] [HasCokernel (G.map f)]
    [HasCokernel (cokernelComparison f F)] [HasCokernel (cokernelComparison f G)] :
    (cokernelComparisonDefectCoefficientIso F G e f).hom =
      cokernelComparisonDefectCoefficientMap F G e.hom f := rfl

end CategoryTheory.Limits
