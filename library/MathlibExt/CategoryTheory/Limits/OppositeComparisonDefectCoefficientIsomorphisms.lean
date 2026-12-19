/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.OppositeComparisonDefectCoefficientComposition

/-!
# Isomorphisms and structural retracts on opposite comparison defects

Actual coefficient isomorphisms transport the cokernel of kernelComparison
and the kernel of cokernelComparison by native mapIso. Structural coefficient
retracts also split their actual defect maps, preserving nonzero classes in
module clients. The comparison maps need not be isomorphisms.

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
  {X Y : C} (f : X ⟶ Y)

/-- **A coefficient isomorphism transports the actual cokernel of the kernel comparison.**
For e:F≅G and f, native kernel.mapIso gives the target isomorphism of
κker squares. Native cokernel.mapIso then transports cokerκker,F to
cokerκker,G, retaining the original nonexactness-detecting quotient objects.

Source: derived here.
-/
def kernelComparisonCokernelCoefficientIso (e : F ≅ G)
    [HasKernel f] [HasKernel (F.map f)] [HasKernel (G.map f)]
    [HasCokernel (kernelComparison f F)] [HasCokernel (kernelComparison f G)] :
    cokernel (kernelComparison f F) ≅ cokernel (kernelComparison f G) :=
  cokernel.mapIso (kernelComparison f F) (kernelComparison f G)
    (e.app (kernel f))
    (kernel.mapIso (F.map f) (G.map f) (e.app X) (e.app Y) (e.hom.naturality f))
    (kernelComparison_natTrans f F G e.hom)

/-- **The native opposite-defect isomorphism uses the actual coefficient forward map.**
For e,f and the indicated (co)kernels, the hom field of native mapIso is
the same native cokernel.map defining kernelComparisonCokernelCoefficientMap
for e.hom. No separate class-transport map is manufactured.

Source: derived here.
-/
theorem kernelComparisonCokernelCoefficientIso_hom (e : F ≅ G)
    [HasKernel f] [HasKernel (F.map f)] [HasKernel (G.map f)]
    [HasCokernel (kernelComparison f F)] [HasCokernel (kernelComparison f G)] :
    (kernelComparisonCokernelCoefficientIso F G f e).hom =
      kernelComparisonCokernelCoefficientMap F G e.hom f := rfl

/-- **A coefficient isomorphism transports the actual kernel of the cokernel comparison.**
For e:F≅G and f, native cokernel.mapIso gives the source isomorphism in
the κcoker square. Native kernel.mapIso transports its actual kernel,
using the original comparison-naturality equation and no assumed exactness.

Source: derived here.
-/
def cokernelComparisonKernelCoefficientIso (e : F ≅ G)
    [HasCokernel f] [HasCokernel (F.map f)] [HasCokernel (G.map f)]
    [HasKernel (cokernelComparison f F)] [HasKernel (cokernelComparison f G)] :
    kernel (cokernelComparison f F) ≅ kernel (cokernelComparison f G) :=
  kernel.mapIso (cokernelComparison f F) (cokernelComparison f G)
    (cokernel.mapIso (F.map f) (G.map f) (e.app X) (e.app Y) (e.hom.naturality f))
    (e.app (cokernel f)) (cokernelComparison_natTrans F G e.hom f)

/-- **A structural coefficient retract splits the actual kernel-comparison cokernel maps.**
For i:F→G,r:G→F with i;r=id_F, coefficient composition and identity
show that their cokerκker maps compose to id. This split equation is on
the original defect objects and can detect nonzero quotient classes.

Source: derived here.
-/
theorem kernelComparisonCokernelCoefficientMap_retract
    (i : F ⟶ G) (r : G ⟶ F) (hir : i ≫ r = 𝟙 F)
    [HasKernel f] [HasKernel (F.map f)] [HasKernel (G.map f)]
    [HasCokernel (kernelComparison f F)] [HasCokernel (kernelComparison f G)] :
    kernelComparisonCokernelCoefficientMap F G i f ≫
      kernelComparisonCokernelCoefficientMap G F r f =
        𝟙 (cokernel (kernelComparison f F)) := by
  rw [← kernelComparisonCokernelCoefficientMap_comp F G F i r f, hir,
    kernelComparisonCokernelCoefficientMap_id]

/-- **A structural coefficient retract splits the actual cokernel-comparison kernel maps.**
For i,r with i;r=id_F and original f, the two kerκcoker coefficient maps
compose to id. The structural retract equation supplies the only split data;
there is no preservation-of-cokernel or desired defect-isomorphism premise.

Source: derived here.
-/
theorem cokernelComparisonKernelCoefficientMap_retract
    (i : F ⟶ G) (r : G ⟶ F) (hir : i ≫ r = 𝟙 F)
    [HasCokernel f] [HasCokernel (F.map f)] [HasCokernel (G.map f)]
    [HasKernel (cokernelComparison f F)] [HasKernel (cokernelComparison f G)] :
    cokernelComparisonKernelCoefficientMap F G i f ≫
      cokernelComparisonKernelCoefficientMap G F r f =
        𝟙 (kernel (cokernelComparison f F)) := by
  rw [← cokernelComparisonKernelCoefficientMap_comp F G F i r f, hir,
    cokernelComparisonKernelCoefficientMap_id]

end CategoryTheory.Limits
