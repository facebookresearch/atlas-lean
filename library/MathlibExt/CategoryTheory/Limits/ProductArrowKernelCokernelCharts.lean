/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.ProductArrowNativeCokernel

/-!
# Actual native component charts for product-arrow kernels and cokernels

For an original f=(f₁,f₂), actual component kernel and cokernel cones are
native limits/colimits. Whenever the native product-arrow kernel or cokernel is
indicated, their unique-up-to-iso maps give canonical component charts. The hom,
inv and original inclusion/projection characteristics are earned from actual
universal properties, not expected model isomorphisms supplied as hypotheses.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  [HasZeroMorphisms (C × D)] {X Y : C × D} (f : X ⟶ Y)

/-- **Native original product-arrow kernel has its earned actual component chart.**
For HasKernel f and the two actual component kernels, both original forks
are limit: native kernelIsKernel f and productArrowKernelForkIsLimit f.
Their point-unique native Iso identifies ker f with(ker f₁,ker f₂) without
an expected product model or coefficient comparison outcome premise.

Source: derived here.
-/
def productArrowKernelIso [HasKernel f] [HasKernel f.1] [HasKernel f.2] :
    kernel f ≅ (kernel f.1,kernel f.2) :=
  IsLimit.conePointUniqueUpToIso (kernelIsKernel f) (productArrowKernelForkIsLimit f)

/-- **The original kernel component chart has its actual inclusion characteristic.**
For the earned kernel Iso, its hom followed by the original component
inclusion pair is exactly kernel.ι f. Native limit-point uniqueness gives this
actual original map characteristic without a desired comparison chart or kernel
inclusion equation assumed as data.

Source: derived here.
-/
@[reassoc] theorem productArrowKernelIso_hom_ι [HasKernel f] [HasKernel f.1] [HasKernel f.2] :
    (productArrowKernelIso f).hom ≫
      ((kernel.ι f.1,kernel.ι f.2) : (kernel f.1,kernel f.2) ⟶ X) = kernel.ι f :=
  IsLimit.conePointUniqueUpToIso_hom_comp (kernelIsKernel f)
    (productArrowKernelForkIsLimit f) WalkingParallelPair.zero

/-- **The original inverse kernel component chart preserves the component inclusion pair.**
For the earned kernel Iso, its inverse followed by native kernel.ι f is
the actual component pair. The native universal property retains original
inclusions and actual comparison direction, not an expected quotient model or
coefficient-preservation result supplied as a premise.

Source: derived here.
-/
@[reassoc] theorem productArrowKernelIso_inv_ι [HasKernel f] [HasKernel f.1] [HasKernel f.2] :
    (productArrowKernelIso f).inv ≫ kernel.ι f =
      ((kernel.ι f.1,kernel.ι f.2) : (kernel f.1,kernel f.2) ⟶ X) :=
  IsLimit.conePointUniqueUpToIso_inv_comp (kernelIsKernel f)
    (productArrowKernelForkIsLimit f) WalkingParallelPair.zero

/-- **Native original product-arrow cokernel has its earned actual component chart.**
For HasCokernel f and actual component cokernels, both original coforks are
colimit. Native point uniqueness identifies coker f with(coker f₁,coker f₂)
using actual projection pairs and universal properties, without an expected
product quotient model or coefficient comparison outcome premise.

Source: derived here.
-/
def productArrowCokernelIso [HasCokernel f] [HasCokernel f.1] [HasCokernel f.2] :
    cokernel f ≅ (cokernel f.1,cokernel f.2) :=
  IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel f) (productArrowCokernelCoforkIsColimit f)

/-- **The original cokernel component chart has its actual projection characteristic.**
Native cokernel.π f followed by the earned chart hom is exactly the
original component projection pair. This characteristic follows from colimit
point uniqueness and retains actual quotient maps without supplied expected
comparison or coefficient model outcomes.

Source: derived here.
-/
@[reassoc] theorem productArrowCokernelIso_π_hom [HasCokernel f] [HasCokernel f.1] [HasCokernel
  f.2] :
    cokernel.π f ≫ (productArrowCokernelIso f).hom =
      ((cokernel.π f.1,cokernel.π f.2) : Y ⟶ (cokernel f.1,cokernel f.2)) :=
  IsColimit.comp_coconePointUniqueUpToIso_hom (cokernelIsCokernel f)
    (productArrowCokernelCoforkIsColimit f) WalkingParallelPair.one

/-- **The inverse cokernel component chart preserves the actual original projection pair.**
The original component pair followed by the inverse chart equals native
cokernel.π f. Actual colimit uniqueness earns this map equality, without an
expected comparison inverse, product quotient-model or preservation outcome premise.

Source: derived here.
-/
@[reassoc] theorem productArrowCokernelIso_π_inv [HasCokernel f] [HasCokernel f.1] [HasCokernel
  f.2] :
    ((cokernel.π f.1,cokernel.π f.2) : Y ⟶ (cokernel f.1,cokernel f.2)) ≫
        (productArrowCokernelIso f).inv = cokernel.π f :=
  IsColimit.comp_coconePointUniqueUpToIso_inv (cokernelIsCokernel f)
    (productArrowCokernelCoforkIsColimit f) WalkingParallelPair.one

end CategoryTheory.Limits
