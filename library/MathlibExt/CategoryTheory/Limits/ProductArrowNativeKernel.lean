/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Products.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import MathlibExt.CategoryTheory.Limits.ProductCategoryZeroCompatibility

/-!
# Particular native kernels of original product-category arrows

For original f=(f₁,f₂):X→Y in C×D with indicated native component kernels,
the actual pair(ker f₁,ker f₂) and pair of original inclusions is a kernel
fork of f. Native component lifts and uniqueness prove its universal property;
no chosen product kernel isomorphism or expected comparison outcome is assumed.
This supplies component charts for arbitrary coefficient comparisons beyond the
original-mono/epi specialization without general product-category infrastructure.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  [HasZeroMorphisms (C × D)]
  {X Y : C × D} (f : X ⟶ Y) [HasKernel f.1] [HasKernel f.2]

/-- **The actual native component kernel pair gives an original product kernel fork.**
For f, use point(ker f₁,ker f₂) and arrow(ιf₁,ιf₂). Original component
zero equations give the actual product zero condition. No HasKernel(f), expected
kernel model or coefficient comparison outcome is assumed for this fork data.

Source: derived here.
-/
def productArrowKernelFork : KernelFork f :=
  KernelFork.ofι ((kernel.ι f.1,kernel.ι f.2) : (kernel f.1,kernel f.2) ⟶ X) (by
    apply Prod.ext
    · simpa only [product_category_zero_components] using kernel.condition f.1
    · simpa only [product_category_zero_components] using kernel.condition f.2)

/-- **Native component kernel lifts earn the original product kernel universal property.**
For original h:Z→X with h;f=0, each actual component h_i is killed by
f_i and has its native kernel lift. Pair those original lifts; component
factorization and uniqueness prove the actual kernel fork is limit. No expected
pair kernel isomorphism or target-model premise is introduced.

Source: derived here.
-/
def productArrowKernelForkIsLimit : IsLimit (productArrowKernelFork f) := by
  apply KernelFork.IsLimit.ofι ((kernel.ι f.1,kernel.ι f.2) : (kernel f.1,kernel f.2) ⟶ X)
    (by
      apply Prod.ext
      · simpa only [product_category_zero_components] using kernel.condition f.1
      · simpa only [product_category_zero_components] using kernel.condition f.2)
  · intro Z h hh
    exact (kernel.lift f.1 h.1 (by simpa only [product_category_zero_components] using congrArg
      Prod.fst hh),kernel.lift f.2 h.2 (by simpa only [product_category_zero_components] using
      congrArg Prod.snd hh))
  · intro Z h hh
    apply Prod.ext
    · exact kernel.lift_ι f.1 h.1 _
    · exact kernel.lift_ι f.2 h.2 _
  · intro Z h hh m hm
    apply Prod.ext
    · apply (cancel_mono (kernel.ι f.1)).mp
      exact (congrArg Prod.fst hm).trans (kernel.lift_ι f.1 h.1 _).symm
    · apply (cancel_mono (kernel.ι f.2)).mp
      exact (congrArg Prod.snd hm).trans (kernel.lift_ι f.2 h.2 _).symm

/-- **The original product arrow has a kernel earned from its native component kernels.**
For f and HasKernel f₁,f₂, the actual component pair and its proved
universal property provide HasKernel f through the native limit-cone constructor.
This derives existence rather than assuming an expected product model or comparison Iso.

Source: derived here.
-/
def hasKernel_productArrow : HasKernel f :=
  HasLimit.mk ⟨productArrowKernelFork f,productArrowKernelForkIsLimit f⟩

end CategoryTheory.Limits
