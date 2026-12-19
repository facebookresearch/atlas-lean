/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.ProductArrowNativeKernel

/-!
# Particular native cokernels of original product-category arrows

For original f=(f₁,f₂) with native component cokernels, the actual pair
(coker f₁,coker f₂) and original projection pair is a cokernel cofork of f.
Native component descents and uniqueness prove the colimit universal property.
No product cokernel, expected quotient model or coefficient comparison outcome
is assumed, and actual source/category worlds and projection direction remain.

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
  {X Y : C × D} (f : X ⟶ Y) [HasCokernel f.1] [HasCokernel f.2]

/-- **The actual native component cokernel pair gives an original product cokernel cofork.**
For f, use point(coker f₁,coker f₂) and projection(πf₁,πf₂). Original
component zero equations prove the product zero condition. This uses actual
original cokernels and componentwise-zero compatibility, without an assumed
HasCokernel(f) or expected quotient/model isomorphism.

Source: derived here.
-/
def productArrowCokernelCofork : CokernelCofork f :=
  CokernelCofork.ofπ ((cokernel.π f.1,cokernel.π f.2) : Y ⟶ (cokernel f.1,cokernel f.2)) (by
    apply Prod.ext
    · simpa only [product_category_zero_components] using cokernel.condition f.1
    · simpa only [product_category_zero_components] using cokernel.condition f.2)

/-- **Native component descents earn the actual product cokernel universal property.**
For original h:Y→Z with f;h=0, each actual component h_i kills f_i
and has its native cokernel descent. Pair those maps; original projection
factorizations and native component epi uniqueness prove colimit. No expected
product quotient or coefficient comparison outcome is supplied as data.

Source: derived here.
-/
def productArrowCokernelCoforkIsColimit : IsColimit (productArrowCokernelCofork f) := by
  apply CokernelCofork.IsColimit.ofπ ((cokernel.π f.1,cokernel.π f.2) : Y ⟶ (cokernel f.1,cokernel
    f.2))
    (by
      apply Prod.ext
      · simpa only [product_category_zero_components] using cokernel.condition f.1
      · simpa only [product_category_zero_components] using cokernel.condition f.2)
  · intro Z h hh
    exact (cokernel.desc f.1 h.1 (by simpa only [product_category_zero_components] using congrArg
      Prod.fst hh),
      cokernel.desc f.2 h.2 (by simpa only [product_category_zero_components] using congrArg
        Prod.snd hh))
  · intro Z h hh
    apply Prod.ext
    · exact cokernel.π_desc f.1 h.1 _
    · exact cokernel.π_desc f.2 h.2 _
  · intro Z h hh m hm
    apply Prod.ext
    · apply (cancel_epi (cokernel.π f.1)).mp
      exact (congrArg Prod.fst hm).trans (cokernel.π_desc f.1 h.1 _).symm
    · apply (cancel_epi (cokernel.π f.2)).mp
      exact (congrArg Prod.snd hm).trans (cokernel.π_desc f.2 h.2 _).symm

/-- **The original product arrow has its cokernel earned from native component cokernels.**
For f and the indicated component cokernels, the actual projection pair and
proved colimit cofork provide HasCokernel(f) using the native colimit constructor.
This derives existence without an expected product/model comparison premise.

Source: derived here.
-/
def hasCokernel_productArrow : HasCokernel f :=
  HasColimit.mk ⟨productArrowCokernelCofork f,productArrowCokernelCoforkIsColimit f⟩

end CategoryTheory.Limits
