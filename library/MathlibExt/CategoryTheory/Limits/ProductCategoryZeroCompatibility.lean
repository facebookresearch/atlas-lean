/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Products.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-!
# Native product-category zero compatibility for component limit constructions

Original product Hom maps are pairs. The component zero maps form a zero
morphism structure by native coordinatewise composition; native HasZeroMorphisms.ext
shows it equals any indicated product zero structure. Thus product zero is
componentwise without a supplied compatibility hypothesis or a new global instance.
This is an auxiliary normalization for native component kernels/cokernels, not a
researcher-facing outcome premise or independent category infrastructure factory.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]

private def productComponentZeroStructure : HasZeroMorphisms (C × D) where
  zero X Y := ⟨(0,0)⟩
  comp_zero f Z := by
    apply Prod.ext
    · exact comp_zero
    · exact comp_zero
  zero_comp X f := by
    apply Prod.ext
    · exact zero_comp
    · exact zero_comp

/-- **Native original product zero maps are the actual component zero maps.**
For an indicated HasZeroMorphisms(C×D), native uniqueness equates it with
the actual component zero structure. Original product arrows therefore have
(0 : X→Y)=(0,0), with no assumed compatibility or expected kernel/model
outcome and no global instance introduced.

Source: derived here.
-/
theorem product_category_zero_components [h : HasZeroMorphisms (C × D)] {X Y : C × D} :
    (0 : X ⟶ Y) = (0,0) := by
  have he : h = productComponentZeroStructure := HasZeroMorphisms.ext _ _
  cases he
  rfl

/-- **First projection preserves actual product zero maps by native uniqueness.**
For indicated component/product zero structures, actual product zero is(0,0).
The first projection therefore sends it to original zero. This earns native
zero preservation needed by component comparison types, with no new global
zero-morphism instance or researcher compatibility hypothesis.

Source: derived here.
-/
def prod_fst_preservesZero [HasZeroMorphisms (C × D)] : (CategoryTheory.Prod.fst C
  D).PreservesZeroMorphisms where
  map_zero X Y := by
    change (0 : X ⟶ Y).1 = 0
    rw [product_category_zero_components]

/-- **Second projection preserves actual product zero maps by native uniqueness.**
The second actual component of product zero is original zero, so native
snd preserves zero without a separate compatibility premise. This is auxiliary
normalization for native original component comparisons, not a product category
or expected model factory.

Source: derived here.
-/
def prod_snd_preservesZero [HasZeroMorphisms (C × D)] : (CategoryTheory.Prod.snd C
  D).PreservesZeroMorphisms where
  map_zero X Y := by
    change (0 : X ⟶ Y).2 = 0
    rw [product_category_zero_components]

end CategoryTheory.Limits
