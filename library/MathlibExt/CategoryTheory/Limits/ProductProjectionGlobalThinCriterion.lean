/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.ProductProjectionLocalFaithfulnessCriterion
public import Mathlib.CategoryTheory.Thin

/-!
# Global product-projection faithfulness is exactly dropped-category thinness

For first projection C×D→C and C with an actual zero object, global
faithfulness forces every original D Hom set to be subsingleton by pairing
arbitrary second arrows with one zero first arrow. Conversely thin D makes
all dropped components unique, so original first-map equality gives equality
of product arrows. This sharpens local zero-component recovery into an exact
global criterion, without expected comparison or model outcome hypotheses.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

namespace CategoryTheory.Limits

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [HasZeroObject C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D]

/-- **Thin actual dropped Hom sets earn native first-projection faithfulness.**
For every original A,B∈D with Subsingleton(A→B), product arrows with
identical first components have equal second components by uniqueness. Native
product Hom extensionality earns the actual projection Faithful instance, with
no comparison model or kernel/cokernel outcome supplied as a premise.

Source: derived here.
-/
def prod_fst_faithful_of_thin (h : ∀ A B : D, Subsingleton (A ⟶ B)) :
    (CategoryTheory.Prod.fst C D).Faithful where
  map_injective {X Y a b} hab := by
    apply Prod.ext
    · exact hab
    · exact (h X.2 Y.2).elim a.2 b.2

/-- **Global original first-projection faithfulness forces thin dropped Hom sets.**
For original a,b:A→B in D, pair both with zero:(0:C)→(0:C). Their
first projections are the same actual arrow; Faithful injects original Hom maps,
so product pairs are equal and a=b. The actual zero object of C suffices;
no expected dropped-category or comparison-model outcome is assumed.

Source: derived here.
-/
theorem thin_of_prod_fst_faithful [(CategoryTheory.Prod.fst C D).Faithful] :
    ∀ A B : D, Subsingleton (A ⟶ B) := by
  intro A B
  constructor
  intro a b
  have h : ((0 : (0 : C) ⟶ (0 : C)),a) = ((0 : (0 : C) ⟶ (0 : C)),b) :=
    (CategoryTheory.Prod.fst C D).map_injective rfl
  exact congrArg Prod.snd h

/-- **Actual first-projection faithfulness is equivalent to dropped-category thinness.**
For C with zero object and original D, both directions above identify global
map injectivity with uniqueness of all original dropped Hom components. This
retains actual product category maps and is compatible with local zero-component
recovery even when the global criterion fails.

Source: derived here.
-/
theorem prod_fst_faithful_iff_thin :
    (CategoryTheory.Prod.fst C D).Faithful ↔ ∀ A B : D, Subsingleton (A ⟶ B) := by
  constructor
  · intro h
    letI := h
    exact thin_of_prod_fst_faithful
  · exact prod_fst_faithful_of_thin

end CategoryTheory.Limits
