/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Products.Basic
public import Mathlib.CategoryTheory.EpiMono
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-!
# Exact monomorphism and epimorphism criteria for original product-category arrows

For an actual arrow f=(f₁,f₂) in C×D, component monos imply product mono
by independent cancellation. When both categories have zero objects and zero
morphisms, testing the other component with zero gives the converse; the epi
dual similarly uses zero test targets. These precise component criteria support
local nonfaithful-projection comparison transport without assuming product-arrow
results or expected kernel/cokernel models as data.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

namespace CategoryTheory.Limits

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [HasZeroObject C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [HasZeroObject D] [HasZeroMorphisms D]
  {X Y : C × D} (f : X ⟶ Y)

/-- **Actual component monomorphisms make the original product arrow monic.**
For Mono f₁ and Mono f₂, equality a;f=b;f gives each original component
composite equality. Cancel the two original component maps and use native
product Hom extensionality. No product kernel or expected comparison outcome is assumed.

Source: derived here.
-/
theorem mono_product_arrow_of_components [Mono f.1] [Mono f.2] : Mono f := by
  constructor
  intro Z a b hab
  apply Prod.ext
  · apply (cancel_mono f.1).mp
    exact congrArg Prod.fst hab
  · apply (cancel_mono f.2).mp
    exact congrArg Prod.snd hab

/-- **An actual product monomorphism forces monicity of its first original component.**
For Mono f, pair arbitrary original a,b:Z→X₁ with the same zero map
0_D→X₂. Product cancellation then gives a=b. The native zero test object
and arrow preserve original component worlds; no faithful projection or expected
kernel-model conclusion is supplied as a premise.

Source: derived here.
-/
theorem mono_fst_of_product_arrow [Mono f] : Mono f.1 := by
  constructor
  intro Z a b hab
  have hp : ((a,(0 : (0 : D) ⟶ X.2)) : (Z,(0 : D)) ⟶ X) =
      (b,(0 : (0 : D) ⟶ X.2)) := by
    apply (cancel_mono f).mp
    apply Prod.ext
    · exact hab
    · simp
  exact congrArg Prod.fst hp

/-- **An actual product monomorphism forces monicity of its second original component.**
For Mono f, pair arbitrary original second-component arrows with the same
zero first-component arrow from0_C. Product cancellation and second projection
give equality. This retains actual original product-category arrows without a
global faithful functor or expected kernel comparison premise.

Source: derived here.
-/
theorem mono_snd_of_product_arrow [Mono f] : Mono f.2 := by
  constructor
  intro Z a b hab
  have hp : (((0 : (0 : C) ⟶ X.1),a) : ((0 : C),Z) ⟶ X) =
      ((0 : (0 : C) ⟶ X.1),b) := by
    apply (cancel_mono f).mp
    apply Prod.ext
    · simp
    · exact hab
  exact congrArg Prod.snd hp

/-- **Original product monicity is exactly component monicity.**
For zero-object C,D and actual f, both directions above identify Mono f
with Mono f₁ and Mono f₂. This is a structural original-arrow criterion,
not an expected product kernel or coefficient comparison outcome hypothesis.

Source: derived here.
-/
theorem mono_product_arrow_iff : Mono f ↔ Mono f.1 ∧ Mono f.2 := by
  constructor
  · intro h
    letI := h
    exact ⟨mono_fst_of_product_arrow f,mono_snd_of_product_arrow f⟩
  · rintro ⟨h₁,h₂⟩
    letI := h₁
    letI := h₂
    exact mono_product_arrow_of_components f

/-- **Actual component epimorphisms make the original product arrow epic.**
For Epi f₁,f₂, equality f;a=f;b gives each original component equality.
Independent component cancellation then yields a=b by native product Hom
extensionality, without a product cokernel or expected quotient-model assumption.

Source: derived here.
-/
theorem epi_product_arrow_of_components [Epi f.1] [Epi f.2] : Epi f := by
  constructor
  intro Z a b hab
  apply Prod.ext
  · apply (cancel_epi f.1).mp
    exact congrArg Prod.fst hab
  · apply (cancel_epi f.2).mp
    exact congrArg Prod.snd hab

/-- **An actual product epimorphism forces epimorphicity of its first original component.**
For Epi f, pair arbitrary original maps out of Y₁ with the same zero
map Y₂→0_D. Product cancellation forces equality of the first components.
The original native test target is actual zero, not an assumed global faithful
projection or expected cokernel comparison model.

Source: derived here.
-/
theorem epi_fst_of_product_arrow [Epi f] : Epi f.1 := by
  constructor
  intro Z a b hab
  have hp : ((a,(0 : Y.2 ⟶ (0 : D))) : Y ⟶ (Z,(0 : D))) =
      (b,(0 : Y.2 ⟶ (0 : D))) := by
    apply (cancel_epi f).mp
    apply Prod.ext
    · exact hab
    · simp
  exact congrArg Prod.fst hp

/-- **An actual product epimorphism forces epimorphicity of its second original component.**
For Epi f, pair original second outgoing maps with the same zero first
map into0_C. Product cancellation gives equality of second components. This
retains actual original coefficient arrow order and requires no expected quotient
or comparison outcome assumption.

Source: derived here.
-/
theorem epi_snd_of_product_arrow [Epi f] : Epi f.2 := by
  constructor
  intro Z a b hab
  have hp : (((0 : Y.1 ⟶ (0 : C)),a) : Y ⟶ ((0 : C),Z)) =
      ((0 : Y.1 ⟶ (0 : C)),b) := by
    apply (cancel_epi f).mp
    apply Prod.ext
    · simp
    · exact hab
  exact congrArg Prod.snd hp

/-- **Original product epimorphicity is exactly component epimorphicity.**
For pointed C,D and actual f, the two original component tests and independent
cancellation give Epi f iff Epi f₁ and Epi f₂. No target quotient,
coefficient exactness or comparison-model result is supplied as a premise.

Source: derived here.
-/
theorem epi_product_arrow_iff : Epi f ↔ Epi f.1 ∧ Epi f.2 := by
  constructor
  · intro h
    letI := h
    exact ⟨epi_fst_of_product_arrow f,epi_snd_of_product_arrow f⟩
  · rintro ⟨h₁,h₂⟩
    letI := h₁
    letI := h₂
    exact epi_product_arrow_of_components f

end CategoryTheory.Limits
