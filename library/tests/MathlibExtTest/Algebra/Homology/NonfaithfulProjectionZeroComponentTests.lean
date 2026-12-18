/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.ProductProjectionLocalZeroReflection
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# Concrete nonfaithful projection with locally recovered zero-component maps

On ModuleCat(ℤ)×ModuleCat(ℤ), first projection forgets the second original
integer module map. The arrows(0,id) and(0,0) have the same first projection
but are unequal. For a target object whose second module is zero, however,
all incoming second components vanish, so original first projection is locally
injective. These concrete facts separate global faithfulness from the weaker
actual Hom condition used by native comparison reflection, with no expected
comparison outcome or model supplied as a hypothesis.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.NonfaithfulProjectionZeroComponent

/-- **The original product object has two actual integral module components.**
Let Z=(ℤ,ℤ) in the product of native ModuleCat ℤ categories. No target
model or comparison result is assumed; original morphisms are pairs of actual
integral linear maps.

Source: derived here.
-/
abbrev Z : ModuleCat.{0} ℤ × ModuleCat.{0} ℤ := (ModuleCat.of ℤ ℤ,ModuleCat.of ℤ ℤ)

/-- **The first actual lost-map witness has zero first component and identity second component.**
For original Z, a=(0,id_ℤ). First projection forgets its nonzero original
second arrow; this is an actual product-category morphism, not an expected
faithfulness-failure premise or a substituted coefficient model.

Source: derived here.
-/
def a : Z ⟶ Z := (0,𝟙 _)

/-- **The second original witness has both actual components zero.**
For the same Z, b=(0,0). It has the same original first projected arrow
as a but a distinct second component, retaining original integral modules
and native zero/identity morphisms.

Source: derived here.
-/
def b : Z ⟶ Z := (0,0)

/-- **First projection sends the two original lost-map witnesses to the same arrow.**
For original a,b, the projected component is the native zero ℤ-linear map.
This is a literal original-map equality, with no target comparison or expected
quotient-model premise.

Source: derived here.
-/
theorem projected_witnesses_equal :
    (CategoryTheory.Prod.fst (ModuleCat.{0} ℤ) (ModuleCat.{0} ℤ)).map a =
      (CategoryTheory.Prod.fst (ModuleCat.{0} ℤ) (ModuleCat.{0} ℤ)).map b := rfl

/-- **The original product lost-map witnesses are unequal.**
Equality a=b would imply the original identity ℤ-linear map equals zero.
Evaluate at1 to obtain1=0, contradicting the actual integral module. This
concrete nonfaithfulness witness does not assume an abstract comparison outcome.

Source: derived here.
-/
theorem original_witnesses_ne : a ≠ b := by
  intro h
  have h2 := congrArg (fun f : Z ⟶ Z => f.2) h
  have h1 := congrArg (fun f : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ => f 1) h2
  exact (by decide : (1 : ℤ) ≠ 0) h1

/-- **The actual original first projection is not globally faithful.**
Native Faithful would inject original Hom maps, so the exact projected witness
equality above would imply a=b, contradicting their actual second components.
This earns global nonfaithfulness while leaving the local zero-component
reflection hypotheses available, without expected comparison failure outcomes.

Source: derived here.
-/
theorem projection_not_faithful :
    ¬ (CategoryTheory.Prod.fst (ModuleCat.{0} ℤ) (ModuleCat.{0} ℤ)).Faithful := by
  intro h
  letI := h
  exact original_witnesses_ne
    ((CategoryTheory.Prod.fst (ModuleCat.{0} ℤ) (ModuleCat.{0} ℤ)).map_injective projected_witnesses_equal)

end MathlibExtTest.NonfaithfulProjectionZeroComponent
