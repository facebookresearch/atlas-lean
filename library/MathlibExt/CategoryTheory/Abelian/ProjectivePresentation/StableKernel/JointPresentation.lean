/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.ProjectivePresentation.StableKernel.PullbackRows
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts

/-!
# The actual joint projective presentation

The biproduct of two original projective presentation objects is
projective. The sum of their epic presentation maps is an actual
presentation of the same original object. Its two original injections
give morphisms of the native kernel rows. No replacement presentation or
comparison isomorphism is supplied as an input.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits

universe u v

namespace CategoryTheory.ProjectivePresentation.StableKernel

variable {C : Type u} [Category.{v} C] [Abelian C]
  {X : C} (P Q : ProjectivePresentation X)

/-- The native biproduct and actual sum map form a joint projective presentation. -/
def jointPresentation : ProjectivePresentation X where
  p := P.p ⊞ Q.p
  f := biprod.desc P.f Q.f
  projective := inferInstance
  epi := epi_of_epi_fac (biprod.inl_desc P.f Q.f)

/-- The joint object retains the original two projective objects. -/
@[simp] lemma jointPresentation_p : (jointPresentation P Q).p = P.p ⊞ Q.p := rfl

/-- The actual joint presentation morphism is the sum of the two original morphisms. -/
@[simp] lemma jointPresentation_f :
    (jointPresentation P Q).f = biprod.desc P.f Q.f := rfl

/-- The first joint injection recovers the first original presentation. -/
@[reassoc (attr := simp)] lemma jointPresentation_inl :
    biprod.inl ≫ (jointPresentation P Q).f = P.f := biprod.inl_desc _ _

/-- The second joint injection recovers the second original presentation. -/
@[reassoc (attr := simp)] lemma jointPresentation_inr :
    biprod.inr ≫ (jointPresentation P Q).f = Q.f := biprod.inr_desc _ _

/-- The actual first injection maps the original relation kernel into the joint kernel. -/
def jointRelationInl : kernel P.f ⟶ kernel (jointPresentation P Q).f :=
  kernel.map P.f (jointPresentation P Q).f biprod.inl (𝟙 X)
    (by simp only [Category.comp_id, jointPresentation_inl])

/-- The actual second injection maps the second original relation kernel. -/
def jointRelationInr : kernel Q.f ⟶ kernel (jointPresentation P Q).f :=
  kernel.map Q.f (jointPresentation P Q).f biprod.inr (𝟙 X)
    (by simp only [Category.comp_id, jointPresentation_inr])

/-- The first relation map has the original kernel-inclusion characteristic. -/
@[reassoc (attr := simp)] lemma jointRelationInl_inclusion :
    jointRelationInl P Q ≫ kernel.ι (jointPresentation P Q).f =
      kernel.ι P.f ≫ biprod.inl := kernel.lift_ι _ _ _

/-- The second relation map has the original second kernel characteristic. -/
@[reassoc (attr := simp)] lemma jointRelationInr_inclusion :
    jointRelationInr P Q ≫ kernel.ι (jointPresentation P Q).f =
      kernel.ι Q.f ≫ biprod.inr := kernel.lift_ι _ _ _

/-- The first original joint injection defines the actual native kernel-row morphism. -/
def jointRowInl :
    ShortComplex.kernelSequence P.f ⟶
      ShortComplex.kernelSequence (jointPresentation P Q).f where
  τ₁ := jointRelationInl P Q
  τ₂ := biprod.inl
  τ₃ := 𝟙 X
  comm₁₂ := jointRelationInl_inclusion P Q
  comm₂₃ := by simp only [Category.comp_id, jointPresentation_inl]

/-- The second original injection defines the other actual kernel-row morphism. -/
def jointRowInr :
    ShortComplex.kernelSequence Q.f ⟶
      ShortComplex.kernelSequence (jointPresentation P Q).f where
  τ₁ := jointRelationInr P Q
  τ₂ := biprod.inr
  τ₃ := 𝟙 X
  comm₁₂ := jointRelationInr_inclusion P Q
  comm₂₃ := by simp only [Category.comp_id, jointPresentation_inr]

/-- Both injections have the same identity component on the original object. -/
lemma jointRowInl_base_eq_jointRowInr :
    (jointRowInl P Q).τ₃ = (jointRowInr P Q).τ₃ := rfl

end CategoryTheory.ProjectivePresentation.StableKernel
