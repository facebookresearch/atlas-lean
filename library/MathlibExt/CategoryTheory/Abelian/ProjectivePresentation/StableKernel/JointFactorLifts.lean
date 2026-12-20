/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.ProjectivePresentation.StableKernel.JointMaps
public import MathlibExt.CategoryTheory.Abelian.ProjectivePresentation.StableKernel.SplitCharts

/-!
# Actual maps from the joint presentation to its original factors

An original lift of the second presentation through the first extends the
identity on the first biproduct summand. This is an actual lift of the joint
presentation map. Native kernel mapping gives the corresponding row map.
The original first injection followed by this map is the identity; the
second injection has the original specified lift as its middle component.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits

universe u v

namespace CategoryTheory.ProjectivePresentation.StableKernel

variable {C : Type u} [Category.{v} C] [Abelian C]
  {X : C} (P Q : ProjectivePresentation X)
  (t : Q.p ⟶ P.p) (ht : t ≫ P.f = Q.f)

/-- The actual lift and identity summand map the joint projective object to its first factor. -/
def jointToFirst : (jointPresentation P Q).p ⟶ P.p := biprod.desc (𝟙 P.p) t

include ht in
/-- The constructed joint lift retains the original sum presentation map. -/
@[reassoc (attr := simp)] lemma jointToFirst_comp :
    jointToFirst P Q t ≫ P.f = (jointPresentation P Q).f := by
  apply biprod.hom_ext'
  · simp only [jointToFirst, biprod.inl_desc_assoc, jointPresentation_inl,
      Category.id_comp]
  · simp only [jointToFirst, biprod.inr_desc_assoc, jointPresentation_inr, ht]

/-- Its original first summand is the identity on the first projective object. -/
@[reassoc (attr := simp)] lemma jointInl_toFirst :
    biprod.inl ≫ jointToFirst P Q t = 𝟙 P.p := biprod.inl_desc _ _

/-- Its original second summand is the specified actual projective lift. -/
@[reassoc (attr := simp)] lemma jointInr_toFirst :
    biprod.inr ≫ jointToFirst P Q t = t := biprod.inr_desc _ _

/-- The actual joint lift maps its native relation kernel to the original first kernel. -/
def jointToFirstRelation : kernel (jointPresentation P Q).f ⟶ kernel P.f :=
  kernel.map (jointPresentation P Q).f P.f (jointToFirst P Q t) (𝟙 X)
    (by simp only [Category.comp_id, jointToFirst_comp])

/-- The joint relation map retains the original mapped kernel inclusion. -/
@[reassoc (attr := simp)] lemma jointToFirstRelation_inclusion :
    jointToFirstRelation P Q t ht ≫ kernel.ι P.f =
      kernel.ι (jointPresentation P Q).f ≫ jointToFirst P Q t :=
  kernel.lift_ι _ _ _

/-- The joint lift gives an actual morphism of the native presentation kernel rows. -/
def jointToFirstRowMap :
    ShortComplex.kernelSequence (jointPresentation P Q).f ⟶ ShortComplex.kernelSequence P.f where
  τ₁ := jointToFirstRelation P Q t ht
  τ₂ := jointToFirst P Q t
  τ₃ := 𝟙 X
  comm₁₂ := jointToFirstRelation_inclusion P Q t ht
  comm₂₃ := by simp only [Category.comp_id, jointToFirst_comp]

/-- The original first relation map followed by the constructed joint return is identity. -/
@[reassoc (attr := simp)] lemma jointRelationInl_toFirst :
    jointRelationInl P Q ≫ jointToFirstRelation P Q t ht = 𝟙 (kernel P.f) := by
  apply (cancel_mono (kernel.ι P.f)).mp
  rw [Category.assoc, jointToFirstRelation_inclusion,
    ← Category.assoc, jointRelationInl_inclusion,
    Category.assoc, jointInl_toFirst, Category.comp_id, Category.id_comp]

/-- The actual first injection and joint return compose to the identity presentation row. -/
@[reassoc (attr := simp)] lemma jointRowInl_toFirst :
    jointRowInl P Q ≫ jointToFirstRowMap P Q t ht = 𝟙 (ShortComplex.kernelSequence P.f) := by
  apply ShortComplex.Hom.ext
  · simp only [ShortComplex.comp_τ₁, ShortComplex.id_τ₁]
    exact jointRelationInl_toFirst P Q t ht
  · simp only [ShortComplex.comp_τ₂, ShortComplex.id_τ₂]
    exact jointInl_toFirst P Q t
  · simp only [ShortComplex.comp_τ₃, ShortComplex.id_τ₃, Category.id_comp]

/-- The other injection retains the actual lift as its presentation-object component. -/
@[simp] lemma jointRowInr_toFirst_middle :
    (jointRowInr P Q ≫ jointToFirstRowMap P Q t ht).τ₂ = t := by
  simp only [ShortComplex.comp_τ₂]
  exact jointInr_toFirst P Q t

/-- Native projectivity provides the actual joint return map when no lift is specified. -/
def canonicalJointToFirstRowMap :
    ShortComplex.kernelSequence (jointPresentation P Q).f ⟶ ShortComplex.kernelSequence P.f :=
  jointToFirstRowMap P Q (canonicalPullbackLift Q P) (canonicalPullbackLift_comp Q P)

end CategoryTheory.ProjectivePresentation.StableKernel
