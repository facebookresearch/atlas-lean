/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import
  MathlibExt.CategoryTheory.Abelian.ProjectivePresentation.StableKernel.JointPresentation
public import MathlibExt.CategoryTheory.Abelian.ProjectivePresentation.StableKernel.PullbackMaps

/-!
# Coherent morphisms of joint projective presentations

The biproduct of the original middle components maps the actual joint
presentation. Both original row squares have the same base component, so
the sum map also has that component. Native kernel mapping gives the joint
relation map. Identities, composition and the original injection squares
use actual row morphisms rather than new choices of projective lifts.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits

universe u v

namespace CategoryTheory.ProjectivePresentation.StableKernel

variable {C : Type u} [Category.{v} C] [Abelian C]
  {X Y : C} {P Q : ProjectivePresentation X} {P' Q' : ProjectivePresentation Y}

/-- The actual two middle components map the joint presentation over their common base. -/
@[reassoc] lemma jointMiddle_comp
    (α : ShortComplex.kernelSequence P.f ⟶ ShortComplex.kernelSequence P'.f)
    (β : ShortComplex.kernelSequence Q.f ⟶ ShortComplex.kernelSequence Q'.f)
    (hbase : α.τ₃ = β.τ₃) :
    biprod.map α.τ₂ β.τ₂ ≫ (jointPresentation P' Q').f =
      (jointPresentation P Q).f ≫ α.τ₃ := by
  apply biprod.hom_ext'
  · simp only [Category.assoc, biprod.inl_map_assoc, jointPresentation_inl,
      jointPresentation_inl_assoc]
    exact α.comm₂₃
  · simp only [Category.assoc, biprod.inr_map_assoc, jointPresentation_inr,
      jointPresentation_inr_assoc]
    rw [hbase]
    exact β.comm₂₃

/-- Native kernel mapping gives the joint relation map from the two actual rows. -/
def jointRelationMap
    (α : ShortComplex.kernelSequence P.f ⟶ ShortComplex.kernelSequence P'.f)
    (β : ShortComplex.kernelSequence Q.f ⟶ ShortComplex.kernelSequence Q'.f)
    (hbase : α.τ₃ = β.τ₃) :
    kernel (jointPresentation P Q).f ⟶ kernel (jointPresentation P' Q').f :=
  kernel.map _ _ (biprod.map α.τ₂ β.τ₂) α.τ₃ (jointMiddle_comp α β hbase).symm

/-- The joint relation map retains the original mapped biproduct component. -/
@[reassoc (attr := simp)] lemma jointRelationMap_inclusion
    (α : ShortComplex.kernelSequence P.f ⟶ ShortComplex.kernelSequence P'.f)
    (β : ShortComplex.kernelSequence Q.f ⟶ ShortComplex.kernelSequence Q'.f)
    (hbase : α.τ₃ = β.τ₃) :
    jointRelationMap α β hbase ≫ kernel.ι (jointPresentation P' Q').f =
      kernel.ι (jointPresentation P Q).f ≫ biprod.map α.τ₂ β.τ₂ :=
  kernel.lift_ι _ _ _

/-- The actual relation, biproduct and base components form the joint kernel-row morphism. -/
def jointRowMap
    (α : ShortComplex.kernelSequence P.f ⟶ ShortComplex.kernelSequence P'.f)
    (β : ShortComplex.kernelSequence Q.f ⟶ ShortComplex.kernelSequence Q'.f)
    (hbase : α.τ₃ = β.τ₃) :
    ShortComplex.kernelSequence (jointPresentation P Q).f ⟶
      ShortComplex.kernelSequence (jointPresentation P' Q').f where
  τ₁ := jointRelationMap α β hbase
  τ₂ := biprod.map α.τ₂ β.τ₂
  τ₃ := α.τ₃
  comm₁₂ := jointRelationMap_inclusion α β hbase
  comm₂₃ := jointMiddle_comp α β hbase

/-- The original first injection commutes with the actual joint row morphism. -/
@[reassoc] lemma jointRowInl_naturality
    (α : ShortComplex.kernelSequence P.f ⟶ ShortComplex.kernelSequence P'.f)
    (β : ShortComplex.kernelSequence Q.f ⟶ ShortComplex.kernelSequence Q'.f)
    (hbase : α.τ₃ = β.τ₃) :
    jointRowInl P Q ≫ jointRowMap α β hbase = α ≫ jointRowInl P' Q' := by
  apply ShortComplex.Hom.ext
  · apply (cancel_mono (kernel.ι (jointPresentation P' Q').f)).mp
    simp only [ShortComplex.comp_τ₁, Category.assoc,
      jointRelationMap_inclusion, jointRelationInl_inclusion,
      jointRelationInl_inclusion_assoc, biprod.inl_map]
    rw [← Category.assoc, ← α.comm₁₂, Category.assoc]
  · simp only [ShortComplex.comp_τ₂, biprod.inl_map]
  · simp only [ShortComplex.comp_τ₃, Category.id_comp, Category.comp_id]

/-- The original second injection commutes with the same joint row morphism. -/
@[reassoc] lemma jointRowInr_naturality
    (α : ShortComplex.kernelSequence P.f ⟶ ShortComplex.kernelSequence P'.f)
    (β : ShortComplex.kernelSequence Q.f ⟶ ShortComplex.kernelSequence Q'.f)
    (hbase : α.τ₃ = β.τ₃) :
    jointRowInr P Q ≫ jointRowMap α β hbase = β ≫ jointRowInr P' Q' := by
  apply ShortComplex.Hom.ext
  · apply (cancel_mono (kernel.ι (jointPresentation P' Q').f)).mp
    simp only [ShortComplex.comp_τ₁, Category.assoc,
      jointRelationMap_inclusion, jointRelationInr_inclusion,
      jointRelationInr_inclusion_assoc, biprod.inr_map]
    rw [← Category.assoc, ← β.comm₁₂, Category.assoc]
  · simp only [ShortComplex.comp_τ₂, biprod.inr_map]
  · simp only [ShortComplex.comp_τ₃, Category.id_comp, Category.comp_id]
    exact hbase

end CategoryTheory.ProjectivePresentation.StableKernel
