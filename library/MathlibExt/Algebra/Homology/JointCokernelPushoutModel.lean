/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HeterogeneousJointCokernel
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-!
# The actual joint cokernel is the pushout of original cokernel projections

Only the actual pushout of the two native cokernel projections is required.
Its common target projection kills both original heterogeneous images.
The joint cokernel and that pushout have mutually inverse original universal
maps. This is the categorical join/coinvariant model, not an expected Iso.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

namespace CategoryTheory.Limits.JointEquations

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  [HasCokernels C] [HasBinaryCoproducts C] {X Y Z : C}
  (b : Y ⟶ X) (c : Z ⟶ X) [HasPushout (cokernel.π b) (cokernel.π c)]

/-- The actual cokernel-projection pushout has its original common target projection. -/
def cokernelPushoutπ : X ⟶ pushout (cokernel.π b) (cokernel.π c) :=
  cokernel.π b ≫ pushout.inl (cokernel.π b) (cokernel.π c)

/-- Both actual pushout inclusions retain the same original common target projection. -/
theorem cokernelPushoutπ_inr : cokernelPushoutπ b c =
    cokernel.π c ≫ pushout.inr (cokernel.π b) (cokernel.π c) :=
  pushout.condition _ _

private theorem first_cokernelPushoutπ : b ≫ cokernelPushoutπ b c = 0 := by
  simp only [cokernelPushoutπ, ← Category.assoc, cokernel.condition, zero_comp]

private theorem second_cokernelPushoutπ : c ≫ cokernelPushoutπ b c = 0 := by
  rw [cokernelPushoutπ_inr, ← Category.assoc, cokernel.condition, zero_comp]

/-- The two original joint annihilation equations earn the actual pushout descent. -/
def cokernelPushoutToJoint : pushout (cokernel.π b) (cokernel.π c) ⟶ jointCokernel b c :=
  pushout.desc (cokernel.desc b (jointCokernelπ b c) (first_jointCokernelπ b c))
    (cokernel.desc c (jointCokernelπ b c) (second_jointCokernelπ b c)) (by
      rw [cokernel.π_desc, cokernel.π_desc])

/-- The first pushout component is the original cokernel descent of the total projection. -/
@[reassoc (attr := simp)]
theorem pushout_inl_toJoint :
    pushout.inl (cokernel.π b) (cokernel.π c) ≫ cokernelPushoutToJoint b c =
      cokernel.desc b (jointCokernelπ b c) (first_jointCokernelπ b c) := by
  simp only [cokernelPushoutToJoint, pushout.inl_desc]

/-- The second pushout component is the independent original cokernel descent. -/
@[reassoc (attr := simp)]
theorem pushout_inr_toJoint :
    pushout.inr (cokernel.π b) (cokernel.π c) ≫ cokernelPushoutToJoint b c =
      cokernel.desc c (jointCokernelπ b c) (second_jointCokernelπ b c) := by
  simp only [cokernelPushoutToJoint, pushout.inr_desc]

/-- The earned pushout descent retains the actual common target projection. -/
@[reassoc (attr := simp)]
theorem cokernelPushoutπ_toJoint :
    cokernelPushoutπ b c ≫ cokernelPushoutToJoint b c = jointCokernelπ b c := by
  rw [cokernelPushoutπ, Category.assoc, pushout_inl_toJoint, cokernel.π_desc]

/-- The actual common pushout projection earns its original joint-cokernel descent. -/
def jointCokernelToPushout : jointCokernel b c ⟶ pushout (cokernel.π b) (cokernel.π c) := by
  exact jointCokernelDesc b c (cokernelPushoutπ b c)
    (first_cokernelPushoutπ b c) (second_cokernelPushoutπ b c)

/-- The reverse universal map retains that same original common target projection. -/
@[reassoc (attr := simp)]
theorem jointCokernelπ_toPushout :
    jointCokernelπ b c ≫ jointCokernelToPushout b c = cokernelPushoutπ b c :=
  jointCokernelπ_desc _ _ _ _ _

/-- Original joint and pushout universal properties earn the actual join-model Iso. -/
def jointCokernelPushoutIso : jointCokernel b c ≅
    pushout (cokernel.π b) (cokernel.π c) where
  hom := jointCokernelToPushout b c
  inv := cokernelPushoutToJoint b c
  hom_inv_id := by
    apply jointCokernel_hom_ext b c
    simp only [← Category.assoc, jointCokernelπ_toPushout, cokernelPushoutπ_toJoint,
      Category.comp_id]
  inv_hom_id := by
    apply pushout.hom_ext
    · apply (cancel_epi (cokernel.π b)).mp
      simp only [Category.assoc, pushout_inl_toJoint_assoc, cokernel.π_desc,
        cokernel.π_desc_assoc,
        jointCokernelπ_toPushout, Category.comp_id]
      rfl
    · apply (cancel_epi (cokernel.π c)).mp
      simp only [Category.assoc, pushout_inr_toJoint_assoc, cokernel.π_desc,
        cokernel.π_desc_assoc,
        jointCokernelπ_toPushout, Category.comp_id]
      exact cokernelPushoutπ_inr b c

end CategoryTheory.Limits.JointEquations
