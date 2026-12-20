/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.ProjectivePresentation.Maps

/-!
# Independence of the actual coefficient defect map from a presentation lift

Two native row morphisms with the same original object component differ
in their middle components by a map through the target kernel. Their
relation components differ by the original source kernel inclusion followed
by that map. The source mapped-inclusion kernel kills this difference after
applying any additive functor. Thus the coefficient defect map is independent
of the chosen lift, with no exactness assumption on the coefficient functor.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits

universe uC vC uD vD

namespace CategoryTheory.ProjectivePresentation

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {X Y : C} {P : ProjectivePresentation X} {Q : ProjectivePresentation Y}
  (α β : ShortComplex.kernelSequence P.f ⟶ ShortComplex.kernelSequence Q.f)
  (hbase : α.τ₃ = β.τ₃)

include hbase in
/-- Equality of the original object maps makes the middle lift difference a target cycle. -/
lemma middle_difference_comp_zero : (α.τ₂ - β.τ₂) ≫ Q.f = 0 := by
  rw [Preadditive.sub_comp, ← α.comm₂₃, ← β.comm₂₃, hbase, sub_self]

/-- The actual middle lift difference factors through the original target kernel. -/
def middleDifferenceLift : P.p ⟶ kernel Q.f :=
  kernel.lift Q.f (α.τ₂ - β.τ₂) (middle_difference_comp_zero α β hbase)

/-- The constructed difference lift recovers the original middle-component difference. -/
@[reassoc (attr := simp)]
lemma middleDifferenceLift_inclusion :
    middleDifferenceLift α β hbase ≫ kernel.ι Q.f = α.τ₂ - β.τ₂ :=
  kernel.lift_ι _ _ _

/-- The relation-map difference is the actual source kernel inclusion followed by the lift. -/
lemma relation_difference_factorization :
    α.τ₁ - β.τ₁ = kernel.ι P.f ≫ middleDifferenceLift α β hbase := by
  apply (cancel_mono (kernel.ι Q.f)).mp
  rw [Preadditive.sub_comp, Category.assoc, middleDifferenceLift_inclusion,
    Preadditive.comp_sub, ← α.comm₁₂, ← β.comm₁₂]

variable (F : C ⥤ D) [F.Additive]

include hbase in
/-- The original mapped-inclusion kernel kills the actual relation-map difference. -/
lemma mapped_relation_difference_zero :
    kernel.ι (F.map (kernel.ι P.f)) ≫ F.map (α.τ₁ - β.τ₁) = 0 := by
  rw [relation_difference_factorization α β hbase, Functor.map_comp,
    ← Category.assoc, kernel.condition, zero_comp]

include hbase in
/-- The coefficient defect map depends only on the original object map, not on its lift. -/
lemma leftDefectMap_eq_of_base_eq : leftDefectMap F α = leftDefectMap F β := by
  apply (cancel_mono (kernel.ι (F.map (kernel.ι Q.f)))).mp
  rw [leftDefectMap_inclusion, leftDefectMap_inclusion]
  apply sub_eq_zero.mp
  rw [← Preadditive.comp_sub, ← Functor.map_sub]
  exact mapped_relation_difference_zero α β hbase F

end CategoryTheory.ProjectivePresentation
