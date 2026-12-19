/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.OriginalSplittingMixedRectangles

/-!
# Original difference coordinates under native splitting isomorphism transport

Native Splitting.ofIso transports the actual sections and retractions
along a supplied short-complex isomorphism. Their original difference
coordinate conjugates through the last inverse and first forward
endpoint maps. The formula follows from the literal native transport
definition and original coordinate cancellation, not a new splitting
or comparison isomorphism factory.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC

namespace CategoryTheory.ShortComplex.Splitting

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasZeroObject C]
  {S T : ShortComplex C}

/-- Native isomorphism transport retains the actual original section difference. -/
theorem originalSectionDifference_ofIso
    (s t : S.Splitting) (e : S ≅ T) :
    (t.ofIso e).s - (s.ofIso e).s =
      e.inv.τ₃ ≫ (t.s - s.s) ≫ e.hom.τ₂ := by
  change (e.inv.τ₃ ≫ t.s ≫ e.hom.τ₂) -
      (e.inv.τ₃ ≫ s.s ≫ e.hom.τ₂) = _
  simp only [Preadditive.comp_sub, Preadditive.sub_comp]

/-- Native isomorphism transport retains original endpoint-coordinate conjugation. -/
theorem originalDifference_ofIso
    (s t : S.Splitting) (e : S ≅ T) :
    originalDifference (s.ofIso e) (t.ofIso e) =
      e.inv.τ₃ ≫ originalDifference s t ≫ e.hom.τ₁ := by
  rw [originalDifference, originalSectionDifference_ofIso]
  change (e.inv.τ₃ ≫ (t.s - s.s) ≫ e.hom.τ₂) ≫
      (e.inv.τ₂ ≫ s.r ≫ e.hom.τ₁) = _
  simp only [Category.assoc, ← ShortComplex.comp_τ₂,
    e.hom_inv_id, ShortComplex.id_τ₂, Category.id_comp, originalDifference]

/-- Native isomorphism transport reflects equality of the actual original splitting choices. -/
theorem originalSplitting_ofIso_eq_iff
    (s t : S.Splitting) (e : S ≅ T) : s.ofIso e = t.ofIso e ↔ s = t := by
  rw [← originalDifference_eq_zero_iff, originalDifference_ofIso,
    ← originalDifference_eq_zero_iff]
  constructor
  · intro h
    have hz := congrArg (fun z : T.X₃ ⟶ T.X₁ => e.hom.τ₃ ≫ z ≫ e.inv.τ₁) h
    simpa only [Category.assoc, ← ShortComplex.comp_τ₃, ← ShortComplex.comp_τ₁,
      e.hom_inv_id, e.inv_hom_id, ShortComplex.id_τ₃, ShortComplex.id_τ₁,
      Category.id_comp, Category.comp_id, Limits.comp_zero, Limits.zero_comp] using hz
  · intro h
    rw [h, Limits.comp_zero, Limits.zero_comp]

/-- Original affine modifications commute with actual native isomorphism transport. -/
theorem originalModify_ofIso
    (s : S.Splitting) (a : S.X₃ ⟶ S.X₁) (e : S ≅ T) :
    (originalModify s a).ofIso e =
      originalModify (s.ofIso e) (e.inv.τ₃ ≫ a ≫ e.hom.τ₁) := by
  apply ext_s
  change e.inv.τ₃ ≫ (s.s + a ≫ S.f) ≫ e.hom.τ₂ =
    e.inv.τ₃ ≫ s.s ≫ e.hom.τ₂ +
      (e.inv.τ₃ ≫ a ≫ e.hom.τ₁) ≫ T.f
  simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, e.hom.comm₁₂]

end CategoryTheory.ShortComplex.Splitting
