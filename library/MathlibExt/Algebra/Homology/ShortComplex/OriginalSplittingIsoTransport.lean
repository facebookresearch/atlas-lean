/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.OriginalSplittingMixedRectangles

/-!
# Splitting coordinates under isomorphisms

Transport along a short-complex isomorphism sends a difference
coordinate to `e.inv.τ₃ ≫ difference s t ≫ e.hom.τ₁`. Transport
reflects equality of splittings and preserves modification with the
transported coordinate.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC

namespace CategoryTheory.ShortComplex.Splitting

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {S T : ShortComplex C}

/-- Transport by a short-complex isomorphism conjugates the section difference by its endpoint
maps. -/
theorem sectionDifference_ofIso
    (s t : S.Splitting) (e : S ≅ T) :
    (t.ofIso e).s - (s.ofIso e).s =
      e.inv.τ₃ ≫ (t.s - s.s) ≫ e.hom.τ₂ := by
  change (e.inv.τ₃ ≫ t.s ≫ e.hom.τ₂) -
      (e.inv.τ₃ ≫ s.s ≫ e.hom.τ₂) = _
  simp only [Preadditive.comp_sub, Preadditive.sub_comp]

/-- Transport by an isomorphism sends the difference to `e.inv.τ₃ ≫ difference s t ≫ e.hom.τ₁`. -/
theorem difference_ofIso
    (s t : S.Splitting) (e : S ≅ T) :
    difference (s.ofIso e) (t.ofIso e) =
      e.inv.τ₃ ≫ difference s t ≫ e.hom.τ₁ := by
  rw [difference, sectionDifference_ofIso]
  change (e.inv.τ₃ ≫ (t.s - s.s) ≫ e.hom.τ₂) ≫
      (e.inv.τ₂ ≫ s.r ≫ e.hom.τ₁) = _
  simp only [Category.assoc, ← ShortComplex.comp_τ₂, ← ShortComplex.comp_τ₂_assoc,
    e.hom_inv_id, ShortComplex.id_τ₂, Category.id_comp, difference]

/-- Transport by a short-complex isomorphism reflects equality of splittings. -/
theorem splitting_ofIso_eq_iff
    (s t : S.Splitting) (e : S ≅ T) : s.ofIso e = t.ofIso e ↔ s = t := by
  rw [← difference_eq_zero_iff, difference_ofIso,
    ← difference_eq_zero_iff]
  constructor
  · intro h
    apply (cancel_mono e.hom.τ₁).1
    apply (cancel_epi e.inv.τ₃).1
    simpa only [Category.assoc, Limits.comp_zero, Limits.zero_comp] using h
  · intro h
    rw [h, Limits.zero_comp, Limits.comp_zero]

/-- Transport by an isomorphism preserves modification with the transported endpoint coordinate. -/
theorem modify_ofIso
    (s : S.Splitting) (a : S.X₃ ⟶ S.X₁) (e : S ≅ T) :
    (modify s a).ofIso e =
      modify (s.ofIso e) (e.inv.τ₃ ≫ a ≫ e.hom.τ₁) := by
  apply ext_s
  change e.inv.τ₃ ≫ (s.s + a ≫ S.f) ≫ e.hom.τ₂ =
    e.inv.τ₃ ≫ s.s ≫ e.hom.τ₂ +
      (e.inv.τ₃ ≫ a ≫ e.hom.τ₁) ≫ T.f
  simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, e.hom.comm₁₂]

end CategoryTheory.ShortComplex.Splitting
