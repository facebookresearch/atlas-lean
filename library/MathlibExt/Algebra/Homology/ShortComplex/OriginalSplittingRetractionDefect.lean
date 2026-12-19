/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.OriginalSplittingSourceDefectComposition

/-!
# Original retraction-square defect of a supplied splitting source map

The actual retraction square of an original short-complex map has a
difference annihilated by the original first map. Its native source
cokernel coordinate agrees with the original section defect.
This identifies the two actual square conditions without requiring
both as input. Composition retains the original endpoint order.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC

namespace CategoryTheory.ShortComplex.Splitting

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasZeroObject C]
  {S T : ShortComplex C}

/-- The actual original retraction-square difference is killed by the original first map. -/
theorem originalRetractionSquareDefect_f_comp
    (s : S.Splitting) (t : T.Splitting) (f : S ⟶ T) :
    S.f ≫ (f.τ₂ ≫ t.r - s.r ≫ f.τ₁) = 0 := by
  rw [Preadditive.comp_sub, ← Category.assoc, ← f.comm₁₂, Category.assoc,
    t.f_r, Category.comp_id, ← Category.assoc, s.f_r, Category.id_comp, sub_self]

/-- The original retraction-square coordinate reads the defect through the actual source section. -/
def originalRetractionDefect
    (s : S.Splitting) (t : T.Splitting) (f : S ⟶ T) : S.X₃ ⟶ T.X₁ :=
  s.s ≫ (f.τ₂ ≫ t.r - s.r ≫ f.τ₁)

/-- The original source last map reconstructs the actual retraction-square difference. -/
theorem g_comp_originalRetractionDefect
    (s : S.Splitting) (t : T.Splitting) (f : S ⟶ T) :
    S.g ≫ originalRetractionDefect s t f = f.τ₂ ≫ t.r - s.r ≫ f.τ₁ := by
  rw [originalRetractionDefect, ← Category.assoc, s.g_s,
    Preadditive.sub_comp, Category.id_comp, Category.assoc,
    originalRetractionSquareDefect_f_comp, Limits.comp_zero, sub_zero]

/-- The original retraction-square coordinate equals the original section-square coordinate. -/
theorem originalRetractionDefect_eq_sourceDefect
    (s : S.Splitting) (t : T.Splitting) (f : S ⟶ T) :
    originalRetractionDefect s t f = originalSourceDefect s t f := by
  rw [originalRetractionDefect, originalSourceDefect, Preadditive.comp_sub,
    Preadditive.sub_comp]
  have hs : s.s ≫ (s.r ≫ f.τ₁) = 0 := by
    rw [← Category.assoc, s.s_r, Limits.zero_comp]
  have ht : (f.τ₃ ≫ t.s) ≫ t.r = 0 := by
    rw [Category.assoc, t.s_r, Limits.comp_zero]
  rw [hs, ht, sub_zero, sub_zero, Category.assoc]

/-- The actual original retraction square commutes exactly when the supplied
section square commutes. -/
theorem originalRetractionSquare_iff_sectionSquare
    (s : S.Splitting) (t : T.Splitting) (f : S ⟶ T) :
    f.τ₂ ≫ t.r = s.r ≫ f.τ₁ ↔ s.s ≫ f.τ₂ = f.τ₃ ≫ t.s := by
  rw [← originalSourceDefect_eq_zero_iff, ← originalRetractionDefect_eq_sourceDefect]
  constructor
  · intro h
    simp only [originalRetractionDefect, h, sub_self, Limits.comp_zero]
  · intro h
    have hw := g_comp_originalRetractionDefect s t f
    rw [h, Limits.comp_zero] at hw
    exact sub_eq_zero.mp hw.symm

end CategoryTheory.ShortComplex.Splitting
