/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.OriginalSplittingSourceDefectComposition

/-!
# Retraction and section defects

The difference `f.τ₂ ≫ t.r - s.r ≫ f.τ₁` factors through `S.g`.
Its coordinate agrees with the section defect. A morphism therefore
commutes with the chosen retractions exactly when it commutes with
the chosen sections.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC

namespace CategoryTheory.ShortComplex.Splitting

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {S T : ShortComplex C}

/-- The retraction-square difference of a morphism is annihilated by the source first map. -/
theorem retractionSquareDefect_f_comp
    (s : S.Splitting) (t : T.Splitting) (f : S ⟶ T) :
    S.f ≫ (f.τ₂ ≫ t.r - s.r ≫ f.τ₁) = 0 := by
  rw [Preadditive.comp_sub, ← Category.assoc, ← f.comm₁₂, Category.assoc,
    t.f_r, Category.comp_id, ← Category.assoc, s.f_r, Category.id_comp, sub_self]

/-- Read the retraction-square difference by precomposing with the source section. -/
def retractionDefect
    (s : S.Splitting) (t : T.Splitting) (f : S ⟶ T) : S.X₃ ⟶ T.X₁ :=
  s.s ≫ (f.τ₂ ≫ t.r - s.r ≫ f.τ₁)

/-- The source last map followed by the retraction defect is the retraction-square difference. -/
theorem g_comp_retractionDefect
    (s : S.Splitting) (t : T.Splitting) (f : S ⟶ T) :
    S.g ≫ retractionDefect s t f = f.τ₂ ≫ t.r - s.r ≫ f.τ₁ := by
  rw [retractionDefect, ← Category.assoc, s.g_s,
    Preadditive.sub_comp, Category.id_comp, Category.assoc,
    retractionSquareDefect_f_comp, Limits.comp_zero, sub_zero]

/-- The retraction defect equals the section defect. -/
theorem retractionDefect_eq_sourceDefect
    (s : S.Splitting) (t : T.Splitting) (f : S ⟶ T) :
    retractionDefect s t f = sourceDefect s t f := by
  rw [retractionDefect, sourceDefect, Preadditive.comp_sub,
    Preadditive.sub_comp]
  have hs : s.s ≫ (s.r ≫ f.τ₁) = 0 := by
    rw [← Category.assoc, s.s_r, Limits.zero_comp]
  have ht : (f.τ₃ ≫ t.s) ≫ t.r = 0 := by
    rw [Category.assoc, t.s_r, Limits.comp_zero]
  rw [hs, ht, sub_zero, sub_zero, Category.assoc]

/-- A morphism commutes with the chosen retractions exactly when it commutes with the chosen
sections. -/
theorem retractionSquare_iff_sectionSquare
    (s : S.Splitting) (t : T.Splitting) (f : S ⟶ T) :
    f.τ₂ ≫ t.r = s.r ≫ f.τ₁ ↔ s.s ≫ f.τ₂ = f.τ₃ ≫ t.s := by
  rw [← sourceDefect_eq_zero_iff, ← retractionDefect_eq_sourceDefect]
  constructor
  · intro h
    simp only [retractionDefect, h, sub_self, Limits.comp_zero]
  · intro h
    have hw := g_comp_retractionDefect s t f
    rw [h, Limits.comp_zero] at hw
    exact sub_eq_zero.mp hw.symm

end CategoryTheory.ShortComplex.Splitting
