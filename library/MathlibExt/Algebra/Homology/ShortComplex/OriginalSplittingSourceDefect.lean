/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.OriginalSplittingDifference

/-!
# Section defects of short-complex morphisms

Given splittings of `S` and `T`, a morphism `f : S ⟶ T` has defect
`(s.s ≫ f.τ₂ - f.τ₃ ≫ t.s) ≫ t.r : S.X₃ ⟶ T.X₁`. The defect
reconstructs the section-square difference and vanishes exactly when
the chosen sections commute with `f`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC

namespace CategoryTheory.ShortComplex.Splitting

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {S T : ShortComplex C} (s : S.Splitting) (t : T.Splitting) (f : S ⟶ T)

/-- The section-square difference of a short-complex morphism is annihilated by the target last
map. -/
theorem sectionDefect_comp_g :
    (s.s ≫ f.τ₂ - f.τ₃ ≫ t.s) ≫ T.g = 0 := by
  rw [Preadditive.sub_comp, Category.assoc, f.comm₂₃,
    ← Category.assoc, s.s_g, Category.id_comp,
    Category.assoc, t.s_g, Category.comp_id, sub_self]

/-- The section-square defect `(s.s ≫ f.τ₂ - f.τ₃ ≫ t.s) ≫ t.r : S.X₃ ⟶ T.X₁`. -/
def sourceDefect : S.X₃ ⟶ T.X₁ :=
  (s.s ≫ f.τ₂ - f.τ₃ ≫ t.s) ≫ t.r

/-- The defect followed by `T.f` is the difference of the two section-square composites. -/
theorem sourceDefect_comp_f :
    sourceDefect s t f ≫ T.f = s.s ≫ f.τ₂ - f.τ₃ ≫ t.s := by
  rw [sourceDefect, Category.assoc, t.r_f, Preadditive.comp_sub,
    Category.comp_id, ← Category.assoc, sectionDefect_comp_g,
    Limits.zero_comp, sub_zero]

/-- The defect equals the kernel lift of the section-square difference. -/
theorem sourceDefect_eq_kernelLift [HasZeroObject C] :
    sourceDefect s t f =
      (KernelFork.IsLimit.lift' t.fIsKernel
        (s.s ≫ f.τ₂ - f.τ₃ ≫ t.s)
        (by exact sectionDefect_comp_g s t f)).1 := by
  let := t.mono_f
  apply (cancel_mono T.f).mp
  rw [sourceDefect_comp_f]
  exact (KernelFork.IsLimit.lift' t.fIsKernel
    (s.s ≫ f.τ₂ - f.τ₃ ≫ t.s)
    (sectionDefect_comp_g s t f)).2.symm

/-- The defect vanishes exactly when the chosen sections commute with `f`. -/
theorem sourceDefect_eq_zero_iff :
    sourceDefect s t f = 0 ↔ s.s ≫ f.τ₂ = f.τ₃ ≫ t.s := by
  constructor
  · intro h
    have hw := sourceDefect_comp_f s t f
    rw [h, Limits.zero_comp] at hw
    exact sub_eq_zero.mp hw.symm
  · intro h
    simp only [sourceDefect, h, sub_self, Limits.zero_comp]

/-- Changing the source and target splittings changes the defect by `difference s s′ ≫ f.τ₁ -
f.τ₃ ≫ difference t t′`. -/
theorem sourceDefect_change_splittings
    (s' : S.Splitting) (t' : T.Splitting) :
    sourceDefect s' t' f = sourceDefect s t f +
      difference s s' ≫ f.τ₁ - f.τ₃ ≫ difference t t' := by
  let := t.mono_f
  apply (cancel_mono T.f).mp
  rw [Preadditive.sub_comp, Preadditive.add_comp, sourceDefect_comp_f,
    sourceDefect_comp_f]
  have hsource : (difference s s' ≫ f.τ₁) ≫ T.f =
      (s'.s - s.s) ≫ f.τ₂ := by
    rw [Category.assoc, f.comm₁₂, ← Category.assoc, difference_comp_f]
  have htarget : (f.τ₃ ≫ difference t t') ≫ T.f =
      f.τ₃ ≫ (t'.s - t.s) := by
    rw [Category.assoc, difference_comp_f]
  rw [hsource, htarget, Preadditive.sub_comp, Preadditive.comp_sub]
  abel

end CategoryTheory.ShortComplex.Splitting
