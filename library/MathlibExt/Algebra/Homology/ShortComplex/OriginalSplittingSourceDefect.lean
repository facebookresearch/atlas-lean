/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.OriginalSplittingDifference

/-!
# Original source-map defects of supplied splitting sections

For an actual morphism of original short complexes, the section
square may fail. Its difference is killed by the target last map and
has a native target-kernel coordinate. That coordinate reconstructs
the section-square defect, vanishes exactly when the original square
commutes, and changes by the actual endpoint splitting-difference
maps when either supplied splitting is changed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC

namespace CategoryTheory.ShortComplex.Splitting

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasZeroObject C]
  {S T : ShortComplex C} (s : S.Splitting) (t : T.Splitting) (f : S ⟶ T)

/-- The actual original section-square difference is killed by the target last map. -/
theorem originalSectionSquareDefect_comp_g :
    (s.s ≫ f.τ₂ - f.τ₃ ≫ t.s) ≫ T.g = 0 := by
  rw [Preadditive.sub_comp, Category.assoc, f.comm₂₃,
    ← Category.assoc, s.s_g, Category.id_comp,
    Category.assoc, t.s_g, Category.comp_id, sub_self]

/-- The original source-map defect reads the actual section square through the target retraction. -/
def originalSourceDefect : S.X₃ ⟶ T.X₁ :=
  (s.s ≫ f.τ₂ - f.τ₃ ≫ t.s) ≫ t.r

/-- The actual original source-map defect reconstructs the original section-square difference. -/
theorem originalSourceDefect_comp_f :
    originalSourceDefect s t f ≫ T.f = s.s ≫ f.τ₂ - f.τ₃ ≫ t.s := by
  rw [originalSourceDefect, Category.assoc, t.r_f, Preadditive.comp_sub,
    Category.comp_id, ← Category.assoc, originalSectionSquareDefect_comp_g,
    Limits.zero_comp, sub_zero]

/-- The original source-map defect agrees with the actual native target-kernel lift. -/
theorem originalSourceDefect_eq_kernelLift :
    originalSourceDefect s t f =
      (KernelFork.IsLimit.lift' t.fIsKernel
        (s.s ≫ f.τ₂ - f.τ₃ ≫ t.s)
        (by exact originalSectionSquareDefect_comp_g s t f)).1 := by
  letI := t.mono_f
  apply (cancel_mono T.f).mp
  rw [originalSourceDefect_comp_f]
  exact (KernelFork.IsLimit.lift' t.fIsKernel
    (s.s ≫ f.τ₂ - f.τ₃ ≫ t.s)
    (originalSectionSquareDefect_comp_g s t f)).2.symm

/-- The original source defect vanishes exactly when the actual supplied section square commutes. -/
theorem originalSourceDefect_eq_zero_iff :
    originalSourceDefect s t f = 0 ↔ s.s ≫ f.τ₂ = f.τ₃ ≫ t.s := by
  constructor
  · intro h
    have hw := originalSourceDefect_comp_f s t f
    rw [h, Limits.zero_comp] at hw
    exact sub_eq_zero.mp hw.symm
  · intro h
    simp only [originalSourceDefect, h, sub_self, Limits.zero_comp]

/-- Changing the supplied source and target splittings retains the original endpoint affine law. -/
theorem originalSourceDefect_change_splittings
    (s' : S.Splitting) (t' : T.Splitting) :
    originalSourceDefect s' t' f = originalSourceDefect s t f +
      originalDifference s s' ≫ f.τ₁ - f.τ₃ ≫ originalDifference t t' := by
  letI := t.mono_f
  apply (cancel_mono T.f).mp
  rw [Preadditive.sub_comp, Preadditive.add_comp, originalSourceDefect_comp_f,
    originalSourceDefect_comp_f]
  have hsource : (originalDifference s s' ≫ f.τ₁) ≫ T.f =
      (s'.s - s.s) ≫ f.τ₂ := by
    rw [Category.assoc, f.comm₁₂, ← Category.assoc, originalDifference_comp_f]
  have htarget : (f.τ₃ ≫ originalDifference t t') ≫ T.f =
      f.τ₃ ≫ (t'.s - t.s) := by
    rw [Category.assoc, originalDifference_comp_f]
  rw [hsource, htarget, Preadditive.sub_comp, Preadditive.comp_sub]
  abel

end CategoryTheory.ShortComplex.Splitting
