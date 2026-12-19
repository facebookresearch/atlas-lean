/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.KernelCoefficientDefectExactness

/-!
# Monic and invertible kernel comparisons

The exact source-to-comparison obstruction row need not begin with a monomorphism.
If κ : F(ker S.g) → ker F(S.g) is monic, cancellation shows that source defects
embed in coefficient obstructions. If κ is invertible, every intermediate target
morphism lifts through κ, so the source-defect map is bijective. Thus preservation
of the particular kernel removes the comparison contribution; it does not assert
that the map on original Hom groups is full.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD

namespace CategoryTheory.ShortComplex.KernelCoefficientDefects

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  {S : ShortComplex C} [HasKernel S.g] (P : C)
  (F : C ⥤ D) [F.Additive] [HasKernel (F.map S.g)]

/-- For monic κ, the source-defect map is injective: an equality of compared
classes cancels κ before passing back to the source-image quotient. -/
theorem sourceDefectMap_injective [Mono (kernelComparison S.g F)] :
    Function.Injective (sourceDefectMap (S := S) P F) := by
  intro x y hxy
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective (sourceImage (S := S) P F) x
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk'_surjective (sourceImage (S := S) P F) y
  change sourceDefectMap (S := S) P F (QuotientAddGroup.mk a) =
    sourceDefectMap (S := S) P F (QuotientAddGroup.mk b) at hxy
  rw [sourceDefectMap_mk, sourceDefectMap_mk, QuotientAddGroup.eq_iff_sub_mem] at hxy
  obtain ⟨k, hk⟩ := hxy
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  refine ⟨k, ?_⟩
  apply (cancel_mono (kernelComparison S.g F)).1
  change F.map k ≫ kernelComparison S.g F = (a - b) ≫ kernelComparison S.g F
  change F.map k ≫ kernelComparison S.g F =
    a ≫ kernelComparison S.g F - b ≫ kernelComparison S.g F at hk
  rw [Preadditive.sub_comp]
  exact hk

/-- For monic κ, the source defect of b vanishes precisely when b is the image
of an original kernel morphism, not merely when their compared images agree. -/
theorem sourceDefectMap_mk_eq_zero_iff_original [Mono (kernelComparison S.g F)]
    (b : F.obj P ⟶ F.obj (kernel S.g)) :
    sourceDefectMap (S := S) P F (QuotientAddGroup.mk b) = 0 ↔
      ∃ k : P ⟶ kernel S.g, F.map k = b := by
  rw [sourceDefectMap_mk_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, (cancel_mono (kernelComparison S.g F)).1 hk⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, rfl⟩

/-- For invertible κ, all coefficient obstructions are represented by source
fullness defects at the same original object P. -/
theorem sourceDefectMap_bijective [IsIso (kernelComparison S.g F)] :
    Function.Bijective (sourceDefectMap (S := S) P F) := by
  refine ⟨sourceDefectMap_injective (S := S) P F, ?_⟩
  apply (sourceDefectMap_surjective_iff (S := S) P F).2
  intro k
  refine ⟨k ≫ inv (kernelComparison S.g F), ?_⟩
  change (k ≫ inv (kernelComparison S.g F)) ≫ kernelComparison S.g F = k
  rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- If F is surjective on this original kernel Hom group, the source-image
quotient has only its zero class. This is a local fullness condition. -/
theorem sourceDefect_eq_zero_of_original_hom_surjective
    (hF : Function.Surjective
      (F.mapAddHom : (P ⟶ kernel S.g) →+ (F.obj P ⟶ F.obj (kernel S.g))))
    (z : sourceDefect (S := S) P F) : z = 0 := by
  refine QuotientAddGroup.induction_on z ?_
  intro b
  apply QuotientAddGroup.eq_zero_iff.mpr
  exact hF b

end CategoryTheory.ShortComplex.KernelCoefficientDefects
