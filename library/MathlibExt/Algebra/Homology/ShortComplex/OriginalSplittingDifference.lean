/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# Original difference coordinates of two supplied native splittings

The difference of the original two sections is killed by the actual
last map. The supplied splitting makes the original first map its
native kernel. Its universal lift agrees with the direct original
coordinate obtained by postcomposing the section difference with the
first retraction. Triple splitting changes satisfy the additive
cocycle law. Actual additive coefficients retain these coordinates
without a kernel-preservation hypothesis.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD

namespace CategoryTheory.ShortComplex.Splitting

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasZeroObject C]
  {S : ShortComplex C}

/-- The original section difference is killed by the actual last sequence map. -/
theorem originalSectionDifference_comp_g (s t : S.Splitting) :
    (t.s - s.s) ≫ S.g = 0 := by
  rw [Preadditive.sub_comp, t.s_g, s.s_g, sub_self]

/-- The actual native kernel lift gives the original section-difference coordinate. -/
def originalDifferenceKernelLift (s t : S.Splitting) : S.X₃ ⟶ S.X₁ :=
  (KernelFork.IsLimit.lift' s.fIsKernel (t.s - s.s)
    (by exact originalSectionDifference_comp_g s t)).1

/-- The direct original coordinate reads the section difference through the actual retraction. -/
def originalDifference (s t : S.Splitting) : S.X₃ ⟶ S.X₁ :=
  (t.s - s.s) ≫ s.r

/-- The original direct coordinate reconstructs the actual section difference. -/
theorem originalDifference_comp_f (s t : S.Splitting) :
    originalDifference s t ≫ S.f = t.s - s.s := by
  rw [originalDifference, Category.assoc, s.r_f, Preadditive.comp_sub,
    Category.comp_id, ← Category.assoc, originalSectionDifference_comp_g,
    Limits.zero_comp, sub_zero]

/-- The actual native kernel lift agrees with the direct original difference coordinate. -/
theorem originalDifferenceKernelLift_eq (s t : S.Splitting) :
    originalDifferenceKernelLift s t = originalDifference s t := by
  letI := s.mono_f
  apply (cancel_mono S.f).mp
  rw [originalDifference_comp_f]
  exact (KernelFork.IsLimit.lift' s.fIsKernel (t.s - s.s)
    (originalSectionDifference_comp_g s t)).2

/-- The original section is recovered from its chosen comparison coordinate. -/
theorem section_eq_originalDifference (s t : S.Splitting) :
    t.s = s.s + originalDifference s t ≫ S.f := by
  rw [originalDifference_comp_f]
  abel

/-- The original coordinate vanishes exactly when the two supplied splittings agree. -/
theorem originalDifference_eq_zero_iff (s t : S.Splitting) :
    originalDifference s t = 0 ↔ s = t := by
  constructor
  · intro h
    apply ext_s
    have hw := originalDifference_comp_f s t
    rw [h, Limits.zero_comp] at hw
    exact (sub_eq_zero.mp hw.symm).symm
  · rintro rfl
    simp only [originalDifference, sub_self, Limits.zero_comp]

/-- Triple changes of supplied native splittings retain the original additive cocycle. -/
theorem originalDifference_cocycle (s t u : S.Splitting) :
    originalDifference s u = originalDifference s t + originalDifference t u := by
  letI := s.mono_f
  apply (cancel_mono S.f).mp
  rw [Preadditive.add_comp, originalDifference_comp_f,
    originalDifference_comp_f, originalDifference_comp_f]
  abel

variable {D : Type uD} [Category.{vD} D] [Preadditive D] [HasZeroObject D]
  (H : C ⥤ D) [H.Additive]

/-- Actual additive coefficients retain the original direct splitting-difference coordinate. -/
theorem map_originalDifference (s t : S.Splitting) :
    H.map (originalDifference s t) = originalDifference (s.map H) (t.map H) := by
  change H.map ((t.s - s.s) ≫ s.r) = (H.map t.s - H.map s.s) ≫ H.map s.r
  rw [H.map_comp, H.map_sub]

/-- Actual additive coefficients retain the original triple splitting-change cocycle. -/
theorem map_originalDifference_cocycle (s t u : S.Splitting) :
    originalDifference (s.map H) (u.map H) =
      H.map (originalDifference s t) + H.map (originalDifference t u) := by
  rw [← map_originalDifference, originalDifference_cocycle, H.map_add]

end CategoryTheory.ShortComplex.Splitting
