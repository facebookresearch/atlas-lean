/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# Difference coordinates of splittings

For two splittings `s` and `t` of a short complex `S`, the coordinate
`difference s t = (t.s - s.s) ≫ s.r` is the unique map `S.X₃ ⟶ S.X₁`
whose composite with `S.f` is `t.s - s.s`. These coordinates satisfy
an additive cocycle and commute with additive functors.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD

namespace CategoryTheory.ShortComplex.Splitting

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {S : ShortComplex C}

/-- The difference of two sections is annihilated by the last map. -/
theorem sectionDifference_comp_g (s t : S.Splitting) :
    (t.s - s.s) ≫ S.g = 0 := by
  rw [Preadditive.sub_comp, t.s_g, s.s_g, sub_self]

/-- Lift `t.s - s.s` through the kernel cone defined by `s`. -/
def differenceKernelLift [HasZeroObject C] (s t : S.Splitting) : S.X₃ ⟶ S.X₁ :=
  (KernelFork.IsLimit.lift' s.fIsKernel (t.s - s.s)
    (by exact sectionDifference_comp_g s t)).1

/-- The difference coordinate `(t.s - s.s) ≫ s.r : S.X₃ ⟶ S.X₁` of two splittings. -/
def difference (s t : S.Splitting) : S.X₃ ⟶ S.X₁ :=
  (t.s - s.s) ≫ s.r

/-- The difference coordinate is the unique map whose composite with `S.f` is `t.s - s.s`. -/
theorem difference_comp_f (s t : S.Splitting) :
    difference s t ≫ S.f = t.s - s.s := by
  rw [difference, Category.assoc, s.r_f, Preadditive.comp_sub,
    Category.comp_id, ← Category.assoc, sectionDifference_comp_g,
    Limits.zero_comp, sub_zero]

/-- The kernel lift of the section difference equals its difference coordinate. -/
theorem differenceKernelLift_eq [HasZeroObject C] (s t : S.Splitting) :
    differenceKernelLift s t = difference s t := by
  let := s.mono_f
  apply (cancel_mono S.f).mp
  rw [difference_comp_f]
  exact (KernelFork.IsLimit.lift' s.fIsKernel (t.s - s.s)
    (sectionDifference_comp_g s t)).2

/-- A section is the sum of the base section and its difference coordinate followed by `S.f`. -/
theorem section_eq_add_difference (s t : S.Splitting) :
    t.s = s.s + difference s t ≫ S.f := by
  rw [difference_comp_f]
  abel

/-- The difference coordinate vanishes exactly when the two splittings are equal. -/
theorem difference_eq_zero_iff (s t : S.Splitting) :
    difference s t = 0 ↔ s = t := by
  constructor
  · intro h
    apply ext_s
    have hw := difference_comp_f s t
    rw [h, Limits.zero_comp] at hw
    exact (sub_eq_zero.mp hw.symm).symm
  · rintro rfl
    simp only [difference, sub_self, Limits.zero_comp]

/-- Difference coordinates satisfy `difference s u = difference s t + difference t u`. -/
theorem difference_cocycle (s t u : S.Splitting) :
    difference s u = difference s t + difference t u := by
  let := s.mono_f
  apply (cancel_mono S.f).mp
  rw [Preadditive.add_comp, difference_comp_f,
    difference_comp_f, difference_comp_f]
  abel

variable {D : Type uD} [Category.{vD} D] [Preadditive D]
  (H : C ⥤ D) [H.Additive]

/-- An additive functor maps a splitting difference to the difference of the mapped splittings. -/
theorem map_difference (s t : S.Splitting) :
    H.map (difference s t) = difference (s.map H) (t.map H) := by
  change H.map ((t.s - s.s) ≫ s.r) = (H.map t.s - H.map s.s) ≫ H.map s.r
  rw [H.map_comp, H.map_sub]

/-- An additive functor preserves the additive cocycle of splitting differences. -/
theorem map_difference_cocycle (s t u : S.Splitting) :
    difference (s.map H) (u.map H) =
      H.map (difference s t) + H.map (difference t u) := by
  rw [← map_difference, difference_cocycle, H.map_add]

end CategoryTheory.ShortComplex.Splitting
