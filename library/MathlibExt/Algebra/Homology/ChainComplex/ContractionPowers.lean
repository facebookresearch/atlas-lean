/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Tactic.Abel

/-!
# Squares and cubes of a chain contraction

For a nonnegative chain complex, a native contraction need not square to zero.
Its square commutes with the differential, while its cube has boundary equal
to the square. These identities account for the correction in the comparison
between alternating cyclic totals and regular Connes totals.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory HomologicalComplex

universe u v

namespace Homotopy

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {K : ChainComplex C ℕ} (h : Homotopy (𝟙 K) 0)

/-- The relevant degree-one component of the original native contraction. -/
abbrev contractionComponent (n : ℕ) : K.X n ⟶ K.X (n + 1) := h.hom n (n + 1)

/-- The contraction equation in degree zero has only its incoming term. -/
theorem contraction_zero :
    h.contractionComponent 0 ≫ K.d 1 0 = 𝟙 (K.X 0) := by
  have e := h.comm 0
  rw [HomologicalComplex.id_f, HomologicalComplex.zero_f_apply, add_zero,
    dNext_eq_zero h.hom 0 (by simp [ComplexShape.down_Rel]), zero_add,
    prevD_eq h.hom (show (ComplexShape.down ℕ).Rel 1 0 from rfl)] at e
  exact e.symm

/-- The contraction equation in each positive degree uses the actual
incoming and outgoing shape relations. -/
theorem contraction_succ (n : ℕ) :
    K.d (n + 1) n ≫ h.contractionComponent n +
      h.contractionComponent (n + 1) ≫ K.d (n + 2) (n + 1) = 𝟙 (K.X (n + 1)) := by
  have e := h.comm (n + 1)
  rw [HomologicalComplex.id_f, HomologicalComplex.zero_f_apply, add_zero,
    dNext_eq h.hom (show (ComplexShape.down ℕ).Rel (n + 1) n from rfl),
    prevD_eq h.hom (show (ComplexShape.down ℕ).Rel (n + 2) (n + 1) from rfl)] at e
  exact e.symm

/-- The upper contraction term is identity minus the lower one. -/
theorem contraction_sd_succ (n : ℕ) :
    h.contractionComponent (n + 1) ≫ K.d (n + 2) (n + 1) =
      𝟙 (K.X (n + 1)) - K.d (n + 1) n ≫ h.contractionComponent n := by
  apply (eq_sub_iff_add_eq).mpr
  simpa only [add_comm] using h.contraction_succ n

/-- The square has no lower term in degree zero. -/
theorem contraction_square_zero :
    (h.contractionComponent 0 ≫ h.contractionComponent 1) ≫ K.d 2 1 = 0 := by
  rw [Category.assoc, h.contraction_sd_succ 0, Preadditive.comp_sub,
    Category.comp_id, ← Category.assoc, h.contraction_zero,
    Category.id_comp, sub_self]

/-- The square of the contraction commutes with the differential. -/
theorem contraction_square_comm (n : ℕ) :
    (h.contractionComponent (n + 1) ≫ h.contractionComponent (n + 2)) ≫
        K.d (n + 3) (n + 2) =
      (K.d (n + 1) n ≫ h.contractionComponent n) ≫ h.contractionComponent (n + 1) := by
  rw [Category.assoc, h.contraction_sd_succ (n + 1), Preadditive.comp_sub,
    Category.comp_id, ← Category.assoc, h.contraction_sd_succ n,
    Preadditive.sub_comp, Category.id_comp]
  abel

/-- The cube has boundary equal to the square in degree zero. -/
theorem contraction_cube_zero :
    ((h.contractionComponent 0 ≫ h.contractionComponent 1) ≫ h.contractionComponent 2) ≫
        K.d 3 2 = h.contractionComponent 0 ≫ h.contractionComponent 1 := by
  rw [Category.assoc, h.contraction_sd_succ 1, Preadditive.comp_sub,
    Category.comp_id, ← Category.assoc, h.contraction_square_zero,
    CategoryTheory.Limits.zero_comp, sub_zero]

/-- In every positive degree the two boundary terms of the cube sum to the square. -/
theorem contraction_cube_succ (n : ℕ) :
    ((h.contractionComponent (n + 1) ≫ h.contractionComponent (n + 2)) ≫
        h.contractionComponent (n + 3)) ≫ K.d (n + 4) (n + 3) +
      ((K.d (n + 1) n ≫ h.contractionComponent n) ≫
        h.contractionComponent (n + 1)) ≫ h.contractionComponent (n + 2) =
      h.contractionComponent (n + 1) ≫ h.contractionComponent (n + 2) := by
  rw [Category.assoc, h.contraction_sd_succ (n + 2), Preadditive.comp_sub,
    Category.comp_id, ← Category.assoc, h.contraction_square_comm]
  abel

end Homotopy
