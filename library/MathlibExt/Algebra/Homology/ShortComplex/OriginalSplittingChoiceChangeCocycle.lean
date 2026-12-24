/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.OriginalSplittingAffineCoordinates

/-!
# Change of base for splitting coordinates

The difference cocycle gives negation on reversing two splittings
and translation on changing the base splitting. Successive base
changes add their coordinates, and modification respects translation.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC

namespace CategoryTheory.ShortComplex.Splitting

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {S : ShortComplex C}

/-- Difference coordinates satisfy `difference t s = -difference s t`. -/
theorem difference_symm (s t : S.Splitting) :
    difference t s = -difference s t := by
  have hc := difference_cocycle s t s
  have hz : difference s s = 0 :=
    (difference_eq_zero_iff s s).mpr rfl
  rw [hz] at hc
  exact eq_neg_of_add_eq_zero_right hc.symm

/-- Changing the base from `s` to `t` subtracts `difference s t` from each difference
coordinate. -/
theorem difference_change_base (s t u : S.Splitting) :
    difference t u = difference s u - difference s t := by
  have hc := difference_cocycle s t u
  rw [hc]
  abel

/-- The coordinate of a modification by `a` relative to `t` is `a - difference s t`. -/
theorem difference_modify_change_base
    (s t : S.Splitting) (a : S.X₃ ⟶ S.X₁) :
    difference t (modify s a) = a - difference s t := by
  rw [difference_change_base s t, difference_modify]

/-- The same splitting is obtained by translating its modification coordinate to a new base. -/
theorem modify_change_base
    (s t : S.Splitting) (a : S.X₃ ⟶ S.X₁) :
    modify t (a - difference s t) = modify s a := by
  rw [← difference_modify_change_base s t a,
    modify_difference]

/-- Translations of difference coordinates compose by the difference cocycle. -/
theorem difference_sub_sub
    (s t u : S.Splitting) (a : S.X₃ ⟶ S.X₁) :
    (a - difference s t) - difference t u =
      a - difference s u := by
  rw [difference_cocycle s t u]
  abel

/-- A difference coordinate equals its coordinate relative to a second base plus the base
difference. -/
theorem difference_eq_add (s t u : S.Splitting) :
    difference s u = difference t u + difference s t := by
  rw [difference_cocycle s t u]
  exact add_comm _ _

end CategoryTheory.ShortComplex.Splitting
