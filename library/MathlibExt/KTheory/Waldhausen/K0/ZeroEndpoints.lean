/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.KTheory.Waldhausen.K0.Basic

/-!
# Zero objects and zero endpoints in Waldhausen K₀

The class of any zero object vanishes. Consequently, in a cofibration sequence
with a zero source or a zero cofiber, the other two objects have equal classes.
-/

public section

open CategoryTheory Limits

namespace WaldhausenKTheory.K0

universe v u

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [WaldhausenCategoryWithoutGluing C]

/-- The class of any zero object vanishes, regardless of the chosen zero object. -/
lemma mk_eq_zero_of_isZero {Z : C} (hZ : IsZero Z) : (K0.mk Z : K0 C) = 0 :=
  (mk_eq_of_iso hZ.isoZero).trans mk_zero

/-- In a cofibration sequence with zero source, the middle and cofiber classes agree. -/
lemma mk_eq_of_cofibrationSequence_of_isZero_left {X Y Z : C} {i : X ⟶ Y} {p : Y ⟶ Z}
    (h : IsCofibrationSequence i p) (hX : IsZero X) : (K0.mk Y : K0 C) = K0.mk Z := by
  simpa only [mk_eq_zero_of_isZero hX, zero_add] using mk_eq_of_cofibrationSequence h

/-- In a cofibration sequence with zero cofiber, the middle and source classes agree. -/
lemma mk_eq_of_cofibrationSequence_of_isZero_right {X Y Z : C} {i : X ⟶ Y} {p : Y ⟶ Z}
    (h : IsCofibrationSequence i p) (hZ : IsZero Z) : (K0.mk Y : K0 C) = K0.mk X := by
  simpa only [mk_eq_zero_of_isZero hZ, add_zero] using mk_eq_of_cofibrationSequence h

end WaldhausenKTheory.K0
