/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.OriginalSplittingMixedRectangles

/-!
# Faithful functors and splitting coordinates

A faithful additive functor reflects equality and vanishing of
splitting differences and section defects. It also reflects equality
of splittings and of their modification coordinates.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD

namespace CategoryTheory.ShortComplex.Splitting

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  (H : C ⥤ D) [H.Additive] [H.Faithful]
  {S T : ShortComplex C}

/-- A faithful additive functor reflects equality between two splitting-difference coordinates. -/
theorem difference_map_eq_iff
    (s t u v : S.Splitting) :
    difference (s.map H) (t.map H) =
        difference (u.map H) (v.map H) ↔
      difference s t = difference u v := by
  rw [← map_difference, ← map_difference]
  exact Functor.map_injective_iff H (difference s t) (difference u v)

/-- A faithful additive functor reflects vanishing of a splitting-difference coordinate. -/
theorem difference_map_zero_iff (s t : S.Splitting) :
    difference (s.map H) (t.map H) = 0 ↔ difference s t = 0 := by
  rw [← map_difference, ← H.map_zero]
  exact Functor.map_injective_iff H (difference s t) 0

/-- A faithful additive functor reflects equality of splittings. -/
theorem splitting_map_eq_iff (s t : S.Splitting) : s.map H = t.map H ↔ s = t := by
  rw [← difference_eq_zero_iff, difference_map_zero_iff,
    difference_eq_zero_iff]

/-- A faithful additive functor reflects vanishing of a section defect. -/
theorem sourceDefect_map_zero_iff
    (s : S.Splitting) (t : T.Splitting) (f : S ⟶ T) :
    sourceDefect (s.map H) (t.map H) (H.mapShortComplex.map f) = 0 ↔
      sourceDefect s t f = 0 := by
  rw [← map_sourceDefect, ← H.map_zero]
  exact Functor.map_injective_iff H (sourceDefect s t f) 0

/-- A faithful additive functor identifies two mapped modifications of one splitting exactly
when their coordinates agree. -/
theorem modify_map_eq_iff
    (s : S.Splitting) (a b : S.X₃ ⟶ S.X₁) :
    (modify s a).map H = (modify s b).map H ↔ a = b := by
  rw [splitting_map_eq_iff]
  constructor
  · intro h
    have hd := congrArg (difference s) h
    simpa only [difference_modify] using hd
  · rintro rfl
    rfl

end CategoryTheory.ShortComplex.Splitting
