/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.OriginalSplittingAffineCoordinates

/-!
# Original base-choice changes of affine splitting coordinates

Changing the supplied base splitting translates the original affine
coordinates by its actual original difference. Native cancellation
and the proved splitting cocycle give the change, its inverse, and
its triple-choice composition. The actual modification construction
therefore expresses one original splitting consistently in any
supplied base, without a desired coordinate or comparison premise.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC

namespace CategoryTheory.ShortComplex.Splitting

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasZeroObject C]
  {S : ShortComplex C}

/-- The original reverse difference negates the actual chosen splitting coordinate. -/
theorem originalDifference_reverse (s t : S.Splitting) :
    originalDifference t s = -originalDifference s t := by
  have hc := originalDifference_cocycle s t s
  have hz : originalDifference s s = 0 :=
    (originalDifference_eq_zero_iff s s).mpr rfl
  rw [hz] at hc
  abel

/-- Changing the supplied original base translates the actual splitting coordinate. -/
theorem originalDifference_change_base (s t u : S.Splitting) :
    originalDifference t u = originalDifference s u - originalDifference s t := by
  have hc := originalDifference_cocycle s t u
  rw [hc]
  abel

/-- The actual coordinate of a modified original target in a new supplied base is translated. -/
theorem originalDifference_modify_change_base
    (s t : S.Splitting) (a : S.X₃ ⟶ S.X₁) :
    originalDifference t (originalModify s a) = a - originalDifference s t := by
  rw [originalDifference_change_base s t, originalDifference_modify]

/-- The original splitting reconstructed from a new base has the translated endpoint coordinate. -/
theorem originalModify_change_base
    (s t : S.Splitting) (a : S.X₃ ⟶ S.X₁) :
    originalModify t (a - originalDifference s t) = originalModify s a := by
  rw [← originalDifference_modify_change_base s t a,
    originalModify_difference]

/-- Actual successive original base changes retain the additive coordinate cocycle. -/
theorem originalDifference_three_base_changes
    (s t u : S.Splitting) (a : S.X₃ ⟶ S.X₁) :
    (a - originalDifference s t) - originalDifference t u =
      a - originalDifference s u := by
  rw [originalDifference_cocycle s t u]
  abel

/-- The original coordinate of a target equals its coordinate in a second base plus
the base shift. -/
theorem originalDifference_restore_base (s t u : S.Splitting) :
    originalDifference s u = originalDifference t u + originalDifference s t := by
  rw [originalDifference_cocycle s t u]
  exact add_comm _ _

end CategoryTheory.ShortComplex.Splitting
