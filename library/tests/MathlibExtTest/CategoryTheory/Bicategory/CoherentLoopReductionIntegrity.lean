/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

import MathlibExt.CategoryTheory.Bicategory.CoherentLoop.ReductionPaths

/-! Public signed-word computation and positioned cancellation-path consumers. -/

namespace CategoryTheory.Bicategory.CoherentLoop.ReductionTests

open Reduction

example : reduceWord [] = [] := rfl

example : reduceWord [true, true, true] = [true, true, true] := by decide

example : reduceWord [false, false, false] = [false, false, false] := by decide

example : reduceWord [true, false] = [] := by decide

example : reduceWord [false, true] = [] := by decide

example : reduceWord [true, true, false, false] = [] := by decide

example : reduceWord [true, true, false] = [true] := by decide

example : reduceWord [false, true, true, false, false, false] = [false, false] := by decide

example : integerWord 3 = [true, true, true] := by simp [integerWord_formula]

example : integerWord (-3) = [false, false, false] := by simp [integerWord_formula]

example : wordInteger [true, true, true] = 3 := by
  have representative : integerWord 3 = [true, true, true] := by simp [integerWord_formula]
  rw [← representative, wordInteger_integerWord]

example : wordInteger [false, false, false] = -3 := by
  have representative : integerWord (-3) = [false, false, false] := by simp [integerWord_formula]
  rw [← representative, wordInteger_integerWord]

/-- The middle positive/negative pair cancels while both outside letters stay. -/
def middleCancellation : CancelStep [true, true, false, false] [true, false] :=
  CancelStep.cons true (CancelStep.head true [false])

/-- The original middle step precedes the remaining outside cancellation. -/
def nestedCancellation : CancelPath [true, true, false, false] [] :=
  CancelPath.cons middleCancellation
    (CancelPath.cons (CancelStep.head true []) (CancelPath.refl []))

example : reduceWord [true, true, false, false] = [] := by
  simpa only [reduceWord_nil] using nestedCancellation.reduceWord_eq

example : nestedCancellation.append (CancelPath.refl []) = nestedCancellation := rfl

end CategoryTheory.Bicategory.CoherentLoop.ReductionTests
