/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.ArndtCompositionsGeneratingFunctionsArndtCompositionCountEqAlternatingSumAndRecurrence
import Mathlib.Tactic.NormNum

/-!
# Tests for the Arndt composition alternating sum and recurrence
-/

namespace MetaMathlibExt

-- The alternating sum for weight six and three parts has three terms.
example : (arndtCompositionCount (fun _ => True) 6 3 : ℤ) = 4 := by
  rw [arndtCompositionCount_eq_alternating_sum_and_recurrence.1 6 3]
  decide

-- The empty composition is counted using the generalized upper index `-1`.
example : (arndtCompositionCount (fun _ => True) 0 0 : ℤ) = 1 := by
  rw [arndtCompositionCount_eq_alternating_sum_and_recurrence.1]
  simp

-- Below the minimum weight, the count vanishes.
example : (arndtCompositionCount (fun _ => True) 5 4 : ℤ) = 0 := by
  simpa using arndtCompositionCount_eq_alternating_sum_and_recurrence.1 5 4

-- At this weight, all four terms on the right of the recurrence are nonzero.
example : (arndtCompositionCount (fun _ => True) 7 3 : ℤ) = 6 := by
  rw [arndtCompositionCount_eq_alternating_sum_and_recurrence.2 7 3 (by decide) (by decide)]
  change (arndtCompositionCount (fun _ => True) 6 3 : ℤ) +
    arndtCompositionCount (fun _ => True) 5 3 - arndtCompositionCount (fun _ => True) 4 3 +
      arndtCompositionCount (fun _ => True) 4 1 = 6
  have h₁ : arndtCompositionCount (fun _ => True) 5 3 = 2 := by decide
  have h₂ : arndtCompositionCount (fun _ => True) 4 3 = 1 := by decide
  have h₃ : arndtCompositionCount (fun _ => True) 4 1 = 1 := by decide
  norm_num [arndtCompositionCount_six_three, h₁, h₂, h₃]

end MetaMathlibExt
