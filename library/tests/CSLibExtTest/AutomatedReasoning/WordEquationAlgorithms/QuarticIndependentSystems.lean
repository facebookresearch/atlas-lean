/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.AutomatedReasoning.WordEquationAlgorithms.QuarticIndependentSystems

/-!
# Tests for independent systems of quartic size
-/

namespace Cslib.AutomatedReasoning.ConstantFreeWordEquations.QuarticTests

-- For `m = 3` the unknowns are `x = 0, 1, 2`, `y = 3, 4, 5`, `z = 6, 7, 8` and `t = 9, 10, 11`.
example : quarticEquation (0 : Fin 3) 1 2 1 =
    .ofWords [0, 1, 2, 3, 4, 5, 6, 7, 8, 10] [10, 0, 1, 2, 3, 4, 5, 6, 7, 8] := rfl

-- There are no indices `i < j < k` for `m = 2`, so the system is empty.
example : quarticSystem 2 = ∅ := by
  rw [← Set.encard_eq_zero, ((independent_quarticSystem Bool).1 2 (by decide)).2.2.1]
  rfl

-- The three equations for `m = 3` form an independent system.
example : Independent Bool (quarticSystem 3) ∧ (quarticSystem 3).encard = 3 :=
  have h := (independent_quarticSystem Bool).1 3 (by decide)
  ⟨h.1, h.2.2.1⟩

-- Sizes `16` and `50` for `16` and `20` unknowns.
example : ∃ s, nonperiodicIndependentSize Bool 16 = some s ∧ (16 : ℕ) ≤ s :=
  ((independent_quarticSystem Bool).1 4 (by decide)).2.2.2.2

example : ∃ s, nonperiodicIndependentSize Bool 20 = some s ∧ (50 : ℕ) ≤ s :=
  ((independent_quarticSystem Bool).1 5 (by decide)).2.2.2.2

end Cslib.AutomatedReasoning.ConstantFreeWordEquations.QuarticTests
