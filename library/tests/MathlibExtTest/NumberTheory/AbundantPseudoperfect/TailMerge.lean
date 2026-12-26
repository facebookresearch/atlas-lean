/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.AbundantPseudoperfect.TailMerge
import Mathlib.Tactic

/-!
# Checks for the tail merge
-/

open scoped ArithmeticFunction.sigma

namespace MathlibExt.NumberTheory.AbundantPseudoperfect

-- The initial width 7 reaches both successive ratios but is less than 3 * 5.
example : ∃ L W, Cover (Nat.properDivisors 120) L W ∧ L ≤ 40 ∧ 120 ≤ W := by
  have ht : Cover (Nat.properDivisors 8) 0 7 := by
    intro j hj
    interval_cases j <;> decide
  obtain ⟨L, W, hc, hl, hw⟩ := merge (P := {3, 5}) (X := 3) (by decide) ht
    (by decide) (by decide) (by decide)
  norm_num at hl hw hc
  refine ⟨L, W, hc, by omega, ?_⟩
  have : (120 : ℝ) ≤ W := by linarith
  exact_mod_cast this

end MathlibExt.NumberTheory.AbundantPseudoperfect
