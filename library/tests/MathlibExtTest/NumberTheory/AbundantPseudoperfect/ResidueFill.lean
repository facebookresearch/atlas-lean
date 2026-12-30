/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.AbundantPseudoperfect.ResidueFill
import Mathlib.Tactic

/-!
# Consecutive subset sums with four available primes
-/

open scoped ArithmeticFunction.sigma

namespace MathlibExt.NumberTheory.AbundantPseudoperfect

-- Test the equality case in both cardinality bounds and in the width allowance.
example : ∃ L ≤ 18022, Cover ({3, 5, 7, 11} ∪ Finset.Ico 30 300) L 8 := by
  refine seed_interval (H := 150) (D := 2) (m := 30) (Y := 11) (by decide)
    (fun _ hx ↦ (Finset.mem_Ico.mp hx).2) (by simp) (by decide)
    (by decide) ?_ (by decide)
  simp

end MathlibExt.NumberTheory.AbundantPseudoperfect
