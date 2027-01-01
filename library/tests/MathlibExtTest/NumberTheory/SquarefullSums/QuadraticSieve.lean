/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SquarefullSums.QuadraticSieve

/-!
# Tests for avoiding finitely many odd primes
-/

open MathlibExt.NumberTheory.SquarefullSums

open Finset

example (a b c : ℕ) : survivors ∅ 1 a b c = {0} := by simp [survivors]

example (a c : ℕ) : 6 ≤ #(survivors {3, 5} 30 a 2 c) := by
  have h := card_survivors {3, 5} 2 a 2 c (by
    intro q hq
    simp at hq
    rcases hq with rfl | rfl <;> decide)
  simpa using h

example : survivors {3} 3 0 1 2 = {0} := by
  unfold survivors
  decide
