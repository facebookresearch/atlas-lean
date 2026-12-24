/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Bernoulli.PolyBernoulliNegativeIndex
import Mathlib.Tactic.NormNum

/-!
# Tests of the Stirling-sum formula for poly-Bernoulli numbers of negative index

Evaluates the closed formula for `polyBernoulli n (-k)` at order `0` for every index `n`, and at
index `3` and order `-2`.
-/

namespace MathlibExtTest.NumberTheory.Bernoulli.PolyBernoulliNegativeIndex

open MetaMathlibExt

/-- Using the closed formula: the poly-Bernoulli number of order `0` is `1` for every index, and the
one of index `3` and order `-2` is `46`. -/
example (n : ℕ) :
    polyBernoulli n (-((0 : ℕ) : ℤ)) = 1 ∧ polyBernoulli 3 (-((2 : ℕ) : ℤ)) = 46 := by
  refine ⟨?_, ?_⟩ <;> rw [polyBernoulli_neg_eq_sum_stirlingSecond]
  · simp [Nat.stirlingSecond_one_right]
  · norm_num [Finset.sum_range_succ, Nat.stirlingSecond, Nat.factorial]

end MathlibExtTest.NumberTheory.Bernoulli.PolyBernoulliNegativeIndex
