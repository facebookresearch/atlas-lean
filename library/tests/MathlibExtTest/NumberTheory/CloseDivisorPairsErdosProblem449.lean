/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CloseDivisorPairsErdosProblem449
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

/-!
# Tests for pairs of close divisors

Concrete counts check the strict inequalities, and a corollary of
`MathlibExt.NumberTheory.CloseDivisorPairsErdosProblem449Wanted.closeDivisorPairCountSmallAlmostAlways_refuted` (https://www.erdosproblems.com/449)
exhibits a positive threshold whose small-ratio set fails to have natural density one.
-/

namespace MathlibExtTest.NumberTheory.CloseDivisorPairsErdosProblem449

open MathlibExt.NumberTheory.CloseDivisorPairsErdosProblem449Wanted

example : closeDivisorPairCount 6 = 1 := by decide

example : closeDivisorPairCount 12 = 3 := by decide

example : (closeDivisorPairCount 6 : ℝ) = (1 / 4 : ℝ) * (6 : ℕ).divisors.card := by
  have hc : closeDivisorPairCount 6 = 1 := by decide
  have hd : (6 : ℕ).divisors.card = 4 := by decide
  norm_num [hc, hd]

example : ∃ ε : ℝ, 0 < ε ∧
    ¬ {n : ℕ | (closeDivisorPairCount n : ℝ) < ε * n.divisors.card}.HasDensity 1 := by
  have h := closeDivisorPairCountSmallAlmostAlways_refuted
  unfold closeDivisorPairCountSmallAlmostAlways at h
  push Not at h
  exact h

end MathlibExtTest.NumberTheory.CloseDivisorPairsErdosProblem449
