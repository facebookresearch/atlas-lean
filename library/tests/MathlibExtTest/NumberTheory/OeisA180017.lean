/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.OeisA180017
import Mathlib.Order.Interval.Finset.Nat

/-! # Tests for recurring ternary minus binary digit sums -/

namespace MathlibExtTest.NumberTheory.OeisA180017

open MathlibExt.NumberTheory.OeisA180017Wanted

example (B : ℕ) : ∃ n > B, a n = -3 := by
  obtain ⟨n, hn, hB⟩ := (digitSumDifferencesRecur_holds (-3)).exists_gt B
  exact ⟨n, hB, hn⟩

example (B : ℕ) : ∃ n > B, a n = 0 := by
  obtain ⟨n, hn, hB⟩ := (digitSumDifferencesRecur_holds 0).exists_gt B
  exact ⟨n, hB, hn⟩

example (B : ℕ) : ∃ n > B, a n = 5 := by
  obtain ⟨n, hn, hB⟩ := (digitSumDifferencesRecur_holds 5).exists_gt B
  exact ⟨n, hB, hn⟩

end MathlibExtTest.NumberTheory.OeisA180017
