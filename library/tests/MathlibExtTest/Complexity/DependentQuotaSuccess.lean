/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.DependentQuotaSuccess
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example {I : Type*} [Fintype I] [DecidableEq I] (p : I → ℝ)
    (unit : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    (∃ W : Finset I → ℝ, ((∀ s, 0 ≤ W s) ∧ (∑ s, W s) = 1 ∧
      ∀ i, (∑ s with i ∈ s, W s) = p i) ∧ 1 ≤ ∑ s with k ≤ s.card, W s) ↔
      (k : ℝ) ≤ ∑ i, p i := by
  simpa [min_eq_left (unit _).2] using (dependent_quota_success p unit k).1 1
    (show (1 : ℝ) ∈ Set.Icc 0 1 from ⟨zero_le_one, le_rfl⟩)
