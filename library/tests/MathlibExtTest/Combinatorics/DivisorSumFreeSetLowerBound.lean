/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.DivisorSumFreeSetLowerBound

open MathlibExt.Combinatorics.DivisorSumFreeSetLowerBoundWanted

example : IsDivisorSumFree {1} := by
  intro x hx T hT hne
  simp only [Finset.mem_singleton] at hx
  subst x
  simp at hT
  exact (hne.ne_empty hT).elim

-- The two other elements need not be individually divisible by the centre.
example : ¬ IsDivisorSumFree {2, 3, 4} := by
  intro h
  apply h 3 (by simp) {2, 4} (by decide) (by simp)
  decide

example (h : ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 1 ≤ N →
    ∃ S : Finset ℕ, (∀ x ∈ S, 1 ≤ x ∧ x ≤ N) ∧ IsDivisorSumFree S ∧
      (S.card : ℝ) > (N : ℝ) ^ ((1 / 2 : ℝ) - ε)) : False :=
  conjecture_refuted h
