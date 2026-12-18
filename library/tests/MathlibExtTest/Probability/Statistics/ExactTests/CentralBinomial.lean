/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.ExactTests.CentralBinomial
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open ProbabilityTheory Set MathlibExt.Probability.Statistics.ExactTests

-- No trials: both tails contain the entire law, so the cap matters.
example (p : unitInterval) : centralBinomialPValue 0 p 0 = 1 := by
  rw [centralBinomialPValue_eq_binomTail, binomTail_zero, binomTail_of_lt (by decide)]
  norm_num

-- A point-mass null: even one success is impossible.
example {n x : ℕ} (hx : 1 ≤ x) : centralBinomialPValue n 0 x = 0 := by
  rw [centralBinomialPValue_eq_binomTail]
  change min 1 (2 * min (binomTail n x 0) (1 - binomTail n (x + 1) 0)) = 0
  rw [binomTail_zero_right hx, binomTail_zero_right (Nat.le_add_left 1 x)]
  norm_num

-- At the other deterministic null all successes are observed.
example (n : ℕ) : centralBinomialPValue n 1 n = 1 := by
  rw [centralBinomialPValue_eq_binomTail, binomTail_of_lt (Nat.lt_succ_self n)]
  change min 1 (2 * min (binomTail n n 1) (1 - 0)) = 1
  rw [binomTail_one_right le_rfl]
  norm_num

-- One trial, no successes, p = 3/4: equality at level 1/2 means rejection even
-- though the closed interval includes the null probability.
example : let p : unitInterval := ⟨3 / 4, by constructor <;> norm_num⟩
    centralBinomialPValue 1 p 0 ≤ 1 / 2 ∧
    (p : ℝ) ∈ Icc (clopperPearsonLower 1 0 (1 / 2)) (clopperPearsonUpper 1 0 (1 / 2)) := by
  intro p
  have h : centralBinomialPValue 1 p 0 = 1 / 2 := by
    rw [centralBinomialPValue_eq_binomTail, binomTail_zero]
    norm_num [p, binomTail, Finset.Icc_self]
  exact ⟨h.le, (le_centralBinomialPValue_iff (by decide) p (by norm_num) (by norm_num)).mp h.ge⟩

-- For two successes in two trials with p = 1/4 the three masses are 9/16, 6/16
-- and 1/16. The central test doubles the last mass, unlike probability ordering.
example : centralBinomialPValue 2 ⟨1 / 4, by constructor <;> norm_num⟩ 2 = 1 / 8 := by
  rw [centralBinomialPValue_eq_sums]
  have h : Finset.Icc 0 2 = ({0, 1, 2} : Finset ℕ) := by decide
  norm_num [h, Finset.Icc_self, Nat.choose]

-- Nonrejection includes the natural boundary when there are no successes.
example (n : ℕ) {α : ℝ} (h₀ : 0 < α) (h₁ : α < 1) :
    α < centralBinomialPValue n 0 0 := by
  rw [lt_centralBinomialPValue_iff (Nat.zero_le n) 0 h₀ h₁]
  refine ⟨Or.inl rfl, ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | h
  · exact Or.inl rfl
  exact Or.inr (clopperPearsonUpper_mem_Ioo h h₀ (by linarith)).1
