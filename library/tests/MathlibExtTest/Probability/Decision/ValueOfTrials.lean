/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Decision.ValueOfTrials
import Mathlib.Tactic.NormNum

/-!
# Tests for the value of trials before a choice

* The value is nonnegative. Zero trials are worth nothing for $a, b \ge 1$.
* Two blue balls and one white ball, one trial, known treatment worth $3/5$: the value is $1/30$.
* One blue and one white ball, three trials: worth nothing at $v = 4/5 = (1 + 3)/(1 + 1 + 3)$,
  worth $1/80$ at $v = 3/4$.
* The condition needs a blue ball at the start: from no blue and one white ball, three trials are
  worth nothing at $v = 1/2$, although $1/2 < 3/4$ and $1/2 > 0$.
* With one blue and one white ball and $v = 3/4$, the value is not concave in the number of
  trials: $0 + 1/80 > 2 \cdot 0$.
-/

namespace MathlibExtTest.Probability.Decision.ValueOfTrials

open Finset ProbabilityTheory MathlibExt.Probability.Decision.ValueOfInformation
  MathlibExt.Probability.Decision.ValueOfTrials

/-- The value of trials is nonnegative. -/
example (a b m : ℕ) (v : ℝ) : 0 ≤ trialValue a b m v := evii_nonneg

/-- With at least one ball of each colour at the start, zero trials are worth nothing. -/
example {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (v : ℝ) : trialValue a b 0 v = 0 := by
  rw [trialValue_eq_zero_iff ha hb]
  simpa using le_total ((a : ℝ) / (a + b)) v

/-- Two blue balls and one white ball, one trial, known treatment worth $3/5$: the value is
$1/30$. -/
example : trialValue 2 1 1 (3 / 5) = 1 / 30 := by
  rw [trialValue_eq (by norm_num)]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, polyaUrnReal_succ,
    polyaUrnReal_zero]
  norm_num [max_def]

/-- One blue and one white ball, three trials, known treatment worth $4/5$: the trials are worth
nothing. -/
example : trialValue 1 1 3 (4 / 5) = 0 :=
  (trialValue_eq_zero_iff le_rfl le_rfl 3 _).2 (Or.inl (by norm_num))

/-- From no blue and one white ball, three trials are worth nothing at $v = 1/2$, although neither
condition of the theorem with a blue ball at the start holds. -/
example : trialValue 0 1 3 (1 / 2) = 0 ∧
    ¬ ((0 + 3) / (0 + 1 + 3 : ℝ) ≤ 1 / 2 ∨ (1 / 2 : ℝ) ≤ 0 / (0 + 1 + 3 : ℝ)) := by
  refine ⟨?_, by norm_num⟩
  rw [trialValue_eq (by norm_num)]
  simp only [Nat.zero_add, polyaUrnReal_zero_left le_rfl]
  simp

/-- With one blue and one white ball and $v = 3/4$, the value is not concave in the number of
trials. -/
example : 2 * trialValue 1 1 2 (3 / 4) < trialValue 1 1 1 (3 / 4) + trialValue 1 1 3 (3 / 4) := by
  obtain ⟨h1, h2, h3, -, -⟩ := trialValue_three_quarters
  rw [h1, h2, h3]
  norm_num

end MathlibExtTest.Probability.Decision.ValueOfTrials
