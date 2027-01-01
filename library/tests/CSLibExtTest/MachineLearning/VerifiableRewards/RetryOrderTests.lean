/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.VerifiableRewards.RetryOrder
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-!
# Tests for the order of retries

Two questions with `p = (1/2, 9/10)` and `w = (2, 1)`, so `p w = (1, 9/10)`: the greedy order tries
the hard question first.

* The greedy order has the values `1`, `39/20`, `247/100` with `1`, `2`, `3` attempts; the reverse
  order has `9/10`, `189/100`, `2439/1000`, and the first theorem compares them.
* Both orders solve both questions with probability `9/20` within two attempts and `18/25` within
  three.
* A tie with a question that is always solved, and a negative value with a question that is never
  solved.
-/

open Finset

namespace Cslib.MachineLearning.VerifiableRewards.RetryOrder

-- The two questions.
private noncomputable def p₀ : Fin 2 → ℝ := ![1 / 2, 9 / 10]
private def w₀ : Fin 2 → ℝ := ![2, 1]

-- The greedy order: the first question while it is unsolved.
private def greedy (_ : ℕ) (S : Finset (Fin 2)) : Fin 2 := if 0 ∈ S then 0 else 1

-- The reverse order: the second question while it is unsolved.
private def reverse (_ : ℕ) (S : Finset (Fin 2)) : Fin 2 := if 1 ∈ S then 1 else 0

-- The order that tries the first question first is greedy when `p_1 w_1 ≤ p_0 w_0`.
private theorem greedy_isGreedy {p w : Fin 2 → ℝ} (h : p 1 * w 1 ≤ p 0 * w 0) :
    IsGreedy p w greedy := by
  refine ⟨fun b S ⟨j, hj⟩ ↦ ?_, fun b S _ j hj ↦ ?_⟩
  · by_cases h0 : (0 : Fin 2) ∈ S
    · simp [greedy, h0]
    · fin_cases j
      · exact absurd hj h0
      · simpa [greedy, h0] using hj
  · by_cases h0 : (0 : Fin 2) ∈ S
    · fin_cases j
      · simp [greedy, h0]
      · simpa [greedy, h0] using h
    · fin_cases j
      · exact absurd hj h0
      · simp [greedy, h0]

-- The reverse order is greedy when `p_0 w_0 ≤ p_1 w_1`.
private theorem reverse_isGreedy {p w : Fin 2 → ℝ} (h : p 0 * w 0 ≤ p 1 * w 1) :
    IsGreedy p w reverse := by
  refine ⟨fun b S ⟨j, hj⟩ ↦ ?_, fun b S _ j hj ↦ ?_⟩
  · by_cases h1 : (1 : Fin 2) ∈ S
    · simp [reverse, h1]
    · fin_cases j
      · simpa [reverse, h1] using hj
      · exact absurd hj h1
  · by_cases h1 : (1 : Fin 2) ∈ S
    · fin_cases j
      · simpa [reverse, h1] using h
      · simp [reverse, h1]
    · fin_cases j
      · simp [reverse, h1]
      · exact absurd hj h1

-- The reverse order always tries an unsolved question.
private theorem reverse_valid : IsValid reverse := (reverse_isGreedy (p := 0) (w := 0) le_rfl).1

private theorem greedy_greedy : IsGreedy p₀ w₀ greedy :=
  greedy_isGreedy (by norm_num [p₀, w₀])

-- The sets that occur.
private theorem erase0 : (univ : Finset (Fin 2)).erase 0 = {1} := by decide
private theorem erase1 : (univ : Finset (Fin 2)).erase 1 = {0} := by decide

-- The values of the greedy order with `1`, `2`, `3` attempts.
example : policyValue p₀ w₀ greedy 1 univ = 1 ∧ policyValue p₀ w₀ greedy 2 univ = 39 / 20 ∧
    policyValue p₀ w₀ greedy 3 univ = 247 / 100 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [policyValue, greedy, erase0, p₀, w₀] <;> norm_num

-- The values of the reverse order with `1`, `2`, `3` attempts.
example : policyValue p₀ w₀ reverse 1 univ = 9 / 10 ∧ policyValue p₀ w₀ reverse 2 univ = 189 / 100 ∧
    policyValue p₀ w₀ reverse 3 univ = 2439 / 1000 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [policyValue, reverse, erase1, p₀, w₀] <;> norm_num

-- The first theorem: the reverse order is not better than the greedy order.
example (b : ℕ) : policyValue p₀ w₀ reverse b univ ≤ policyValue p₀ w₀ greedy b univ :=
  (policyValue_le_greedy (fun j ↦ by fin_cases j <;> norm_num [p₀])).1 _ _
    reverse_valid greedy_greedy b univ

-- The second theorem: both orders solve both questions within two attempts with probability
-- `9/20`.
example : solveAllProb p₀ reverse 2 univ = solveAllProb p₀ greedy 2 univ ∧
    solveAllProb p₀ greedy 2 univ = 9 / 20 := by
  refine ⟨solveAllProb_eq p₀ reverse_valid greedy_greedy.1 2 univ, ?_⟩
  simp [solveAllProb, greedy, erase0, p₀, univ_nonempty.ne_empty]
  norm_num

-- With three attempts a question can be tried again: the probability is `18/25` for both orders.
example : solveAllProb p₀ reverse 3 univ = solveAllProb p₀ greedy 3 univ ∧
    solveAllProb p₀ greedy 3 univ = 18 / 25 := by
  refine ⟨solveAllProb_eq p₀ reverse_valid greedy_greedy.1 3 univ, ?_⟩
  simp [solveAllProb, greedy, erase0, p₀, univ_nonempty.ne_empty]
  norm_num

-- A tie, with a question that is always solved: `p = (1/2, 1)` and `w = (2, 1)`. Both orders are
-- greedy and have the same value.
example (b : ℕ) : policyValue ![1 / 2, 1] ![2, 1] greedy b univ =
    policyValue ![1 / 2, 1] ![2, 1] reverse b univ :=
  (policyValue_le_greedy (fun j ↦ by fin_cases j <;> norm_num)).2 _ _
    (greedy_isGreedy (by norm_num)) (reverse_isGreedy (by norm_num)) b univ

-- A negative value and a question that is never solved: `p = (0, 1/2)` and `w = (3, -1)`. The
-- greedy order keeps trying the question that is never solved.
example : policyValue ![0, 1 / 2] ![3, -1] greedy 2 univ = 0 ∧
    policyValue ![0, 1 / 2] ![3, -1] reverse 2 univ = -3 / 4 := by
  refine ⟨?_, ?_⟩
  · simp [policyValue, greedy, erase0]
  · simp [policyValue, reverse, erase1]
    norm_num

example (b : ℕ) : policyValue ![0, 1 / 2] ![3, -1] reverse b univ ≤
    policyValue ![0, 1 / 2] ![3, -1] greedy b univ :=
  (policyValue_le_greedy (fun j ↦ by fin_cases j <;> norm_num)).1 _ _
    reverse_valid (greedy_isGreedy (by norm_num)) b univ

end Cslib.MachineLearning.VerifiableRewards.RetryOrder
