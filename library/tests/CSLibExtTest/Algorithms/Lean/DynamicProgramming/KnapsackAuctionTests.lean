/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.KnapsackAuction
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Powerset

/-!
# Exact knapsack auction regressions

The allocation and payment examples use the verified solver's `Auction.winners`. Other examples
check the priority relation, the solver's reported value and cost, and the capacity's bit length.
The main market has capacity `5` and (weight, bid) pairs `(2, 3)`, `(3, 5)`, `(5, 7)`. The solver
selects the first two bidders for welfare `8`. The tests use `Nat.find_eq_iff` to pin the critical
bids against the solver itself. Bidder `0` at bid `2` and bidder `1` at bid `4` each win a tie
with bidder `2`; bidder `2` at bid `8` loses a tie with the pair.
-/

open Cslib.Algorithms.Lean.TimeM.Knapsack Cslib.Algorithms.Lean.TimeM.Knapsack.Auction

namespace KnapsackAuctionTests

/-- Public weights of the main market. -/
abbrev w₀ : Fin 3 → ℕ := ![2, 3, 5]

/-- Bids of the main market. -/
abbrev b₀ : Fin 3 → ℕ := ![3, 5, 7]

/-! ### The main market -/

example : (solve (market w₀ b₀) 5).ret.value = 8 := by decide
example : winners w₀ b₀ 5 = {0, 1} := by decide
example : ∑ i ∈ winners w₀ b₀ 5, b₀ i = 8 := by decide
example : ∑ i ∈ winners w₀ b₀ 5, w₀ i = 5 := by decide

/-- Exact cost `n (W + 1) + n = 3 * 6 + 3`. -/
example : (solve (market w₀ b₀) 5).time = 21 := by
  rw [solve_time, length_market]

/-! ### Critical bids and payments computed from the solver -/

/-- Bidder `0` wins at the tie `2 + 5 = 7`, loses at `1`. -/
theorem critical_zero : critical w₀ b₀ 5 0 = 2 := by
  unfold critical
  simp only [show w₀ 0 ≤ 5 by decide, dite_true]
  rw [Nat.find_eq_iff]
  decide

/-- Bidder `1` wins at the tie `3 + 4 = 7`, loses at `3`. -/
theorem critical_one : critical w₀ b₀ 5 1 = 4 := by
  unfold critical
  simp only [show w₀ 1 ≤ 5 by decide, dite_true]
  rw [Nat.find_eq_iff]
  decide

/-- Bidder `2` loses the tie `8 = 3 + 5`: the solver excludes the later item on equality. -/
theorem critical_two : critical w₀ b₀ 5 2 = 9 := by
  unfold critical
  simp only [show w₀ 2 ≤ 5 by decide, dite_true]
  rw [Nat.find_eq_iff]
  decide

example : winners w₀ (Function.update b₀ 2 8) 5 = {0, 1} := by decide
example : winners w₀ (Function.update b₀ 2 9) 5 = {2} := by decide
example : winners w₀ (Function.update b₀ 0 2) 5 = {0, 1} := by decide
example : winners w₀ (Function.update b₀ 0 1) 5 = {2} := by decide

/-- Payments `2, 4, 0`; revenue `6`, welfare `8`, bidder utilities `1, 1, 0`. -/
example : payment w₀ b₀ 5 0 = 2 ∧ payment w₀ b₀ 5 1 = 4 ∧ payment w₀ b₀ 5 2 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> unfold payment
  · rw [ite_eq_left (by decide), critical_zero]
  · rw [ite_eq_left (by decide), critical_one]
  · rw [ite_eq_right (by decide)]

/-- Truthful utility of bidder `0` (value `3`, price `2`) is `1`. -/
example : utility 3 w₀ (Function.update b₀ 0 3) 5 0 = 1 := by
  unfold utility payment
  rw [critical_update, critical_zero, ite_eq_left (by decide), ite_eq_left (by decide)]
  rfl

/-- A misreport: bidder `2` with value `7` overbids `9`, wins, pays `9`, and loses `2`; truthful
bidding gives `0`. -/
example : utility 7 w₀ (Function.update b₀ 2 9) 5 2 = -2 ∧
    utility 7 w₀ (Function.update b₀ 2 7) 5 2 = 0 := by
  unfold utility payment
  rw [critical_update, critical_update, critical_two, ite_eq_left (by decide),
    ite_eq_left (by decide), ite_eq_right (by decide)]
  exact ⟨rfl, rfl⟩

example (v r : ℕ) :
    utility v w₀ (Function.update b₀ 2 r) 5 2 ≤ utility v w₀ (Function.update b₀ 2 v) 5 2 :=
  truthful w₀ b₀ 5 2 v r

/-! ### The fixed tie priority -/

/-- At bid `8`, `{0, 1}` and `{2}` are both optimal with value `8`. The largest index where they
differ is `2`, which `{0, 1}` excludes, so the program returns `{0, 1}`. -/
example : ∑ i ∈ ({2} : Finset (Fin 3)), Function.update b₀ 2 8 i =
    ∑ i ∈ winners w₀ (Function.update b₀ 2 8) 5, Function.update b₀ 2 8 i := by decide
example : LaterExcludedFirst (winners w₀ (Function.update b₀ 2 8) 5) {2} :=
  winners_laterExcludedFirst _ _ _ _ (by decide) (by decide)
example : ¬ LaterExcludedFirst ({2} : Finset (Fin 3)) {0, 1} := by
  unfold LaterExcludedFirst; decide

/-- Under strict inclusion, `{0}` and `{1}` each have a later witness, but the two witnesses
`{0,2}` and `{1,2}` are incomparable: there is no greatest differing index. -/
example :
    let S : Finset (Finset (Fin 3)) := {{0}, {1}}
    let T : Finset (Finset (Fin 3)) := {{0, 2}, {1, 2}}
    let D := (S \ T) ∪ (T \ S)
    LaterExcludedFirst S T ∧ ¬ ∃ j ∈ D, ∀ k ∈ D, k ⊆ j := by
  dsimp only
  unfold LaterExcludedFirst
  decide

/-- Two identical bidders competing for one slot: the earlier index wins. -/
example : winners ![1, 1] ![4, 4] 1 = {0} := by decide

/-- Independent check by enumerating all eight bidder sets: `{0, 1}` is feasible, optimal, and
first in the priority among the optimal sets at bid `8`, so by `eq_winners_iff` it is the
solver's output. -/
example : ({0, 1} : Finset (Fin 3)) = winners w₀ (Function.update b₀ 2 8) 5 := by
  rw [eq_winners_iff]
  refine ⟨by decide, by decide, ?_⟩
  unfold LaterExcludedFirst
  decide

/-! ### Zero capacity and zero weights -/

/-- With capacity zero only zero-weight bidders can win. -/
example : winners ![0, 1] ![5, 3] 0 = {0} := by decide

/-- A zero-weight bidder with bid zero is excluded by the tie rule; it wins from bid `1`. -/
example : winners ![0, 2] ![0, 4] 2 = {1} := by decide
example : critical ![0, 2] ![0, 4] 2 0 = 1 := by
  unfold critical
  simp only [show (![0, 2] : Fin 2 → ℕ) 0 ≤ 2 by decide, dite_true]
  rw [Nat.find_eq_iff]
  decide

/-- A bidder heavier than the capacity never wins and its critical bid is `0` by convention. -/
example : critical ![6, 1] ![100, 1] 5 0 = 0 := by decide
example (r : ℕ) : 0 ∉ winners ![6, 1] (Function.update ![100, 1] 0 r) 5 :=
  not_mem_winners_of_lt (by decide)

/-- All bids zero: nothing is selected, since every inclusion ties with exclusion. -/
example : winners w₀ ![0, 0, 0] 5 = ∅ := by decide

/-! ### Pseudo-polynomial cost -/

/-- Doubling the capacity adds one bit to its encoding and `n W` table cells. -/
example : Nat.log2 10 = Nat.log2 5 + 1 := by decide
example : (solve (market w₀ b₀) 10).time = (solve (market w₀ b₀) 5).time + 3 * 5 := by
  rw [solve_time, solve_time, length_market]

example (c d : ℕ) : ∃ W, c * (W.log2 + 1) ^ d < (solve (market w₀ b₀) W).time :=
  solve_time_not_polynomial _ (by decide) c d

end KnapsackAuctionTests
