/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.TwoItemSecondPrice
import Mathlib.Tactic

/-! # Ties, overbidding, and joint two-coordinate deviations

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 8.9 and Table 1, pp. 167–168 (mechanism and two fixed valuations). The zero-bid tie examples, positive tied price, overbidding equilibrium and deviation below the crossed-bid threshold are proved here. -/

open MathlibExt.GameTheory.TwoItemSecondPrice MathlibExt.GameTheory Function
open scoped NNReal

private def zeroBids (_ _ : Bool) : ℝ≥0 := 0
private def giveFavorite (_ : Bool → Bool → ℝ≥0) (j : Bool) := j
private def giveOther (_ : Bool → Bool → ℝ≥0) (j : Bool) := !j

-- Zero bids can support an efficient allocation for one rule but fail to be Nash for another.
example : (game giveFavorite).IsNash zeroBids ∧ ¬ (game giveOther).IsNash zeroBids := by
  rw [nash_iff, nash_iff]
  norm_num [game, value, bill, winner, zeroBids, giveFavorite, giveOther, Bool.forall_bool]

-- With equal positive bids, winning both items gives value two and charges both second
-- prices. Revenue is transferred to the seller, so the social surplus remains two.
example : let tie := fun (_ : Bool → Bool → ℝ≥0) (_ : Bool) => false
    let b := fun _ _ : Bool => (3 : ℝ≥0)
    bill tie b false = 6 ∧ (game tie).payoff false b = -4 ∧ surplus tie b = 2 := by
  dsimp only; norm_num [bill, surplus, game, value, winner]

-- One bidder can win both items with bids exceeding its bundle value. This is an equilibrium
-- against all nonnegative deviations, and still has the same worst surplus as crossed bids.
private def monopoly (i _ : Bool) : ℝ≥0 := if i then 0 else 3

example (tie : (Bool → Bool → ℝ≥0) → Bool → Bool) :
    (game tie).IsNash monopoly ∧ ¬ conservative monopoly ∧ surplus tie monopoly = 2 := by
  rw [nash_iff, (surplus_allocation tie monopoly).2]
  norm_num [monopoly, conservative, game, value, bill, winner, Bool.forall_bool]

-- With bids 1/2 on the less-valued items, the first bidder can change both coordinates,
-- pay 1/2 for its favorite and earn 3/2 instead of 1. Tied wins of the other item are free.
example (tie : (Bool → Bool → ℝ≥0) → Bool → Bool) :
    let c := fun i j : Bool => if i = j then 0 else (1 / 2 : ℝ≥0)
    let t := fun j : Bool => if j then 0 else (1 : ℝ≥0)
    (game tie).payoff false c = 1 ∧ (game tie).payoff false (update c false t) = 3 / 2 := by
  dsimp only; norm_num [game, value, bill, winner]
