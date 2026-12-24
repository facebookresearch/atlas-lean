/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.UniformKPlusOnePrice

/-!
# Tests for the uniform (k+1)-st price auction
-/

open Finset MathlibExt.GameTheory.MechanismDesign.UniformPrice

-- Two units, bids `10, 8, 1`: bidders `0` and `1` win, bidder `2` loses.
example : Wins 2 (![10, 8, 1] : Fin 3 → ℤ) 0 ∧ Wins 2 (![10, 8, 1] : Fin 3 → ℤ) 1 ∧
    ¬ Wins 2 (![10, 8, 1] : Fin 3 → ℤ) 2 := by decide

-- Both winners pay the third-highest bid `1`, the `(k+1)`-st highest, not their next-lower bid.
example : price 2 (![10, 8, 1] : Fin 3 → ℤ) 0 = 1 ∧ price 2 (![10, 8, 1] : Fin 3 → ℤ) 1 = 1 ∧
    price 2 (![10, 8, 1] : Fin 3 → ℤ) 2 = 0 := by decide

-- Ties are broken toward the lower index: with three equal bids and one unit, bidder `0` wins and
-- pays the common bid.
example : Wins 1 (![5, 5, 5] : Fin 3 → ℤ) 0 ∧ ¬ Wins 1 (![5, 5, 5] : Fin 3 → ℤ) 1 ∧
    price 1 (![5, 5, 5] : Fin 3 → ℤ) 0 = 5 := by decide

-- Vickrey: one unit, bids `3, 7, 5`: bidder `1` wins and pays the second-highest bid `5`.
example : Wins 1 (![3, 7, 5] : Fin 3 → ℤ) 1 ∧ price 1 (![3, 7, 5] : Fin 3 → ℤ) 1 = 5 := by decide

-- Fewer competitors than units: with three units and two bidders, everyone wins at price `0`,
-- even with a negative bid.
example : Wins 3 (![4, -2] : Fin 2 → ℤ) 1 ∧ price 3 (![4, -2] : Fin 2 → ℤ) 1 = 0 := by decide

-- At most `k` units are awarded.
example : (univ.filter fun i => Wins 2 (![10, 8, 1] : Fin 3 → ℤ) i).card ≤ 2 :=
  card_winners_le 2 _

-- Truthful bidding is optimal: with value `10`, bidding `7` does not beat bidding `10`.
example : utility 2 (10 : ℤ) (Function.update ![10, 8, 1] 0 7) 0 ≤
    utility 2 10 (Function.update ![10, 8, 1] 0 10) 0 :=
  truthful (by norm_num) _ _ _ _

-- The two utilities are both `10 − 1 = 9`: the uniform price does not move with the own bid.
example : utility 2 (10 : ℤ) (Function.update ![10, 8, 1] 0 7) 0 = 9 := by decide

-- Underbidding below the critical bid loses: bidder `1` with value `8` bidding `0` gets `0`, while
-- truthful bidding yields `8 − 1 = 7`.
example : utility 2 (8 : ℤ) (Function.update ![10, 8, 1] 1 0) 1 = 0 ∧
    utility 2 (8 : ℤ) (Function.update ![10, 8, 1] 1 8) 1 = 7 := by decide

-- The discriminatory next-lower price: bidder `0` pays `8` truthfully but `1` after bidding `7`.
example : discPrice (![10, 8, 1] : Fin 3 → ℤ) 0 = 8 ∧
    discPrice (Function.update (![10, 8, 1] : Fin 3 → ℤ) 0 7) 0 = 1 := by decide

-- The theorems apply to real bids.
example (b : Fin 4 → ℝ) (i : Fin 4) (v x : ℝ) :
    utility 2 v (Function.update b i x) i ≤ utility 2 v (Function.update b i v) i :=
  truthful (by norm_num) b i v x

-- Overbidding into a losing win: bidder `2` with value `1` gets `0` truthfully, but bidding `9`
-- displaces bidder `1` and wins at price `8`, for utility `1 − 8 = −7`.
example : utility 2 (1 : ℤ) (Function.update ![10, 8, 1] 2 1) 2 = 0 ∧
    utility 2 (1 : ℤ) (Function.update ![10, 8, 1] 2 9) 2 = -7 := by decide
