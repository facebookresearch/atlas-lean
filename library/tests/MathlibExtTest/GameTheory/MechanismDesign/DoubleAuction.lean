/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.DoubleAuction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the split-the-difference double auction with uniform cost and value

* A seller with cost $1/2$ asks $7/12$, and the ask $1/2$ gives it no larger expected payoff against
  the linear bid.
* A buyer with value $1$ bids $3/4$, and the bid $1$ gives it no larger expected payoff against the
  linear ask.
* A seller with cost $1/2$ and a buyer with value $7/10$ do not trade, although the value exceeds
  the cost; a seller with cost $0$ and a buyer with value $1$ trade.
* A seller with cost $1$ trades with no buyer whose value is at most $1$.
* The probability of trade is $9/32$, and the expected gains $9/64$ are $27/32$ of $1/6$.

The example on the seller with cost $1$ assumes a value $v \le 1$; every other hypothesis is
proved.
-/

namespace MathlibExtTest.GameTheory.MechanismDesign.DoubleAuction

open MathlibExt.GameTheory.MechanismDesign.DoubleAuction

/-- A seller with cost $1/2$ asks $7/12$, and the ask $1/2$ does not give it more. -/
example :
    ask (1 / 2) = 7 / 12 ∧
      sellerPayoff bid (1 / 2) (1 / 2) ≤ sellerPayoff bid (1 / 2) (7 / 12) := by
  have h : ask (1 / 2) = 7 / 12 := by unfold ask; norm_num
  refine ⟨h, ?_⟩
  rw [← h]
  exact sellerPayoff_le_ask (by norm_num) _

/-- A buyer with value $1$ bids $3/4$, and the bid $1$ does not give it more. -/
example : bid 1 = 3 / 4 ∧ buyerPayoff ask 1 1 ≤ buyerPayoff ask 1 (3 / 4) := by
  have h : bid 1 = 3 / 4 := by unfold bid; norm_num
  refine ⟨h, ?_⟩
  rw [← h]
  exact buyerPayoff_le_bid le_rfl _

/-- A seller with cost $1/2$ and a buyer with value $7/10$ do not trade, while a seller with cost
$0$ and a buyer with value $1$ trade. -/
example : ¬ ask (1 / 2) ≤ bid (7 / 10) ∧ ask 0 ≤ bid 1 := by
  rw [ask_le_bid_iff, ask_le_bid_iff]
  norm_num

/-- A seller with cost $1$ trades with no buyer of value at most $1$. -/
example (v : ℝ) (hv : v ≤ 1) : ¬ ask 1 ≤ bid v := by
  rw [ask_le_bid_iff]
  linarith

/-- The probability of trade is $9/32$, and the expected gains $9/64$ are $27/32$ of $1/6$. -/
example :
    (∫ s in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, if ask s ≤ bid v then (1 : ℝ) else 0) = 9 / 32 ∧
    (27 / 32 : ℝ) * (1 / 6) = 9 / 64 :=
  ⟨trade_and_gains.1, by norm_num⟩

end MathlibExtTest.GameTheory.MechanismDesign.DoubleAuction
