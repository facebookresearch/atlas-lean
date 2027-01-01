/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Online.DiscountCard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for buying a discount card online

* With $B = 1$ and $\beta = 1/2$ the break-even rule buys at spending $2$: a season of length $3$
  costs $2 + 1 + 1/2 = 7/2$ against the best cost $5/2$, within the factor $3/2 = 2 - \beta$.
* The ratio $2 - \beta$ of the break-even rule is exact: every smaller factor fails on some season.
* With $\beta = 0$ (continuous ski rental) the rule that never buys has no factor below $2$.

The example with $B = 1$ has no hypothesis; the two others are stated under hypotheses of the lower
bound.
-/

open Cslib.Algorithms.Lean.Online.DiscountCard

namespace CSLibExtTest.Algorithms.Lean.Online.DiscountCard

-- A season of length 3 with B = 1 and β = 1/2.
example :
    cost 1 (1 / 2) (ENNReal.ofReal (1 / (1 - 1 / 2))) 3 = 7 / 2 ∧ opt 1 (1 / 2) 3 = 5 / 2 := by
  constructor
  · norm_num [cost, ENNReal.toReal_ofReal]
  · norm_num [opt]

example : cost 1 (1 / 2) (ENNReal.ofReal (1 / (1 - 1 / 2))) 3 ≤ (2 - 1 / 2) * opt 1 (1 / 2) 3 :=
  cost_le_mul_opt (by norm_num) (by norm_num) (by norm_num) (by norm_num)

-- The ratio of the break-even rule is exact.
example {B β c : ℝ} (hB : 0 < B) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hc : c < 2 - β) :
    ∃ x, 0 < x ∧ c * opt B β x < cost B β (ENNReal.ofReal (B / (1 - β))) x :=
  exists_mul_opt_lt_cost hB hβ0 hβ1 _ hc

-- Never buying, when the card makes the fare free.
example {B c : ℝ} (hB : 0 < B) (hc : c < 2) : ∃ x, 0 < x ∧ c * opt B 0 x < cost B 0 ⊤ x :=
  exists_mul_opt_lt_cost hB le_rfl one_pos ⊤ (by linarith)

end CSLibExtTest.Algorithms.Lean.Online.DiscountCard
