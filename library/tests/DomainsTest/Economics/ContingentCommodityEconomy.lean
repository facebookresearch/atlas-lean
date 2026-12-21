/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.ContingentCommodityEconomy

/-!
# Tests for date-event contingent-commodity exchange economies

A two-consumer economy with one good, a date-0 node and two states, in which every consumer owns
one unit of every contingent commodity, satisfies every side condition; its contingent commodity
space has dimension $1 \cdot (2 + 1) = 3$, while a one-period economy with two goods and three
states has dimension $2 \cdot 3 = 6$.
-/

namespace MathlibExt.Economics

/- Every consumer owns one unit of every contingent commodity and values the date-0 good. -/
example : ContingentCommodityEconomy (Fin 2) (Fin 2) 1 true where
  endowment _ _ := 1
  utility _ x := x (0, none)
  nonempty_consumers := inferInstance
  finite_states := inferInstance
  nonempty_states := inferInstance
  one_le_goods := le_rfl
  endowment_nonneg _ _ := zero_le_one
  aggregate_endowment_pos _ := by simp

/- With a date-0 good, one good and two states give three contingent commodities. -/
example : Module.finrank ℝ (Fin 1 × cond true (Option (Fin 2)) (Fin 2) → ℝ) = 3 := by
  rw [finrank_contingentCommodities]
  simp

/- A one-period economy with two goods and three states has six contingent commodities. -/
example : Module.finrank ℝ (Fin 2 × cond false (Option (Fin 3)) (Fin 3) → ℝ) = 6 := by
  rw [finrank_contingentCommodities]
  simp

end MathlibExt.Economics
