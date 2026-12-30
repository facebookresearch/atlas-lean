/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.ProportionalResponse
import Mathlib.Tactic.NormNum

/-! # Tests for proportional response dynamics and Shmyrev's objective -/

namespace DomainsTest.Economics.ProportionalResponse

open MathlibExt.Economics Domains.Economics.ProportionalResponse

-- One buyer with budget `1` and two goods with utility rates `1` and `2`.
private noncomputable def market : LinearFisherMarket (Fin 1) (Fin 2) where
  budget _ := 1
  utility _ j := if j = 0 then 1 else 2
  budget_pos _ := one_pos
  utility_nonneg _ j := by split_ifs <;> norm_num
  exists_valued_good _ := ⟨0, by simp⟩
  exists_valuing_buyer _ := ⟨0, by split_ifs <;> norm_num⟩

-- The even split of the budget.
private noncomputable def evenBids : Fin 1 → Fin 2 → ℝ := fun _ _ => 1 / 2

-- The even split is a feasible bid matrix, and each good's price is `1/2`.
example : evenBids ∈ bidSet market ∧ ∀ j, bidPrice evenBids j = 1 / 2 := by
  refine ⟨⟨fun _ _ => by norm_num [evenBids], fun _ => ?_⟩, fun _ => ?_⟩
  · simp [evenBids, market]
  · simp [bidPrice, evenBids]

-- One round of the dynamics from the even split: the buyer receives one unit of each good, worth
-- `1 + 2 = 3`, and rebids `1/3` and `2/3`.
example : proportionalResponse market evenBids 1 0 0 = 1 / 3 ∧
    proportionalResponse market evenBids 1 0 1 = 2 / 3 := by
  constructor <;>
    norm_num [proportionalResponse, bidPrice, evenBids, market, Fin.sum_univ_two]

-- The divergence of a bid matrix from itself is zero.
example (b : Fin 1 → Fin 2 → ℝ) : bidDivergence b b = 0 := by
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  by_cases h : b i j = 0 <;> simp [h]

-- The linearization of Shmyrev's objective at a bid matrix, evaluated there, is the objective.
example (b : Fin 1 → Fin 2 → ℝ) : shmyrevLinearization market b b = shmyrevObjective market b := by
  simp [shmyrevLinearization]

-- With one good worth `1` and the whole budget `1` bid on it, Shmyrev's objective is `0`.
example : shmyrevObjective
    { budget := fun _ => 1, utility := fun _ _ => 1, budget_pos := fun _ => one_pos,
      utility_nonneg := fun _ _ => zero_le_one, exists_valued_good := fun _ => ⟨0, one_pos⟩,
      exists_valuing_buyer := fun _ => ⟨0, one_pos⟩ : LinearFisherMarket (Fin 1) (Fin 1) }
    (fun _ _ => 1) = 0 := by
  simp [shmyrevObjective, bidPrice]

end DomainsTest.Economics.ProportionalResponse
