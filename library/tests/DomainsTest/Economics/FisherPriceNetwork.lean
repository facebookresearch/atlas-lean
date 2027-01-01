/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.FisherPriceNetwork
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Ties and an unwanted good in a Fisher price network

One buyer has enough money to buy all three goods. The first two tie for best utility per
unit of money despite their different prices. The third has no buyer who values it.
-/

namespace DomainsTest.Economics.FisherPriceNetwork

open MathlibExt.Economics.PriceNetwork Finset
open scoped ENNReal

/-- Utility rates `(1, 2, 0)` and prices `(1, 2, 1)` give the ratios `(1, 1, 0)`. -/
private noncomputable def market : Data (Fin 1) (Fin 3) where
  budget _ := 4
  utility _ := ![1, 2, 0]
  price := ![1, 2, 1]
  budget_pos _ := by norm_num
  utility_nonneg _ j := by fin_cases j <;> norm_num
  exists_valued_good _ := ⟨0, by norm_num⟩
  price_pos j := by fin_cases j <;> norm_num

/-- Both maximizers have infinite capacity. Putting the first on the source side without
its buyer gives an infinite cut. -/
example : capacity market (.good 0) (.buyer 0) = ⊤ ∧
    capacity market (.good 1) (.buyer 0) = ⊤ ∧ cut market {0} ∅ = ⊤ := by
  have e₀ : Edge market 0 0 := by
    rw [edge_iff]
    intro k
    fin_cases k <;> norm_num [market]
  have e₁ : Edge market 1 0 := by
    rw [edge_iff]
    intro k
    fin_cases k <;> norm_num [market]
  have hn : ¬neighbors market {0} ⊆ ∅ := by
    exact Finset.not_subset.mpr ⟨0, by simp [neighbors, e₀], notMem_empty 0⟩
  simp [capacity, e₀, e₁, cut_eq, hn]

/-- With all goods and buyers on the source side, only the budget arc crosses the cut. -/
example : cut market univ univ = ENNReal.ofReal 4 := by
  rw [cut_eq, ite_eq_left (subset_univ _)]
  simp [goodsMoney, buyerMoney, market]

/-- Adding the unwanted good to the source side lowers the capacity from four to three,
so the Invariant fails even though the buyer's budget equals the total price. -/
example : ¬invariant market := by
  have hn (i : Fin 1) : ¬Edge market 2 i := by
    intro h
    have := (edge_iff market 2 i).mp h 0
    norm_num [market] at this
  have hS : neighbors market {2} ⊆ ∅ := by simp [neighbors, hn]
  intro h
  have hc := h {2} ∅
  rw [cut_empty, cut_eq, ite_eq_left hS] at hc
  have hs : (univ \ {2} : Finset (Fin 3)) = {0, 1} := by decide
  norm_num [goodsMoney, buyerMoney, hs, Fin.sum_univ_three, market,
    ENNReal.ofReal_le_ofReal_iff] at hc

end DomainsTest.Economics.FisherPriceNetwork
