/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.IndustrialOrganization.QualityCompetition
import Mathlib.Tactic

/-! Examples for price and quality competition, with users of type $\theta$ uniform on
$[0, 1]$ who buy one unit of largest positive value $\theta q - p$, and zero marginal costs.

* Qualities $1$ and $4/7$, so $0 < q_L < q_H$ holds: the prices $1/4$ and $1/14$ form a price
  equilibrium, with profits $7/48$ and $1/48$.
* Qualities $1$ and $1/2$: the lower provider earns less than $1/48$.
* Largest quality $1$: the qualities $1$ and $4/7$ form an equilibrium of the quality stage, and
  a quality in $(0, 4/7)$ earns the first provider at most $1/84$ against $4/7$.

The examples have no hypothesis. -/

namespace DomainsTest.Economics.QualityCompetition

open Set MathlibExt.Economics.QualityCompetition

/-- Qualities $1$ and $4/7$: the prices $1/4$ and $1/14$ form a price equilibrium with profits
$7/48$ and $1/48$. -/
example : priceHigh 1 (4 / 7) = 1 / 4 ∧ priceLow 1 (4 / 7) = 1 / 14 ∧
    IsPriceEquilibrium 1 (4 / 7) (1 / 4) (1 / 14) ∧
    profitHigh 1 (4 / 7) (1 / 4) (1 / 14) = 7 / 48 ∧
    profitLow 1 (4 / 7) (1 / 4) (1 / 14) = 1 / 48 := by
  have hH : priceHigh 1 (4 / 7) = 1 / 4 := by norm_num [priceHigh]
  have hL : priceLow 1 (4 / 7) = 1 / 14 := by norm_num [priceLow]
  have h := isPriceEquilibrium_priceHigh_priceLow (qH := 1) (qL := 4 / 7) (by norm_num)
    (by norm_num)
  rw [hH, hL] at h
  refine ⟨hH, hL, h.1, ?_, ?_⟩
  · rw [h.2.1]; norm_num
  · rw [h.2.2]; norm_num

/-- Qualities $1$ and $1/2$: the lower provider earns less than $1/48$. -/
example : lowProfit 1 (1 / 2) < 1 / 48 := by
  have h := lowProfit_le_and_eq_iff (qH := 1) (qL := 1 / 2) (by norm_num) (by norm_num)
  refine lt_of_le_of_ne h.1 fun he => ?_
  have := h.2.1 he
  norm_num at this

/-- Largest quality $1$: the qualities $1$ and $4/7$ form an equilibrium of the quality stage, and a
quality in $(0, 4/7)$ earns the first provider at most $1/84$ against $4/7$. -/
example : (∀ q ∈ Ioc 0 1, qualityProfit q (4 * 1 / 7) ≤ qualityProfit 1 (4 * 1 / 7)) ∧
    (∀ q ∈ Ioc 0 1, qualityProfit q 1 ≤ qualityProfit (4 * 1 / 7) 1) ∧
    ∀ q ∈ Ioo 0 (4 * 1 / 7), qualityProfit q (4 * 1 / 7) ≤ 1 / 84 := by
  obtain ⟨h1, h2, -, -, h3⟩ := quality_equilibrium (Q := 1) one_pos
  exact ⟨h1, h2, h3⟩

end DomainsTest.Economics.QualityCompetition
