/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.IndustrialOrganization.MarkupChain
import Mathlib.Tactic

/-! Examples for a chain of firms with zero costs selling to consumers who buy $\max(0, 1 - p)$ at
price $p$, each firm setting its price knowing the price it pays.

* Three firms, so $n \ge 1$ holds: in every subgame-perfect equilibrium the prices are $1/2$,
  $3/4$ and $7/8$, the consumers buy $1/8$, the firms earn $1/16$, $1/32$ and $1/64$, the chain
  earns $7/64$, firm $0$ takes $4/7$ of it and the consumer surplus is $1/128$.
* Two firms in subgame-perfect equilibrium: the chain earns $3/16$, less than the $1/4$ of the
  integrated monopoly.
* Two firms, firm $1$ following the halving strategy: firm $0$ earns $1/9$ with the price $1/3$,
  less than the $1/8$ of the price $1/2$.
* Three prices set by the halving strategy from the input price $1$: nothing is sold. -/

namespace DomainsTest.Economics.MarkupChain

open Finset MathlibExt.Economics.MarkupChain

/-- Three firms in a subgame-perfect equilibrium: prices $1/2$, $3/4$, $7/8$, quantity $1/8$,
profits $1/16$, $1/32$, $1/64$, total $7/64$, share $4/7$ of firm $0$, consumer surplus $1/128$. -/
example {σ : ℕ → ℝ → ℝ} (hσ : IsSubgamePerfect 3 σ) :
    pathPrice σ 0 = 1 / 2 ∧ pathPrice σ 1 = 3 / 4 ∧ pathPrice σ 2 = 7 / 8 ∧
      demand (pathPrice σ 2) = 1 / 8 ∧
      profit 3 σ 0 = 1 / 16 ∧ profit 3 σ 1 = 1 / 32 ∧ profit 3 σ 2 = 1 / 64 ∧
      ∑ k ∈ range 3, profit 3 σ k = 7 / 64 ∧
      profit 3 σ 0 / ∑ k ∈ range 3, profit 3 σ k = 4 / 7 ∧
      consumerSurplus (pathPrice σ 2) = 1 / 128 := by
  obtain ⟨hp, hq, hpr, htot, hsh, hcs⟩ := outcome_of_isSubgamePerfect (by norm_num) hσ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hp 0 (by norm_num)]; norm_num
  · rw [hp 1 (by norm_num)]; norm_num
  · rw [hp 2 (by norm_num)]; norm_num
  · rw [show (2 : ℕ) = 3 - 1 from rfl, hq]; norm_num
  · rw [hpr 0 (by norm_num)]; norm_num
  · rw [hpr 1 (by norm_num)]; norm_num
  · rw [hpr 2 (by norm_num)]; norm_num
  · rw [htot]; norm_num
  · rw [hsh]; norm_num
  · rw [show (2 : ℕ) = 3 - 1 from rfl, hcs]; norm_num

/-- Two firms in a subgame-perfect equilibrium earn $3/16$, less than the $1/4$ of the integrated
monopoly. -/
example {σ : ℕ → ℝ → ℝ} (hσ : IsSubgamePerfect 2 σ) :
    ∑ k ∈ range 2, profit 2 σ k = 3 / 16 ∧ ∑ k ∈ range 2, profit 2 σ k <
      MathlibExt.Economics.LinearMonopoly.profit integrated
        (MathlibExt.Economics.LinearMonopoly.monopolyQuantity integrated) := by
  obtain ⟨-, h4, -, h2⟩ := integrated_better hσ
  refine ⟨?_, h4 ▸ (h2 le_rfl).1⟩
  rw [(outcome_of_isSubgamePerfect (by norm_num) hσ).2.2.2.1]
  norm_num

/-- When firm $1$ follows the halving strategy, firm $0$ earns $1/9$ with the price $1/3$, less than
the $1/8$ of the price $1/2$. -/
example : (1 / 3 - 0) * demand (finalPrice halfway 1 1 (1 / 3)) = 1 / 9 ∧
    (1 / 2 - 0) * demand (finalPrice halfway 1 1 (1 / 2)) = 1 / 8 := by
  norm_num [finalPrice, halfway, demand]

/-- Three prices set by the halving strategy from the input price $1$ sell nothing. -/
example : demand (finalPrice halfway 0 3 1) = 0 :=
  demand_finalPrice_of_one_le ((isSubgamePerfect_iff 3 halfway).1
    (isSubgamePerfect_halfway 3)).1 0 3 le_rfl

end DomainsTest.Economics.MarkupChain
