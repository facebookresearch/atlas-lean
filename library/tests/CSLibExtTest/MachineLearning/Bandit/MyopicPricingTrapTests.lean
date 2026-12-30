/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Bandit.MyopicPricingTrap
import Mathlib.Tactic

/-!
# Tests for the trap of a greedy seller

* The demands $1 - p$ and $1/2 - p/4$: they cross at $2/3$, their best prices are $1/2$ and $1$, and
  exactly one weight strictly between $0$ and $1$ has the greedy price $2/3$.
* In the example, $10$ rounds give the mean revenue $20/9$.
* The loss per round at the price $2/3$ under the demand $1 - p$ is $1/36$.
* The demands $1 - p$ and $3/4 - p/2$: they cross at $1/2$, the best price of the first, and no
  weight strictly between $0$ and $1$ has the greedy price $1/2$.
* The demands $1 - p$ and $1 - 2p$: they cross at $0$, below both best prices, and no weight
  strictly between $0$ and $1$ has the greedy price $0$.

Every hypothesis is proved.
-/

open Cslib.MachineLearning.Bandit.MyopicPricing

namespace CSLibExtTest.MachineLearning.Bandit.MyopicPricingTrap

-- The demands `1 - p` and `1/2 - p/4`: exactly one weight in `(0, 1)` has the greedy price `2/3`.
example : ∃! q, q ∈ Set.Ioo (0 : ℝ) 1 ∧
    (q * 1 + (1 - q) * (1 / 2)) / (2 * (q * 1 + (1 - q) * (1 / 4))) =
      (1 - 1 / 2) / (1 - 1 / 4) := by
  have h := (myopic_linear (a₁ := 1) (b₁ := 1) (a₂ := 1 / 2) (b₂ := 1 / 4) (Or.inl one_ne_zero)
    one_pos (by norm_num) (by norm_num)).2.2.2.1
  exact h.2 (by norm_num)

-- In the example, ten rounds give the mean revenue `20/9`.
example :
    let d : Bool → ℝ → ℝ := fun θ p => if θ then 1 - p else 1 / 2 - p / 4
    let ρ : (Bool → ℝ) → ℝ := fun π => (π true + π false / 2) / (2 * (π true + π false / 4))
    let π₀ : Bool → ℝ := fun θ => if θ then 1 / 3 else 2 / 3
    let P := fun (h : Fin 10 → Bool) (t : Fin 10) =>
      ρ (belief d ρ π₀ (List.ofFn fun j : Fin t => h (Fin.castLE t.isLt.le j)))
    ∑ h : Fin 10 → Bool, (∏ t, if h t then d true (P h t) else 1 - d true (P h t)) *
      ∑ t, (if h t then P h t else 0) = 20 / 9 := by
  have := ((trap_example 10).2.2.2.1 true)
  simp only at this ⊢
  rw [this]
  norm_num

-- The loss per round at the price `2/3` under the demand `1 - p`.
example : (1 : ℝ) ^ 2 / (4 * 1) - 2 / 3 * (1 - 1 * (2 / 3)) = 1 / 36 := by
  have := (myopic_linear (a₁ := 1) (b₁ := 1) (a₂ := 1 / 2) (b₂ := 1 / 4) (Or.inl one_ne_zero)
    one_pos (by norm_num) (by norm_num)).2.2.2.2 1 1 one_pos (2 / 3)
  rw [this]
  norm_num

-- The demands `1 - p` and `3/4 - p/2` cross at the best price `1/2` of the first: no weight in `(0,
-- 1)` has it as greedy price.
example : ¬ ∃ q, q ∈ Set.Ioo (0 : ℝ) 1 ∧
    (q * 1 + (1 - q) * (3 / 4)) / (2 * (q * 1 + (1 - q) * (1 / 2))) =
      (1 - 3 / 4) / (1 - 1 / 2) := by
  have h := (myopic_linear (a₁ := 1) (b₁ := 1) (a₂ := 3 / 4) (b₂ := 1 / 2) (Or.inl one_ne_zero)
    one_pos (by norm_num) (by norm_num)).2.2.1
  intro hex
  have := h.1 hex
  norm_num at this

-- The demands `1 - p` and `1 - 2p` cross at `0`, below both best prices: no weight in `(0, 1)` has
-- it as greedy price.
example : ¬ ∃ q, q ∈ Set.Ioo (0 : ℝ) 1 ∧
    (q * 1 + (1 - q) * 1) / (2 * (q * 1 + (1 - q) * 2)) = (1 - 1) / (1 - 2) := by
  have h := (myopic_linear (a₁ := 1) (b₁ := 1) (a₂ := 1) (b₂ := 2) (Or.inl one_ne_zero)
    one_pos (by norm_num) (by norm_num)).2.2.1
  intro hex
  have := h.1 hex
  norm_num at this

end CSLibExtTest.MachineLearning.Bandit.MyopicPricingTrap
