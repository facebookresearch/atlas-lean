/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.KellyBettingMarket
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Tests for a market of Kelly bettors

Two traders of wealth $1$ each, with beliefs $0.9$ and $0.5$ in every round:

* the market clears at the price $0.7$;
* after the event, the wealths are $9/7$ and $5/7$, the shares $9/14$ and $5/14$, and the next
  price is $53/70$;
* for every sequence of outcomes and every number of rounds, the log loss of the prices is at most
  that of the first trader plus $\log 2$.

The second example assumes that the event happens in the first round; every other hypothesis
is proved. -/

namespace MathlibExtTest.InformationTheory.KellyBettingMarket

open _root_.InformationTheory.KellyBettingMarket Finset Real

-- Two traders of wealth `1`.
private noncomputable def w₀ : Fin 2 → ℝ := fun _ => 1

-- The beliefs `0.9` and `0.5` in every round.
private noncomputable def beliefs : ℕ → Fin 2 → ℝ := fun _ i => if i = 0 then 9 / 10 else 1 / 2

/-- The traders clear the market at the price $0.7$. -/
example : price w₀ (beliefs 0) = 7 / 10 := by
  simp [price, w₀, beliefs, Fin.sum_univ_two]
  norm_num

/-- After the event, the wealths are $9/7$ and $5/7$, and the next price is $53/70$. -/
example (y : ℕ → Bool) (hy : y 0 = true) :
    wealth w₀ beliefs y 1 0 = 9 / 7 ∧ wealth w₀ beliefs y 1 1 = 5 / 7 ∧
      price (wealth w₀ beliefs y 1) (beliefs 1) = 53 / 70 := by
  have hp : price w₀ (beliefs 0) = 7 / 10 := by
    simp [price, w₀, beliefs, Fin.sum_univ_two]
    norm_num
  have h0 : wealth w₀ beliefs y 1 0 = 9 / 7 := by
    simp only [wealth, hy, ite_true, hp]
    simp [w₀, beliefs]
    norm_num
  have h1 : wealth w₀ beliefs y 1 1 = 5 / 7 := by
    simp only [wealth, hy, ite_true, hp]
    simp [w₀, beliefs]
    norm_num
  refine ⟨h0, h1, ?_⟩
  simp only [price, Fin.sum_univ_two, h0, h1]
  simp [beliefs]
  norm_num

/-- For every sequence of outcomes and every number of rounds, the log loss of the prices is at
most that of the first trader plus $\log 2$. -/
example (y : ℕ → Bool) (T : ℕ) :
    ∑ t ∈ range T, -log (if y t then price (wealth w₀ beliefs y t) (beliefs t)
        else 1 - price (wealth w₀ beliefs y t) (beliefs t)) ≤
      ∑ t ∈ range T, -log (if y t then beliefs t 0 else 1 - beliefs t 0) + log 2 := by
  have h := logLoss_le w₀ (fun _ => one_pos) beliefs
    (fun t i => by simp only [beliefs]; split_ifs <;> norm_num)
    (fun t i => by simp only [beliefs]; split_ifs <;> norm_num) y T 0
  have e : (∑ j, w₀ j) / w₀ 0 = 2 := by simp [w₀]
  rwa [e] at h

end MathlibExtTest.InformationTheory.KellyBettingMarket
