/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.BourgainExplicitExpanderAIMCombinatoricsProblem238

open MathlibExt.Combinatorics.BourgainExplicitExpanderAIMCombinatoricsProblem238Wanted

-- The same exponent works for every sufficiently large prime, even with equal input sets.
example : ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∃ n : ℕ, ∀ p : ℕ, p.Prime → n ≤ p →
    ∀ A : Finset (ZMod p), Real.sqrt p / 2 ≤ A.card → (A.card : ℝ) ≤ 2 * Real.sqrt p →
      c * (p : ℝ) ^ ((1 : ℝ) / 2 + ε) ≤
        ((A ×ˢ A).image fun x => x.1 ^ 2 + x.1 * x.2).card := by
  obtain ⟨ε, he, h⟩ := bourgainExpanderSquarePlusProduct_holds
  obtain ⟨c, hc, n, hn⟩ := h 2 (by norm_num)
  exact ⟨ε, c, he, hc, n, fun p hp hnp A l u => hn p hp hnp A A l u l u⟩

-- The image beats the trivial bound `c √p` for every fixed `C`, including `C = 1`.
example : ∀ C : ℝ, 1 ≤ C → ∃ c : ℝ, 0 < c ∧ ∃ n : ℕ, ∀ p : ℕ, p.Prime → n ≤ p →
    ∀ A B : Finset (ZMod p),
      Real.sqrt p / C ≤ A.card → (A.card : ℝ) ≤ C * Real.sqrt p →
      Real.sqrt p / C ≤ B.card → (B.card : ℝ) ≤ C * Real.sqrt p →
      c * Real.sqrt p ≤ ((A ×ˢ B).image fun x => x.1 ^ 2 + x.1 * x.2).card := by
  intro C hC
  obtain ⟨ε, he, h⟩ := bourgainExpanderSquarePlusProduct_holds
  obtain ⟨c, hc, n, hn⟩ := h C hC
  refine ⟨c, hc, n, fun p hp hnp A B l u l' u' => le_trans ?_ (hn p hp hnp A B l u l' u')⟩
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  rw [Real.sqrt_eq_rpow]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)) hc.le
