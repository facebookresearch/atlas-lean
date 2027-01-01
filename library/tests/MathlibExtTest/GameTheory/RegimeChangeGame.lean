/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.RegimeChangeGame
import Mathlib.Tactic

/-! # Tests for the regime-change game with uniform noise

The examples take the attack cost $c = 3/10$, signals uniform across the players on
$[\theta - \sigma/2, \theta + \sigma/2]$ with $\sigma = 1/20$ and $\sigma = 2$, and players who
believe the state uniform on an interval of length $\sigma$ around their signal. For both values the
threshold, $71/100$ and $11/10$, is an equilibrium threshold and the regime falls exactly at the
states at most $7/10$; for $\sigma = 1/20$ no other threshold is an equilibrium threshold, and the
marginal player expects a fall with probability $3/10$ and gives probability $1/4$ to a share of
attackers at most $1/4$. Every hypothesis is proved. -/

open Set MathlibExt.GameTheory.RegimeChangeGame

namespace MathlibExtTest.GameTheory.RegimeChangeGame

/-- With $c = 3/10$ and $\sigma = 1/20$, the threshold $71/100$ is an equilibrium threshold and no
other threshold is, and the regime falls exactly at the states at most $7/10$. -/
example : IsEquilibriumThreshold (3 / 10) (1 / 20) (71 / 100) ∧
    (∀ x₀, IsEquilibriumThreshold (3 / 10) (1 / 20) x₀ → x₀ = 71 / 100) ∧
    {θ | θ ≤ share (1 / 20) (71 / 100) θ} = Iic (7 / 10) := by
  have h := isEquilibriumThreshold_iff (c := 3 / 10) (σ := 1 / 20) (by norm_num) (by norm_num)
    (by norm_num)
  have hp := fallPoint_eq (c := 3 / 10) (σ := 1 / 20) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨(h _).2 (by norm_num), fun x₀ hx => by rw [(h x₀).1 hx]; norm_num, ?_⟩
  rw [(fallProb_eq (by norm_num) _ 0).1]
  norm_num at hp ⊢
  rw [hp]

/-- With $c = 3/10$ and $\sigma = 2$, the threshold $11/10$ is an equilibrium threshold, and the
regime again falls exactly at the states at most $7/10$. -/
example : IsEquilibriumThreshold (3 / 10) 2 (11 / 10) ∧
    {θ | θ ≤ share 2 (11 / 10) θ} = Iic (7 / 10) := by
  have h := isEquilibriumThreshold_iff (c := 3 / 10) (σ := 2) (by norm_num) (by norm_num)
    (by norm_num)
  have hp := fallPoint_eq (c := 3 / 10) (σ := 2) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨(h _).2 (by norm_num), ?_⟩
  rw [(fallProb_eq (by norm_num) _ 0).1]
  norm_num at hp ⊢
  rw [hp]

/-- With $c = 3/10$ and $\sigma = 1/20$, the marginal player expects a fall with probability
$3/10$, and gives probability $1/4$ to a share of attackers at most $1/4$. -/
example : fallProb (1 / 20) (71 / 100) (71 / 100) = 3 / 10 ∧
    (uniformAround (1 / 20) (71 / 100)).real {θ | share (1 / 20) (71 / 100) θ ≤ 1 / 4} = 1 / 4 := by
  have hp := fallPoint_eq (c := 3 / 10) (σ := 1 / 20) (by norm_num) (by norm_num) (by norm_num)
  norm_num at hp
  refine ⟨?_, measureReal_share_le (by norm_num) _ ⟨by norm_num, by norm_num⟩⟩
  rw [(fallProb_eq (by norm_num) _ _).2, hp]
  norm_num

end MathlibExtTest.GameTheory.RegimeChangeGame
