/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MinorityGameLearners
import Mathlib.Tactic

/-!
# Tests for no-regret learners in the minority game

* With $3$ players, one alone on its side wins and the two others lose; with $5$ players at most
  $2$ win.
* With $5$ players, every coarse correlated equilibrium, without error, has at least $10/7$ winners
  on average,
  and fair coins give $25/16$, more than $10/7$.
* With $3$ players, fair coins give $3/4$ winners on average, the value of the bound.
* A single player never wins.
* Learners without regret against fixed sides, with $5$ players, have at least $10/7$ winners
  per round on average.
* There is a history with $5$ players and no positive conditional regret with $10/7$ winners per
  round on average.

The example on equilibria assumes a coarse correlated equilibrium, and the example on learners
assumes at least one round and regrets at most zero; every other hypothesis is proved.
-/

open Finset MathlibExt.GameTheory.NoRegretDynamics MathlibExt.GameTheory.CorrelatedEquilibrium
open MathlibExt.GameTheory.MinorityGame
open scoped BigOperators

namespace MathlibExtTest.GameTheory.MinorityGameLearners

-- With 3 players and the profile (true, false, false), player 0 wins and player 1 loses.
example : Wins (![true, false, false] : Fin 3 → Bool) 0 ∧
    ¬ Wins (![true, false, false] : Fin 3 → Bool) 1 := by
  unfold Wins
  decide

-- With 5 players, at most 2 win.
example : IsGreatest (Set.range fun a : Fin (2 * 2 + 1) → Bool => #{j | Wins a j}) 2 :=
  isGreatest_card_wins 2

-- With 5 players: at least 10/7 winners in every coarse correlated equilibrium.
example {μ : (Fin (2 * 2 + 1) → Bool) → ℝ} (hμ : IsCoarseCorrelatedEq loss μ 0) :
    10 / 7 ≤ ∑ a, μ a * #{j | Wins a j} := by
  have := le_sum_mul_card_wins hμ
  norm_num at this
  linarith

-- With 5 players: fair coins give 25/16 winners on average, more than 10/7.
example : 𝔼 a : Fin (2 * 2 + 1) → Bool, (#{j | Wins a j} : ℝ) = 25 / 16 ∧
    (10 / 7 : ℝ) < 25 / 16 := by
  refine ⟨?_, by norm_num⟩
  rw [(expect_card_wins 2).1]
  norm_num [Nat.choose]

-- With 3 players: fair coins give 3/4 winners on average, the value of the bound.
example : 𝔼 a : Fin (2 * 1 + 1) → Bool, (#{j | Wins a j} : ℝ) = 3 / 4 ∧
    ((2 * 1 + 1) * 1 / (3 * 1 + 1) : ℝ) = 3 / 4 := by
  refine ⟨?_, by norm_num⟩
  rw [(expect_card_wins 1).1]
  norm_num

-- A single player never wins.
example (a : Fin (2 * 0 + 1) → Bool) : ¬ Wins a 0 := by
  unfold Wins
  rw [filter_true_of_mem (fun k _ => by fin_cases k; rfl)]
  simp

-- Learners without regret against fixed sides, 5 players: at least 10/7 winners per round.
example {T : ℕ} [NeZero T] {play : Fin T → Fin (2 * 2 + 1) → Bool}
    (hreg : ∀ j b, regret loss play j b ≤ T * 0) :
    10 / 7 ≤ (∑ t, (#{j | Wins (play t) j} : ℝ)) / T := by
  have := le_average_card_wins hreg
  norm_num at this
  linarith

-- A history without positive conditional regret, 5 players, with 10/7 winners per round.
example : ∃ play : Fin (3 * 2 + 1) → Fin (2 * 2 + 1) → Bool,
    (∀ j (b c : Bool), condRegret loss play j b c ≤ 0) ∧
    (∑ t, (#{j | Wins (play t) j} : ℝ)) / 7 = 10 / 7 := by
  obtain ⟨play, h1, -, h3⟩ := exists_isCorrelatedEq_average_card_wins 2
  refine ⟨play, h1, ?_⟩
  norm_num at h3 ⊢
  linarith

end MathlibExtTest.GameTheory.MinorityGameLearners
