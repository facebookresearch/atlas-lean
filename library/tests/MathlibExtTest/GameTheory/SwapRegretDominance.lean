/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SwapRegretDominance
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the swap-regret bound on dominated actions

The game: player `0` chooses `U`, `M` or `D` (`0`, `1`, `2`); player `1` chooses `0`, `1` or `2`,
and only whether its choice is `0` matters. Player `0`'s costs are `-3` and `0` for `U`, `0` and
`-3` for `M`, and `-1` for `D`, when player `1` chooses `0` and otherwise.

* `D` is `1/2`-strictly dominated by the mixture of `U` and `M` with weights `1/2`.
* That margin gives strict domination of `D` by the same mixture, so the bound's form with strict
  domination applies too.
* Neither `U` nor `M` alone dominates `D`, even with margin `0`, so the domination is genuinely by
  a mixed strategy.
* If player `0` plays `D` in every round, its swap regret is at least half the number of rounds.
-/

open Finset Convexity MathlibExt.GameTheory
open MathlibExt.GameTheory.Regret (swapRegret)
open MathlibExt.GameTheory.EmpiricalDeviations (mixedLoss)
open MathlibExt.GameTheory.SwapRegretDominance

namespace MathlibExtTest.GameTheory.SwapRegretDominance

-- Player `0`'s payoffs, the negated costs; player `1`'s payoffs are `0`.
def game : StrategicGame (Fin 2) (fun _ => Fin 3) where
  payoff i s := if i = 0 then
    (if s 0 = 0 then (if s 1 = 0 then 3 else 0) else
      if s 0 = 1 then (if s 1 = 0 then 0 else 3) else 1) else 0
  strategy_nonempty _ := ⟨0⟩

-- The mixture of `U` and `M` with weights `1/2`.
noncomputable def half : StdSimplex ℝ (Fin 3) :=
  StdSimplex.ofWeights ![1 / 2, 1 / 2, 0] (fun a => by fin_cases a <;> norm_num)
    (by simp [Fin.sum_univ_three]; norm_num)

-- `D` is `1/2`-strictly dominated by `half`.
theorem dominated_by_half : game.IsEpsilonStrictlyDominatedByMixed 0 2 half (1 / 2) := by
  intro σ _
  simp only [half, StdSimplex.ofWeights_weights, Fin.sum_univ_three, game]
  by_cases h : σ 1 = 0 <;> simp [Function.update, h] <;> norm_num

example : ¬game.IsEpsilonStrictlyDominatedByMixed 0 2 (StdSimplex.single 0) 0 := by
  intro h
  have h1 := h (fun _ => 1) fun _ _ => Set.mem_univ _
  simp [StdSimplex.weights_single, Finsupp.single_apply, Fin.sum_univ_three, game,
    Function.update] at h1
  norm_num at h1

example : ¬game.IsEpsilonStrictlyDominatedByMixed 0 2 (StdSimplex.single 1) 0 := by
  intro h
  have h1 := h (fun _ => 0) fun _ _ => Set.mem_univ _
  simp [StdSimplex.weights_single, Finsupp.single_apply, Fin.sum_univ_three, game,
    Function.update] at h1
  norm_num at h1

-- If player `0` plays `D` in each of `T` rounds, its swap regret is at least `T / 2`.
example (T : ℕ) (p : Fin T → ∀ _ : Fin 2, StdSimplex ℝ (Fin 3))
    (hp : ∀ t, p t 0 = StdSimplex.single 2) :
    (T : ℝ) / 2 ≤ swapRegret (fun t => (p t 0).weights)
      (mixedLoss (fun j s => -game.payoff j s) (fun t j => (p t j).weights) 0) := by
  have h := mul_sum_sum_weights_le_swapRegret game p 0 {2}
    (fun a ha => ⟨half, (mem_singleton.mp ha) ▸ dominated_by_half⟩)
  have hw : ∑ t, ∑ a ∈ ({2} : Finset (Fin 3)), (p t 0).weights a = T := by
    simp [hp, StdSimplex.weights_single]
  rw [hw] at h
  linarith

-- With one round of `D`, the bound of the theorem reads `1 ≤ 2 R`.
example (p : Fin 1 → ∀ _ : Fin 2, StdSimplex ℝ (Fin 3)) (hp : p 0 0 = StdSimplex.single 2) {R : ℝ}
    (hR : swapRegret (fun t => (p t 0).weights)
      (mixedLoss (fun j s => -game.payoff j s) (fun t j => (p t j).weights) 0) ≤ R) :
    1 ≤ 2 * R := by
  have h := averageWeight_dominated_le_of_swapRegret_le game p 0 {2} Nat.one_pos hR
    (by norm_num : (0 : ℝ) < 1 / 2) (fun a ha => ⟨half, (mem_singleton.mp ha) ▸ dominated_by_half⟩)
  simp only [Fin.sum_univ_one, sum_singleton, hp, StdSimplex.weights_single,
    Finsupp.single_eq_same, Nat.cast_one] at h
  norm_num at h
  linarith

-- The margin `1/2` gives strict domination of `D` by `half`.
theorem strictly_dominated_by_half : game.IsStrictlyDominatedByMixed 0 2 half :=
  fun σ hσ => by linarith [dominated_by_half σ hσ]

-- The bound with strict domination and margin `1/2`, with one round of `D`, reads `1 ≤ 2 R`.
example (p : Fin 1 → ∀ _ : Fin 2, StdSimplex ℝ (Fin 3)) (hp : p 0 0 = StdSimplex.single 2) {R : ℝ}
    (hR : swapRegret (fun t => (p t 0).weights)
      (mixedLoss (fun j s => -game.payoff j s) (fun t j => (p t j).weights) 0) ≤ R) :
    1 ≤ 2 * R := by
  have h := averageWeight_strictlyDominated_le_of_swapRegret_le game p 0 {2} Nat.one_pos hR
    (by norm_num : (0 : ℝ) < 1 / 2)
    (fun a ha => ⟨half, (mem_singleton.mp ha) ▸ ⟨strictly_dominated_by_half, dominated_by_half⟩⟩)
  simp only [Fin.sum_univ_one, sum_singleton, hp, StdSimplex.weights_single,
    Finsupp.single_eq_same, Nat.cast_one] at h
  norm_num at h
  linarith

end MathlibExtTest.GameTheory.SwapRegretDominance
