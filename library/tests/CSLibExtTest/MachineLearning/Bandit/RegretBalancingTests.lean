/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Bandit.RegretBalancing
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

/-!
# Tests for regret balancing

Two learners with `d = (1, 1/4)` and `c = 0`. Learner `0` always gets the reward `1`, learner `1`
always `0`, so `m = 1` and the claim of learner `0` is true. The run plays `0, 1, 0`: after round
`1`, learner `1` claims at most `0 + 1/2` for the benchmark `m`, below the lower bound `1` of
learner `0`, so it is removed.

* Learner `0` stays active.
* After `3` rounds the counts are `(2, 1)`, the total reward is `2`, and the regret `1` is at most
  `√3 + 1 + 5 √3`.
-/

open Finset

namespace Cslib.MachineLearning.Bandit.RegretBalancing

-- The data of the example.
private noncomputable def d₀ : Fin 2 → ℝ := ![1, 1 / 4]
private def ρ₀ (i : Fin 2) (_ : ℕ) : ℝ := if i = 0 then 1 else 0
private def I₀ (t : ℕ) : Fin 2 := if t = 1 then 1 else 0

private theorem cumReward₀ (i : Fin 2) (n : ℕ) :
    cumReward ρ₀ i n = if i = 0 then (n : ℝ) else 0 := by
  fin_cases i <;> simp [cumReward, ρ₀]

-- The sums of rewards are at most `n` and the claim of learner `0` is true.
private theorem hW₀ : ∀ i, ∀ n ≤ count I₀ i 3, cumReward ρ₀ i n ≤ 1 * n + √(0 * n) := by
  intro i n _
  rw [cumReward₀]
  split_ifs <;> simp

private theorem hstar₀ : ∀ n ≤ count I₀ 0 3, 1 * n - √(d₀ 0 * n) ≤ cumReward ρ₀ 0 n := by
  intro n _
  rw [cumReward₀]
  simp only [↓reduceIte, one_mul]
  linarith [Real.sqrt_nonneg (d₀ 0 * n)]

-- Learner `0` stays active.
example : ∀ t ≤ 3, (0 : Fin 2) ∈ active d₀ 0 ρ₀ I₀ t := star_mem_active hW₀ hstar₀

-- Learner `1` is removed after round `1`.
private theorem one_not_mem : (1 : Fin 2) ∉ active d₀ 0 ρ₀ I₀ 2 := by
  intro h
  refine (mem_active_succ.1 h).2 ⟨0, star_mem_active hW₀ hstar₀ 1 (by norm_num), ?_, ?_, ?_⟩
  · decide
  · decide
  · rw [show count I₀ 1 2 = 1 by decide, show count I₀ 0 2 = 1 by decide, cumReward₀,
      cumReward₀]
    have : √(d₀ 1 * 1) = 1 / 2 := by
      rw [show d₀ 1 * 1 = (1 / 2) ^ 2 by simp [d₀]; norm_num]
      exact Real.sqrt_sq (by norm_num)
    simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte, Nat.cast_one, this,
      zero_mul, Real.sqrt_zero]
    norm_num

-- The run `0, 1, 0` follows the rule.
private theorem run₀ : IsRun d₀ 0 ρ₀ I₀ 3 := by
  intro t ht
  interval_cases t
  · refine ⟨by simp [I₀, active], fun j _ ↦ ?_⟩
    rw [show count I₀ (I₀ 0) 0 = 0 by decide]
    simp only [CharP.cast_eq_zero, mul_zero, Real.sqrt_zero]
    positivity
  · refine ⟨?_, fun j _ ↦ ?_⟩
    · refine mem_active_succ.2 ⟨by simp [active], ?_⟩
      rintro ⟨j, -, h, -⟩
      exact absurd h (by decide)
    · rw [show count I₀ (I₀ 1) 1 = 0 by decide]
      simp only [CharP.cast_eq_zero, mul_zero, Real.sqrt_zero]
      positivity
  · refine ⟨star_mem_active hW₀ hstar₀ 2 (by norm_num), fun j hj ↦ ?_⟩
    fin_cases j
    · rfl
    · exact absurd hj one_not_mem

-- After `3` rounds: the counts, the total reward, and the regret bound.
example : count I₀ 0 3 = 2 ∧ count I₀ 1 3 = 1 := by decide

example : ∑ t ∈ range 3, ρ₀ (I₀ t) (count I₀ (I₀ t) t) = 2 := by
  simp [sum_range_succ, ρ₀, I₀]
  norm_num

example : (1 : ℝ) * 3 - ∑ t ∈ range 3, ρ₀ (I₀ t) (count I₀ (I₀ t) t) ≤
    √(d₀ 0 * 3) + ∑ i ∈ univ.erase 0,
      (1 + (1 + d₀ 0 / d₀ i) * √(d₀ 0 * 3) + d₀ 0 / d₀ i * √(0 * 3)) := by
  have h := (balance_and_regret (fun i ↦ by fin_cases i <;> norm_num [d₀])
    (fun i k _ ↦ by unfold ρ₀; split_ifs <;> norm_num) le_rfl hW₀ hstar₀ run₀).2
  exact_mod_cast h

end Cslib.MachineLearning.Bandit.RegretBalancing
