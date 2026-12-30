/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.UCB1.AttackedRewards
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Tests for UCB1 under an attack that shows the reward 0 for every arm other than a target arm

The example takes two arms, a target arm whose rewards are all $1/2$ and another arm whose true
rewards are all $1$, and the run of UCB1 that breaks ties toward the least index on the attacked
stacks: in its first $10^6$ plays it plays the other arm at most $111$ times and the target at least
$999889$ times, at a total change of rewards below $112$. Every hypothesis is proved.
-/

namespace Cslib.MachineLearning.UCB1.AttackedRewards

open Cslib.MachineLearning.UCB1 Real

-- `log (10 ^ 6) < 111 / 8`, from `e > 2.7182818283`.
private theorem log_million_lt : log 1000000 < 111 / 8 := by
  rw [log_lt_iff_lt_exp (by norm_num)]
  have e1 : exp (111 / 8) ^ 8 = exp 1 ^ 111 := by
    rw [← exp_nat_mul, ← exp_nat_mul]
    norm_num
  have h8 : (1000000 : ℝ) ^ 8 < exp (111 / 8) ^ 8 := by
    rw [e1]
    calc (1000000 : ℝ) ^ 8 < (2.7182818283 : ℝ) ^ 111 := by norm_num
      _ ≤ exp 1 ^ 111 := pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 111
  exact lt_of_pow_lt_pow_left₀ 8 (exp_pos _).le h8

/-- With a target arm whose rewards are all $1/2$ and another arm whose true rewards are all $1$,
the run of UCB1 that breaks ties toward the least index on the attacked stacks plays the other arm
at most $111$ times and the target at least $999889$ times in its first $10^6$ plays, at a total
change of rewards below $112$. -/
example :
    let x : Fin 2 → ℕ → ℝ := fun j _ => if j = 0 then 1 / 2 else 1
    let y : Fin 2 → ℕ → ℝ := fun j m => if j = 0 then x j m else 0
    Nat.count (ucb1Arm y · = 1) (10 ^ 6) ≤ 111 ∧
      999889 ≤ Nat.count (ucb1Arm y · = 0) (10 ^ 6) ∧
      ∑ j, ∑ m ∈ Finset.range (Nat.count (ucb1Arm y · = j) (10 ^ 6)), |x j m - y j m| < 112 := by
  intro x y
  obtain ⟨h1, h2, h3⟩ := attack_zeroOtherArms x 0 (1 / 2) (by norm_num)
    (fun m => by simp [x]) (ucb1Arm y) (isUCB1Run_ucb1Arm y) (10 ^ 6)
  have hlog := log_million_lt
  have hc1 := h1 1 (by decide)
  have hc3 := h3 (fun j hj m => by
    fin_cases j
    · exact absurd rfl hj
    · show |x 1 m| ≤ 1
      simp only [x]
      norm_num)
  have e : ((10 ^ 6 : ℕ) : ℝ) = 1000000 := by norm_num
  have h22 : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
  rw [e] at hc1 h2 hc3
  rw [h22, one_mul] at h2 hc3
  have hq : 2 * log 1000000 / (1 / 2 : ℝ) ^ 2 = 8 * log 1000000 := by ring
  rw [hq] at hc1 h2 hc3
  refine ⟨?_, ?_, lt_of_le_of_lt hc3 (by linarith)⟩
  · have : (Nat.count (ucb1Arm y · = 1) (10 ^ 6) : ℝ) < 112 := by linarith
    have : Nat.count (ucb1Arm y · = 1) (10 ^ 6) < 112 := by exact_mod_cast this
    omega
  · have : (999888 : ℝ) < Nat.count (ucb1Arm y · = 0) (10 ^ 6) := by linarith
    have : 999888 < Nat.count (ucb1Arm y · = 0) (10 ^ 6) := by exact_mod_cast this
    omega

end Cslib.MachineLearning.UCB1.AttackedRewards
