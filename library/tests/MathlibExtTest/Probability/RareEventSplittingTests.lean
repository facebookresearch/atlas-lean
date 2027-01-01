/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.RareEventSplitting
import Mathlib.Tactic.NormNum

/-!
# Tests for estimating a rare probability in stages

All examples use product weights over all trials; for probabilities the trials are jointly
independent within and across stages.

* Six stages of `1000` trials with success probability `1/10`: relative variance
  `(1009/1000)^6 - 1`, between `0.055` and `0.056`, against `999999/6000 > 166` for `6000`
  direct trials.
* One stage: with `N ≥ 1` and `P ≠ 0` the relative variance is `(1 - P)/(N P)`.
* Stages that always succeed: the estimate has variance `0`.
* Two stages of one trial each, with success probabilities `1/2` and `1/3`: mean `1/6`, second
  moment `1/6`, relative variance `5`.
* Two stages with `2` and `1` trials and success probabilities `1/2` and `1/3`: the estimate is
  `0` with probability `3/4`, at most `1/4 + 2/3`.
* Direct sampling: `N ≥ 1` trials show no success with weight `(1 - P)^N`.
* The example again: the estimate is `0` with probability below `10^(-44)` with the six stages, and
  at least `994/1000` with `6000` direct trials.
* A stage without trials: the estimate is `0` for its only outcome.

Every hypothesis of the statements is proved.
-/

open Finset MathlibExt.Probability.FiniteProbability MathlibExt.Probability.RareEventSplitting

namespace MathlibExtTest.Probability.RareEventSplitting

/-- **Six stages against six thousand direct trials.** With $6$ stages of $1000$ trials, each a
success with probability $1/10$, so that $P = 10^{-6}$, the relative variance of the product of the
shares of successes is $(1009/1000)^6 - 1$, which lies between $0.055$ and $0.056$; with $6000$
direct trials of success probability $10^{-6}$ the relative variance of the share of successes is
$999999/6000$, which is more than $166$. -/
theorem six_stages_example :
    variance (stagesWeight (n := fun _ : Fin 6 => 1000) fun _ => (1 / 10 : ℝ)) estimate /
          ((1 / 10 : ℝ) ^ 6) ^ 2 = (1009 / 1000) ^ 6 - 1 ∧
      variance (stagesWeight (n := fun _ : Fin 1 => 6 * 1000) fun _ => (1 / 10 : ℝ) ^ 6)
          estimate / ((1 / 10 : ℝ) ^ 6) ^ 2 = 999999 / 6000 ∧
      (55 / 1000 : ℝ) < (1009 / 1000) ^ 6 - 1 ∧ (1009 / 1000 : ℝ) ^ 6 - 1 < 56 / 1000 ∧
      (166 : ℝ) < 999999 / 6000 := by
  obtain ⟨h1, -, h2⟩ := equal_stages (m := 6) (n := 1000) (by norm_num) (by norm_num)
    (p := 1 / 10) (by norm_num) (by norm_num)
  refine ⟨by rw [h1]; norm_num, by rw [h2]; norm_num, by norm_num, by norm_num, by norm_num⟩

/-- **One stage is direct sampling.** For $N \ge 1$ trials with product weights of real parameter $P
\ne 0$, the share of successes has relative variance $(1 - P)/(N P)$; $P$ is a success probability
when $0<P\le1$. -/
theorem one_stage {N : ℕ} (hN : 1 ≤ N) {P : ℝ} (hP : P ≠ 0) :
    variance (stagesWeight (n := fun _ : Fin 1 => N) fun _ => P) estimate / P ^ 2 =
      (1 - P) / (N * P) := by
  have h := (splitting_moments (n := fun _ : Fin 1 => N) (fun _ => hN) fun _ => P).2.2.2
    fun _ => hP
  simp only [Fin.prod_univ_one] at h
  rw [h]
  ring

/-- **Stages that always succeed.** For $m$ stages of $n_k \ge 1$ trials, each a success with
probability $1$, the product of the shares of successes has variance $0$. -/
theorem sure_stages {m : ℕ} {n : Fin m → ℕ} (hn : ∀ k, 1 ≤ n k) :
    variance (stagesWeight (n := n) fun _ => (1 : ℝ)) estimate = 0 := by
  have h := (splitting_moments hn fun _ => (1 : ℝ)).2.2.2 fun _ => one_ne_zero
  simp only [sub_self, zero_div, add_zero, prod_const_one, one_pow, div_one] at h
  exact h

/-- **Two stages of one trial.** With two stages of one trial each, successes with probabilities
$1/2$ and $1/3$, the product of the shares of successes has mean $1/6$, second moment $1/6$ and
relative variance $5$. -/
theorem two_single_trials :
    expectation (stagesWeight (n := fun _ : Fin 2 => 1) ![1 / 2, 1 / 3]) estimate = 1 / 6 ∧
      expectation (stagesWeight (n := fun _ : Fin 2 => 1) ![1 / 2, 1 / 3])
          (fun ω => estimate ω ^ 2) = 1 / 6 ∧
      variance (stagesWeight (n := fun _ : Fin 2 => 1) ![1 / 2, 1 / 3]) estimate /
          ((1 / 2 : ℝ) * (1 / 3)) ^ 2 = 5 := by
  obtain ⟨-, h1, h2, h3⟩ := splitting_moments (n := fun _ : Fin 2 => 1) (fun _ => le_rfl)
    (![1 / 2, 1 / 3] : Fin 2 → ℝ)
  have h3 := h3 fun k => by fin_cases k <;> norm_num
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at h1 h2 h3
  refine ⟨by rw [h1]; norm_num, by rw [h2]; norm_num, by rw [h3]; norm_num⟩

/-- **The value zero for two stages.** With two stages of $2$ and $1$ trials, successes with
probabilities $1/2$ and $1/3$, the product of the shares of successes is $0$ with probability
$3/4$, and $3/4 \le (1/2)^2 + (2/3)^1$. -/
theorem zero_for_two_stages :
    prob (stagesWeight (n := ![2, 1]) ![1 / 2, 1 / 3]) (univ.filter fun ω => estimate ω = 0) =
        3 / 4 ∧
      (3 / 4 : ℝ) ≤ (1 - 1 / 2) ^ 2 + (1 - 1 / 3) ^ 1 := by
  have h := (chance_of_zero (n := ![2, 1]) (fun k => by fin_cases k <;> simp)
    (![1 / 2, 1 / 3] : Fin 2 → ℝ)).1
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at h
  exact ⟨by rw [h]; norm_num, by norm_num⟩

/-- **Direct sampling without a success.** For $N \ge 1$ trials and a real $P$, the outcomes with no
success have total weight $(1 - P)^N$, which for $0 \le P \le 1$ is the probability that the share
of successes is $0$. -/
theorem direct_sampling_zero {N : ℕ} (hN : 1 ≤ N) (P : ℝ) :
    prob (stagesWeight (n := fun _ : Fin 1 => N) fun _ => P) (univ.filter fun ω => estimate ω = 0) =
      (1 - P) ^ N := by
  rw [(chance_of_zero (n := fun _ : Fin 1 => N) (fun _ => hN) fun _ => P).1]
  simp

/-- **The value zero in the example.** With $6$ stages of $1000$ trials, each a success with
probability $1/10$, the product of the shares of successes is $0$ with probability below
$10^{-44}$; with $6000$ direct trials of success probability $10^{-6}$ the share of successes is $0$
with probability at least $994/1000$. -/
theorem nothing_seen_example :
    prob (stagesWeight (n := fun _ : Fin 6 => 1000) fun _ => (1 / 10 : ℝ))
        (univ.filter fun ω => estimate ω = 0) < 1 / 10 ^ 44 ∧
      (994 / 1000 : ℝ) ≤ prob (stagesWeight (n := fun _ : Fin 1 => 6000) fun _ => (1 / 10 : ℝ) ^ 6)
        (univ.filter fun ω => estimate ω = 0) := by
  constructor
  · obtain ⟨h1, h2⟩ := chance_of_zero (n := fun _ : Fin 6 => 1000) (fun _ => by norm_num)
      fun _ => (1 / 10 : ℝ)
    rw [h1]
    refine (h2 fun _ => by norm_num).trans_lt ?_
    have h100 : (1 - 1 / 10 : ℝ) ^ 100 ≤ 3 / 10 ^ 5 := by norm_num
    have h1000 : (1 - 1 / 10 : ℝ) ^ 1000 ≤ (3 / 10 ^ 5) ^ 10 := by
      calc (1 - 1 / 10 : ℝ) ^ 1000 = ((1 - 1 / 10 : ℝ) ^ 100) ^ 10 := by rw [← pow_mul]
        _ ≤ (3 / 10 ^ 5) ^ 10 := pow_le_pow_left₀ (by positivity) h100 10
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc ((6 : ℕ) : ℝ) * (1 - 1 / 10 : ℝ) ^ 1000 ≤ ((6 : ℕ) : ℝ) * (3 / 10 ^ 5) ^ 10 := by gcongr
      _ < 1 / 10 ^ 44 := by norm_num
  · rw [direct_sampling_zero (by norm_num)]
    calc (994 / 1000 : ℝ) ≤ 1 + (6000 : ℕ) * (-(1 / 10 : ℝ) ^ 6) := by norm_num
      _ ≤ (1 + -(1 / 10 : ℝ) ^ 6) ^ 6000 := one_add_mul_le_pow (by norm_num) 6000
      _ = (1 - (1 / 10 : ℝ) ^ 6) ^ 6000 := by rw [← sub_eq_add_neg]

/-- **A stage without trials.** With one stage of $0$ trials, the product of the shares of
successes is $0$ for the only outcome, so its mean is $0$ for every real $q$. -/
theorem stage_without_trials (q : ℝ) :
    expectation (stagesWeight (n := fun _ : Fin 1 => 0) fun _ => q) estimate = 0 := by
  have h : ∀ ω : (k : Fin 1) → Fin 0 → Bool, estimate ω = 0 := fun ω => by
    simp [estimate, share, sampleMean_eq_sum_div]
  simp [expectation, h]

end MathlibExtTest.Probability.RareEventSplitting
