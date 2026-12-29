/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Bandit.LinearRewardInaction
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Tests for linear reward–inaction learning

* A unit step with $p_0 = 1/2$ and means $3/5$ and $2/5$: after $2$ rounds the probability is $0$
  with probability $3/10$, and the mean probability of the better arm tends to $3/5$.
* Step $1/5$, $p_0 = 1/2$, means $3/5$ and $2/5$: the mean after one round is $51/100$.
* With $\mu_1=1$, $\mu_2=0$ and $\eta=p_0=1/2$, after $9$ rounds the mean probability of the
  second arm is at most $1/5$.
* Starts at $0$ or $1$ do not move; a zero step does not move the mean.
-/

namespace CSLibExtTest.MachineLearning.Bandit.LinearRewardInaction

open Finset Filter Topology Cslib.MachineLearning.Bandit.LinearRewardInaction

/-- **With a unit step, $p_0 = 1/2$ and means $3/5$ and $2/5$, after $2$ rounds the probability of
the first arm is $0$ with probability $3/10$.** -/
theorem unit_step_two_rounds :
    meanAfter (3 / 5) (2 / 5) 1 (fun p => if p = 0 then 1 else 0) 2 (1 / 2) = 3 / 10 := by
  rw [(step_one (3 / 5) (2 / 5) (1 / 2) (fun p => if p = 0 then 1 else 0) 2).1]
  norm_num [sum_range_succ]

/-- **With a unit step, $p_0 = 1/2$ and means $3/5$ and $2/5$, the mean probability of the better
arm tends to $3/5$, not to $1$.** -/
theorem unit_step_limit :
    Tendsto (fun t => meanAfter (3 / 5) (2 / 5) 1 id t (1 / 2)) atTop (𝓝 (3 / 5)) := by
  have h := (step_one (3 / 5) (2 / 5) (1 / 2) id 0).2 (by norm_num) (by norm_num)
  convert h using 2
  norm_num

/-- **With the step $1/5$, $p_0 = 1/2$ and means $3/5$ and $2/5$, the mean probability of the first
arm after one round is $51/100$.** -/
theorem one_round :
    meanAfter (3 / 5) (2 / 5) (1 / 5) id 1 (1 / 2) = 51 / 100 := by
  have h := (mean_step (3 / 5) (2 / 5) (1 / 5) (1 / 2) 1).2.2.1
  rw [sum_range_one] at h
  change meanAfter (3 / 5) (2 / 5) (1 / 5) id 1 (1 / 2) - 1 / 2 =
    1 / 5 * (3 / 5 - 2 / 5) * (1 / 2 * (1 - 1 / 2)) at h
  linarith

/-- **When the second arm never pays, with mean $1$ for the first arm, step $1/2$ and $p_0 = 1/2$,
the mean probability of the second arm after $9$ rounds is at most $1/5$.** -/
theorem never_pays :
    meanAfter 1 0 (1 / 2) (fun p => 1 - p) 9 (1 / 2) ≤ 1 / 5 := by
  have h := (sum_meanAfter_le (μ₁ := 1) (μ₂ := 0) (η := 1 / 2) (p₀ := 1 / 2) le_rfl (by norm_num)
    le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) 9).2 rfl (by norm_num)
    (by norm_num) (by norm_num)
  norm_num at h
  linarith

/-- **Starts at $0$ and at $1$ never move: after every number of rounds the mean of every function
is its value at the start.** -/
theorem fixed_starts (μ₁ μ₂ η : ℝ) (f : ℝ → ℝ) (T : ℕ) :
    meanAfter μ₁ μ₂ η f T 0 = f 0 ∧ meanAfter μ₁ μ₂ η f T 1 = f 1 :=
  ⟨(mean_step μ₁ μ₂ η 0 T).2.2.2 (Or.inl rfl) f, (mean_step μ₁ μ₂ η 1 T).2.2.2 (Or.inr rfl) f⟩

/-- **With step $0$, the weighted mean of $p_T$ equals the start $p_0$ for every $T$.** -/
theorem zero_step (μ₁ μ₂ p₀ : ℝ) (T : ℕ) : meanAfter μ₁ μ₂ 0 id T p₀ = p₀ := by
  have h := (mean_step μ₁ μ₂ 0 p₀ T).2.2.1
  rw [zero_mul, zero_mul] at h
  linarith

end CSLibExtTest.MachineLearning.Bandit.LinearRewardInaction
