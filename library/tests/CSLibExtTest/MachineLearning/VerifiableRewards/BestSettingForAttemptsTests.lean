/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.VerifiableRewards.BestSettingForAttempts
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum

/-!
# Tests for the best setting for a number of attempts

* An easy and a hard problem of weight `1/2`, with failure probabilities `1/2, 1/2` for the first
  setting and `0, 3/4` for the second: the second setting is better with one attempt, the first
  with two, and then with every larger number.
* Settings equal on the easy problem: the one better on the hard problem is at least as good for
  every positive number of attempts.
* Without the condition that the easy problem stays the easier one, the conclusion fails.
* One problem: the setting with the larger success probability is at least as good for every
  positive number of attempts, here `1/2` against `1/3` with five attempts.
* The temperature example at `σ = 3/4`: with one attempt `1/2`, with two `11/16`.

Every hypothesis of the statements is proved.
-/

open Real Cslib.MachineLearning.VerifiableRewards
  Cslib.MachineLearning.VerifiableRewards.BestSettingForAttempts

namespace CSLibExtTest.MachineLearning.VerifiableRewards.BestSettingForAttempts

/-- **The order changes between one and two attempts.** For an easy and a hard problem of weight
$1/2$, a setting failing them with probabilities $1/2$ and $1/2$ solves $1/2$ with one attempt and
$3/4$ with two, while a setting failing them with probabilities $0$ and $3/4$ solves $5/8$ with one
attempt and $23/32$ with two; the first setting is strictly better for every number $j \ge 2$ of
attempts. -/
theorem order_changes_at_two :
    twoProblems (1 / 2) (1 / 2) (1 / 2) (1 / 2) 1 = 1 / 2 ∧
      twoProblems (1 / 2) (1 / 2) 0 (3 / 4) 1 = 5 / 8 ∧
      twoProblems (1 / 2) (1 / 2) (1 / 2) (1 / 2) 2 = 3 / 4 ∧
      twoProblems (1 / 2) (1 / 2) 0 (3 / 4) 2 = 23 / 32 ∧
      ∀ j, 2 ≤ j → twoProblems (1 / 2) (1 / 2) 0 (3 / 4) j <
        twoProblems (1 / 2) (1 / 2) (1 / 2) (1 / 2) j := by
  refine ⟨by norm_num [twoProblems], by norm_num [twoProblems], by norm_num [twoProblems],
    by norm_num [twoProblems], ?_⟩
  exact (easy_and_hard (by norm_num) le_rfl (by norm_num) le_rfl (by norm_num)
    (by norm_num : 1 ≤ 2)).2 (by norm_num [twoProblems])

/-- **Settings equal on the easy problem.** For an easy and a hard problem of weight $1/2$, a
setting failing them with probabilities $1/4$ and $1/2$ is at least as good, for every number
$j \ge 1$ of attempts, as a setting failing them with probabilities $1/4$ and $3/4$. -/
theorem equal_on_the_easy_problem (j : ℕ) (hj : 1 ≤ j) :
    twoProblems (1 / 2) (1 / 2) (1 / 4) (3 / 4) j ≤
      twoProblems (1 / 2) (1 / 2) (1 / 4) (1 / 2) j :=
  (easy_and_hard (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num) le_rfl).1
    (by norm_num [twoProblems]) j hj

/-- **One problem.** For one problem of weight $1$, five attempts with success probability $1/2$
solve it more often than five attempts with success probability $1/3$. -/
theorem one_problem_five_attempts :
    ∑ _x : Fin 1, (1 : ℝ) * passAtK 5 (1 / 3) ≤ ∑ _x : Fin 1, (1 : ℝ) * passAtK 5 (1 / 2) :=
  (one_problem (ω := fun _ : Fin 1 => (1 : ℝ)) (x₀ := 0) one_pos
    (fun x hx => absurd (Subsingleton.elim x 0) hx) (s := fun _ => 1 / 3) (s' := fun _ => 1 / 2)
    (by norm_num) (by norm_num) (by norm_num : 1 ≤ 5)).2 (by norm_num)

/-- **The temperature example at $\sigma = 3/4$.** With the logit gap $g = \log 3$ and the
temperature $T = 1$, one attempt succeeds with probability $\sigma(\log 3) = 3/4$ on the first
problem and $1/4$ on the second; the share solved is $1/2$ with one attempt and $11/16$ with two. -/
theorem temperature_at_three_quarters :
    sigmoid (log 3 / 1) = 3 / 4 ∧
      passAtK 1 (sigmoid (log 3 / 1)) / 2 + passAtK 1 (sigmoid (-log 3 / 1)) / 2 = 1 / 2 ∧
      passAtK 2 (sigmoid (log 3 / 1)) / 2 + passAtK 2 (sigmoid (-log 3 / 1)) / 2 = 11 / 16 := by
  have h3 : sigmoid (log 3 / 1) = 3 / 4 := by
    rw [div_one, sigmoid_def, exp_neg, exp_log (by norm_num)]
    norm_num
  obtain ⟨h1, h2⟩ := temperature_example (g := log 3) (log_pos (by norm_num))
  refine ⟨h3, h1 1, ?_⟩
  rw [(h2 2 le_rfl).1 1, h3]
  norm_num

/-- **The easy problem must stay the easier one.** For two problems of weight $1/2$, a setting
failing them with probabilities $1/5$ and $0$ solves as much with one attempt as a setting failing
them with probabilities $1/10$ and $1/10$, namely $9/10$, but less with two attempts, $49/50$
against $99/100$: without the condition that the first setting fails the first problem at most as
often as the second problem, the conclusion fails. -/
theorem needs_easy_below_hard :
    twoProblems (1 / 2) (1 / 2) (1 / 10) (1 / 10) 1 = 9 / 10 ∧
      twoProblems (1 / 2) (1 / 2) (1 / 5) 0 1 = 9 / 10 ∧
      twoProblems (1 / 2) (1 / 2) (1 / 10) (1 / 10) 2 = 99 / 100 ∧
      twoProblems (1 / 2) (1 / 2) (1 / 5) 0 2 = 49 / 50 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [twoProblems]

end CSLibExtTest.MachineLearning.VerifiableRewards.BestSettingForAttempts
