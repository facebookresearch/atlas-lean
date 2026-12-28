/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.SuccessRateOfStoppedAttempts
import Mathlib.Tactic.NormNum

/-!
# Tests for success rates of attempts stopped at the first success

* a question with success probability `1`: the mean success, the mean number of attempts and the
  mean share are `1` for every cap at least `1`.
* one attempt per question: the ratio of the means and the weighted mean of the expected shares are
  both the mean success probability.
* equal success probabilities: the ratio of the mean successes to the mean attempts is that
  probability for every cap at least `2`.
* two questions with the success probabilities `9/10` and `1/10` and the cap `2`.

The general tests derive their conclusions under the stated hypotheses; the two-question example
uses the explicit probabilities and weights of the last theorem of the module.
-/

open Finset MathlibExt.Probability.SuccessRateOfStoppedAttempts

namespace MathlibExtTest.Probability.SuccessRateOfStoppedAttempts

/-- **Questions always answered right.** For questions with the success probability $1$, every
cap $m \ge 1$ gives one right answer in one attempt: the mean success, the mean number of attempts
and the mean share of right answers among the attempts are all $1$. -/
theorem always_right {m : ℕ} (hm : 1 ≤ m) :
    stoppedMean 1 m (success m) = 1 ∧ stoppedMean 1 m (attempts m) = 1 ∧
      stoppedMean 1 m (fun j => success m j / attempts m j) = 1 := by
  obtain ⟨h1, h2, h3, -⟩ := one_question 1 m
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  refine ⟨by rw [h1]; simp, by rw [h2, sum_range_succ']; simp, by rw [h3, sum_range_succ']; simp⟩

/-- **One attempt.** For finitely many questions with weights $\omega \ge 0$ of sum $1$ and success
probabilities $0 < p \le 1$: with one attempt, the ratio of the mean successes to the mean attempts
and the weighted mean of the expected individual shares both equal $\sum \omega p$. -/
theorem one_attempt {ι : Type*} [Fintype ι] {ω p : ι → ℝ} (hω : ∀ x, 0 ≤ ω x)
    (hω1 : ∑ x, ω x = 1) (hp0 : ∀ x, 0 < p x) (hp1 : ∀ x, p x ≤ 1) :
    (∑ x, ω x * stoppedMean (p x) 1 (success 1)) /
        ∑ x, ω x * stoppedMean (p x) 1 (attempts 1) = ∑ x, ω x * p x ∧
      ∑ x, ω x * stoppedMean (p x) 1 (fun j => success 1 j / attempts 1 j) =
        ∑ x, ω x * p x :=
  ⟨(ratio_of_means hω hω1 hp0 hp1).2.1, (mean_of_fractions hω hp0 hp1).1⟩

/-- **Equal success probabilities.** For finitely many questions with weights $\omega \ge 0$ of sum
$1$ and a common success probability $0 < c \le 1$, the ratio of the mean successes to the mean
attempts equals $c$ for every cap $m \ge 2$. -/
theorem equal_probabilities {ι : Type*} [Fintype ι] {ω : ι → ℝ} (hω : ∀ x, 0 ≤ ω x)
    (hω1 : ∑ x, ω x = 1) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) {m : ℕ} (hm : 2 ≤ m) :
    (∑ x, ω x * stoppedMean c m (success m)) / ∑ x, ω x * stoppedMean c m (attempts m) = c := by
  have h := ((ratio_of_means (p := fun _ => c) hω hω1 (fun _ => hc0) (fun _ => hc1)).2.2.2.2 m
    hm).2 fun _ _ _ _ => rfl
  simp only at h
  rw [h, ← sum_mul, hω1, one_mul]

/-- **Two questions with the cap $2$.** For two questions of weight $1/2$ with the success
probabilities $9/10$ and $1/10$, the mean success probability is $1/2$, while with at most two
attempts the ratio of the mean successes to the mean attempts is $59/150$ and the average of the
mean individual shares is $109/200$. -/
theorem two_questions_cap_two :
    (1 / 2 : ℝ) * (9 / 10) + 1 / 2 * (1 / 10) = 1 / 2 ∧
      (1 / 2 * stoppedMean (9 / 10) 2 (success 2) + 1 / 2 * stoppedMean (1 / 10) 2 (success 2)) /
          (1 / 2 * stoppedMean (9 / 10) 2 (attempts 2) +
            1 / 2 * stoppedMean (1 / 10) 2 (attempts 2)) = 59 / 150 ∧
      1 / 2 * stoppedMean (9 / 10) 2 (fun j => success 2 j / attempts 2 j) +
          1 / 2 * stoppedMean (1 / 10) 2 (fun j => success 2 j / attempts 2 j) = 109 / 200 := by
  obtain ⟨h1, h2, h3, -, -⟩ := two_questions
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2 h3
  exact ⟨by norm_num, h2, h3⟩

end MathlibExtTest.Probability.SuccessRateOfStoppedAttempts
