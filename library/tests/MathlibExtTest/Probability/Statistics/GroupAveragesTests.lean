/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Statistics.GroupAverages
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Tests for the two averages of a test with groups of questions

* Groups of equal size: the two averages agree.
* One group: the two averages agree.
* Two groups of sizes `10` and `90`: the accuracies `(1, 2/9)` against `(1/2, 1/2)` are preferred
  by the average over groups and not by the average over questions.
* The example of two models tested with different group sizes.

Every hypothesis of the statements is proved.
-/

open Finset MathlibExt.Probability.FiniteProbability MathlibExt.Probability.Statistics.GroupAverages

namespace MathlibExtTest.Probability.Statistics.GroupAverages

/-- **Groups of equal size.** For three groups of $5$ questions each, the average over questions
of the accuracies $a$ equals their average over groups. -/
theorem equal_sizes (a : Fin 3 → ℝ) :
    questionMean (fun _ => 5) a = sampleMean a :=
  (difference_is_covariance (fun _ => 5) (by simp) a).2.2.1 fun _ _ => rfl

/-- **One group.** For one group of $n \ge 1$ questions with accuracy $a$, the average over
questions and the average over groups are both $a$. -/
theorem one_group {n : ℕ} (hn : 1 ≤ n) (a : ℝ) :
    questionMean (fun _ : Fin 1 => n) (fun _ => a) = a ∧ sampleMean (fun _ : Fin 1 => a) = a := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  constructor
  · simp [questionMean, hn']
  · simp [sampleMean_eq_sum_div]

/-- **Sizes $10$ and $90$.** For two groups of $10$ and $90$ questions, the accuracies $(1, 2/9)$
have the average over groups $11/18$, above the $1/2$ of the accuracies $(1/2, 1/2)$, and the
average over questions $3/10$, below their $1/2$. -/
theorem sizes_ten_and_ninety :
    sampleMean ![(1 : ℝ), 2 / 9] = 11 / 18 ∧ sampleMean ![(1 : ℝ) / 2, 1 / 2] = 1 / 2 ∧
      questionMean ![10, 90] ![(1 : ℝ), 2 / 9] = 3 / 10 ∧
      questionMean ![10, 90] ![(1 : ℝ) / 2, 1 / 2] = 1 / 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [sampleMean_eq_sum_div, questionMean, Fin.sum_univ_two] <;> norm_num

/-- **Different tests.** A model tested on $90$ questions of an easy group and $10$ of a hard one,
with the accuracies $9/10$ and $3/10$, has the average over questions $21/25$, above the $23/50$
of a model tested on $10$ and $90$ questions with the accuracies $1$ and $2/5$, although it is less
accurate in both groups; the averages over groups are $3/5$ and $7/10$. -/
theorem different_mixtures :
    questionMean ![90, 10] ![(9 : ℝ) / 10, 3 / 10] = 21 / 25 ∧
      questionMean ![10, 90] ![(1 : ℝ), 2 / 5] = 23 / 50 ∧
      sampleMean ![(9 : ℝ) / 10, 3 / 10] = 3 / 5 ∧ sampleMean ![(1 : ℝ), 2 / 5] = 7 / 10 := by
  obtain ⟨-, h1, h2, -, h3, h4, -⟩ := different_tests
  exact ⟨h1, h2, h3, h4⟩

end MathlibExtTest.Probability.Statistics.GroupAverages
