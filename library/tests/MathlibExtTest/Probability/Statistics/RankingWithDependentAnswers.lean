/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.RankingWithDependentAnswers
import Mathlib.Tactic

/-!
# Tests for ranking two models with dependent answers

* With accuracies $3/5$ and $1/2$ and $10$ questions, the chance that the second model is ranked
  first, a tie decided by a fair coin, is $(9/10)^{10}/2$ when the second model is right only where
  the first one is, and it is smaller with both right with probability $1/2$ than with $1/4$.
* With equal accuracies $2/3$ and $5$ questions it is $1/2$; with accuracies $3/5$, $1/2$ and one
  question it is $9/20$.
* With accuracies $3/4$ and $1/4$, a chance at most $1/100$ needs at least $6$ questions.
* The law with equal weights $1/4$ on the outcomes of one question has accuracies $1/2$ and $1/2$
  and both models right with probability $1/4$.

The fifth example assumes that both models are right with a probability $t \in [0, 1/4]$ and that
the chance is at most $1/100$; every other hypothesis is proved.
-/

namespace MathlibExtTest.RankingWithDependentAnswers

open MathlibExt.Probability.Statistics.RankingWithDependentAnswers

/-- With accuracies $3/5$ and $1/2$ and $10$ questions, the chance that the second model is ranked
first, a tie decided by a fair coin, is $(9/10)^{10}/2$ when the second model is right only where
the first one is. -/
example : secondAheadChance (jointLaw (3 / 5) (1 / 2) (1 / 2)) 10 = (9 / 10) ^ 10 / 2 := by
  rw [(secondAheadChance_ge 10 (3 / 5) (1 / 2)).1]
  norm_num

/-- With the same accuracies and $10$ questions, the chance is smaller when both models are right
with probability $1/2$ than with probability $1/4$. -/
example : secondAheadChance (jointLaw (3 / 5) (1 / 2) (1 / 2)) 10 <
    secondAheadChance (jointLaw (3 / 5) (1 / 2) (1 / 4)) 10 := by
  refine (antitoneOn_secondAheadChance 10 (3 / 5) (1 / 2)).2.1 (by norm_num) (by norm_num) ?_ ?_
    (by norm_num) <;> constructor <;> norm_num

/-- With equal accuracies $2/3$, both models right with probability $1/3$ and $5$ questions, the
chance is $1/2$. -/
example : secondAheadChance (jointLaw (2 / 3) (2 / 3) (1 / 3)) 5 = 1 / 2 :=
  (antitoneOn_secondAheadChance 5 (2 / 3) (2 / 3)).2.2 (1 / 3)

/-- With accuracies $3/5$ and $1/2$ and one question, the chance is $9/20$, here with both models
right with probability $1/5$. -/
example : secondAheadChance (jointLaw (3 / 5) (1 / 2) (1 / 5)) 1 = 9 / 20 := by
  rw [(secondAheadChance_ge 1 (3 / 5) (1 / 2)).2.1 (1 / 5) le_rfl]
  norm_num

/-- With accuracies $3/4$ and $1/4$ and both models right with probability $t \in [0, 1/4]$, a
chance at most $1/100$ needs at least $6$ questions. -/
example {n : ℕ} {t : ℝ} (ht : t ∈ Set.Icc 0 (1 / 4))
    (h : secondAheadChance (jointLaw (3 / 4) (1 / 4) t) n ≤ 1 / 100) : 6 ≤ n := by
  have hI : t ∈ Set.Icc (max 0 (3 / 4 + 1 / 4 - 1)) (1 / 4) := by
    norm_num
    exact ht
  have hb := ((secondAheadChance_ge n (3 / 4) (1 / 4)).2.2.1 (by norm_num) t hI).trans h
  by_contra hn
  have h5 : n ≤ 5 := by omega
  have hp : ((1 : ℝ) / 2) ^ 5 ≤ (1 / 2) ^ n := pow_le_pow_of_le_one (by norm_num) (by norm_num) h5
  norm_num at hb hp
  linarith

/-- The law with equal weights $1/4$ on the outcomes of one question is the law with accuracies
$1/2$ and $1/2$ and both models right with probability $1/4$. -/
example : (fun _ : Bool × Bool => (1 / 4 : ℝ)) = jointLaw (1 / 2) (1 / 2) (1 / 4) := by
  have h := eq_jointLaw (q := fun _ : Bool × Bool => (1 / 4 : ℝ)) (by simp)
  rw [h]
  norm_num

end MathlibExtTest.RankingWithDependentAnswers
