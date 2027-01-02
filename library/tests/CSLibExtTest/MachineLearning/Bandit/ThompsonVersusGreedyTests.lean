/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Bandit.ThompsonVersusGreedy
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for Thompson sampling against greedy play

* With no round both expected numbers are $0$.
* For $p = 3/4$, after one reward $1$ from arm true the posterior that arm true is the arm of
  probability $p$ is $3/4$.
* For $p = 3/4$, over three rounds the expected number of plays of the arm other than the arm of
  probability $p$ is $1$ under greedy play and $47/40$ under Thompson sampling.

The first example holds for every $p$ and every policy, taken as variables; the others have no
hypothesis.
-/

namespace CSLibExtTest.MachineLearning.Bandit.ThompsonVersusGreedy

open Finset Cslib.MachineLearning.Bandit.ThompsonVersusGreedy

/-- With no round both expected numbers are $0$. -/
example (p : ℝ) (φ : List (Bool × Bool) → ℝ) : bayesWrongPlays p φ 0 = 0 := by
  simp [bayesWrongPlays, wrongPlays]

/-- For $p = 3/4$, after one reward $1$ from arm true the posterior is $3/4$. -/
example : posterior (3 / 4) [(true, true)] = 3 / 4 := by
  norm_num [posterior, MathlibExt.Probability.Statistics.Bayesian.finitePosterior,
    MathlibExt.Probability.Statistics.Bayesian.finiteEvidence,
    MathlibExt.Probability.Statistics.Bayesian.batchLikelihood, roundLikelihood, Fintype.sum_bool]

-- a sum over the reward sequences of `t + 1` rounds
private lemma sum_fun_succ (n : ℕ) (F : (Fin (n + 1) → Bool) → ℝ) :
    ∑ e, F e = ∑ c : Bool, ∑ e' : Fin n → Bool, F (Fin.cons c e') := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => Bool) _ _ fun _ => rfl).symm

-- the Bayes count over three rounds from the chances of the rounds
private lemma bayes_three (p : ℝ) (φ : List (Bool × Bool) → ℝ) :
    bayesWrongPlays p φ 3 = (bayesWrongPlays p φ 1 - bayesWrongPlays p φ 0) +
      (bayesWrongPlays p φ 2 - bayesWrongPlays p φ 1) +
      (bayesWrongPlays p φ 3 - bayesWrongPlays p φ 2) + bayesWrongPlays p φ 0 := by
  ring

/-- For $p = 3/4$, over three rounds the expected number of plays of the arm other than the arm of
probability $p$ is $1$ under greedy play and $47/40$ under Thompson sampling. -/
example : bayesWrongPlays (3 / 4) (greedy (3 / 4)) 3 = 1 ∧
    bayesWrongPlays (3 / 4) (posterior (3 / 4)) 3 = 47 / 40 := by
  obtain ⟨hG, hT, -, -⟩ := bayesWrongPlays_greedy_le_thompson (p := 3 / 4) (by norm_num)
    (by norm_num)
  have h0 : ∀ φ, bayesWrongPlays (3 / 4) φ 0 = 0 := fun φ => by
    simp [bayesWrongPlays, wrongPlays]
  refine ⟨?_, ?_⟩
  · rw [bayes_three, hG 0, hG 1, hG 2, h0]
    simp only [posteriorMean, sum_fun_succ, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Fintype.sum_bool, univ_unique, Fin.prod_univ_zero]
    norm_num
  · rw [bayes_three, hT 0, hT 1, hT 2, h0]
    simp only [posteriorMean, sum_fun_succ, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Fintype.sum_bool, univ_unique, Fin.prod_univ_zero]
    norm_num

end CSLibExtTest.MachineLearning.Bandit.ThompsonVersusGreedy
