/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Sampling.IndependenceMetropolis
import Mathlib.Tactic

/-!
# Tests for the independence Metropolis chain for the KL-regularized optimal policy

* A right answer of reference probability $1/5$ and a wrong answer of probability $4/5$, with
  $\beta = 1/\log 2$: the acceptance probability of rejection sampling is $\alpha = 3/5$ and the
  optimal policy gives the right answer the probability $1/3$.
* From the wrong answer, the probability of a right answer after $n$ steps is $(1/3)(1 - (2/5)^n)$,
  which is $7/25$ for $n = 2$.
* From the right answer, the total variation distance after $n$ steps is $(2/3)(2/5)^n$.

Every hypothesis is proved.
-/

namespace CSLibExtTest.IndependenceMetropolis

open Real Finset
open Cslib.MachineLearning.KLRegularizedReward Cslib.MachineLearning.Sampling
  MathlibExt.Probability.MarkovMixing

-- The reference law: a right answer of probability 1/5 and a wrong answer of probability 4/5.
private noncomputable def q2 : PMF (Fin 2) :=
  PMF.ofFintype (fun i => ENNReal.ofReal (![1 / 5, 4 / 5] i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => by fin_cases i <;> norm_num]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num)

-- One prompt.
private noncomputable def πq : Unit → PMF (Fin 2) := fun _ => q2

-- The verifier accepts the first answer only.
private noncomputable def r2 : Unit × Fin 2 → ℝ := fun p => ![1, 0] p.2

-- The reference probabilities as reals.
private lemma q2_toReal (i : Fin 2) : (πq () i).toReal = ![1 / 5, 4 / 5] i := by
  simp only [πq, q2, PMF.ofFintype_apply]
  exact ENNReal.toReal_ofReal (by fin_cases i <;> norm_num)

-- Every answer has positive reference probability.
private lemma q2_ne (i : Fin 2) : πq () i ≠ 0 := by
  simp only [πq, q2, PMF.ofFintype_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le]
  fin_cases i <;> norm_num

-- The rewards are binary.
private lemma r2_binary (i : Fin 2) : r2 ((), i) = 0 ∨ r2 ((), i) = 1 := by
  fin_cases i <;> simp [r2]

-- The penalty `1 / log 2`.
private lemma hβ : (0 : ℝ) < 1 / log 2 := by
  have := log_pos (by norm_num : (1 : ℝ) < 2)
  positivity

-- The right answers.
private lemma right_eq : univ.filter (fun y => r2 ((), y) = 1) = {0} := by
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  fin_cases y <;> simp [r2]

-- The acceptance rate of rejection sampling is `3 / 5`.
private lemma alpha_eq :
    ∑ y', (πq () y').toReal * exp ((r2 ((), y') - 1) / (1 / log 2)) = 3 / 5 := by
  simp only [Fin.sum_univ_two, q2_toReal, r2, Matrix.cons_val_zero, Matrix.cons_val_one,
    sub_self, zero_div, exp_zero]
  rw [show ((0 : ℝ) - 1) / (1 / log 2) = -log 2 by rw [one_div, div_inv_eq_mul]; ring, exp_neg,
    exp_log (by norm_num)]
  norm_num

-- The optimal policy gives the right answer probability `1 / 3`.
private lemma pol_zero : (optimalPolicy r2 πq (1 / log 2) () 0).toReal = 1 / 3 := by
  rw [optimalPolicy_toReal, partitionFunction]
  simp only [Fin.sum_univ_two, q2_toReal, r2, Matrix.cons_val_zero, Matrix.cons_val_one,
    zero_div, exp_zero, one_div_one_div, exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_num

/-- From the wrong answer, the probability of a right answer after $n$ steps is
$(1/3)(1 - (2/5)^n)$. -/
example (n : ℕ) :
    ∑ y ∈ univ.filter (fun y => r2 ((), y) = 1),
        (mhMatrix (optimalPolicy r2 πq (1 / log 2) ()) (fun _ => πq ()) ^ n) 1 y =
      1 / 3 * (1 - (2 / 5) ^ n) := by
  rw [success_indepMH_pow_of_binary r2 πq hβ () q2_ne r2_binary n 1, alpha_eq, right_eq,
    sum_singleton, pol_zero]
  simp [r2]
  ring

/-- After two steps from the wrong answer, the probability of a right answer is $7/25$. -/
example :
    ∑ y ∈ univ.filter (fun y => r2 ((), y) = 1),
        (mhMatrix (optimalPolicy r2 πq (1 / log 2) ()) (fun _ => πq ()) ^ 2) 1 y = 7 / 25 := by
  rw [success_indepMH_pow_of_binary r2 πq hβ () q2_ne r2_binary 2 1, alpha_eq, right_eq,
    sum_singleton, pol_zero]
  simp [r2]
  norm_num

/-- From the right answer, the best one, the total variation distance after $n$ steps is exactly
$(2/3)(2/5)^n$. -/
example (n : ℕ) :
    tvDist (fun y => (mhMatrix (optimalPolicy r2 πq (1 / log 2) ()) (fun _ => πq ()) ^ n) 0 y)
        (fun y => (optimalPolicy r2 πq (1 / log 2) () y).toReal) =
      2 / 3 * (2 / 5) ^ n := by
  rw [tvDist_indepMH_pow_of_best r2 πq hβ () q2_ne (M := 1)
    (fun y => by rcases r2_binary y with h | h <;> linarith) (by simp [r2]) n, alpha_eq, pol_zero]
  ring

end CSLibExtTest.IndependenceMetropolis
