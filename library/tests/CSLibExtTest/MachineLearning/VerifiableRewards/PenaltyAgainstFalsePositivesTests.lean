/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.VerifiableRewards.PenaltyAgainstFalsePositives
import Mathlib.Tactic

/-!
# Tests for the penalty that gives the most right answers against a checker with false positives

* One right answer of reference probability $1/2$ accepted with rate $1/2$, a wrong answer of
  probability $1/100$ always accepted and a wrong answer of probability $49/100$ never accepted.
* At $\beta = 1/\log 49$ the mean acceptance is $1/2$ and the probability of a right answer is
  $25/32$; every other $\beta > 0$ gives less.
* The probability of a right answer tends to $1/2$ as $\beta \to \infty$ and to $0$ as
  $\beta \to 0$.

The example on the other penalties assumes $\beta > 0$ and $\beta \ne 1/\log 49$; every other
hypothesis is proved.
-/

namespace CSLibExtTest.PenaltyAgainstFalsePositives

open Filter Topology Real
open Cslib.MachineLearning.KLRegularizedReward

-- The reference law: a right answer, a hack and a plain wrong answer.
private noncomputable def q3 : PMF (Fin 3) :=
  PMF.ofFintype (fun i => ENNReal.ofReal (![1 / 2, 1 / 100, 49 / 100] i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => by fin_cases i <;> norm_num]
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    norm_num)

-- One prompt.
private noncomputable def πq : Unit → PMF (Fin 3) := fun _ => q3

-- The checker accepts the right answer with rate 1/2, the hack always, the wrong answer never.
private noncomputable def a3 : Unit × Fin 3 → ℝ := fun p => ![1 / 2, 1, 0] p.2

-- The reference probabilities as reals.
private lemma q3_toReal (i : Fin 3) : (πq () i).toReal = ![1 / 2, 1 / 100, 49 / 100] i := by
  simp only [πq, q3, PMF.ofFintype_apply]
  exact ENNReal.toReal_ofReal (by fin_cases i <;> norm_num)

-- The partition function.
private lemma partition_eq (b : ℝ) : partitionFunction a3 πq b () =
    1 / 2 * exp (1 / 2 / b) + 1 / 100 * exp (1 / b) + 49 / 100 := by
  simp [partitionFunction, Fin.sum_univ_three, q3_toReal, a3]

-- The policy at a penalty.
private lemma policy_eq (b : ℝ) (i : Fin 3) : (optimalPolicy a3 πq b () i).toReal =
    ![1 / 2, 1 / 100, 49 / 100] i * exp (![1 / 2, 1, 0] i / b) /
      (1 / 2 * exp (1 / 2 / b) + 1 / 100 * exp (1 / b) + 49 / 100) := by
  rw [optimalPolicy_toReal, partition_eq, q3_toReal]
  rfl

-- The two exponentials at the penalty `1 / log 49`.
private lemma exp_half : exp (1 / 2 / (1 / log 49)) = 7 := by
  rw [show (49 : ℝ) = 7 ^ 2 by norm_num, Real.log_pow, div_div_eq_mul_div, div_one]
  rw [show 1 / 2 * ((2 : ℕ) * log 7) = log 7 by push_cast; ring, exp_log (by norm_num)]

private lemma exp_one' : exp (1 / (1 / log 49)) = 49 := by
  rw [one_div_one_div, exp_log (by norm_num)]

-- The values at the penalty `1 / log 49`.
private lemma at_best :
    ∑ y, (optimalPolicy a3 πq (1 / log 49) () y).toReal * a3 ((), y) = 1 / 2 ∧
    ∑ y ∈ ({0} : Finset (Fin 3)), (optimalPolicy a3 πq (1 / log 49) () y).toReal = 25 / 32 := by
  simp only [Fin.sum_univ_three, Finset.sum_singleton, policy_eq, a3, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, zero_div,
    exp_zero, exp_half, exp_one']
  constructor <;> norm_num

/-- At $\beta = 1/\log 49$ the mean acceptance is $1/2$, the rate of the right answer, and the
probability of a right answer is $25/32$. -/
example : ∑ y, (optimalPolicy a3 πq (1 / log 49) () y).toReal * a3 ((), y) = 1 / 2 ∧
    ∑ y ∈ ({0} : Finset (Fin 3)), (optimalPolicy a3 πq (1 / log 49) () y).toReal = 25 / 32 :=
  at_best

/-- Every penalty $\beta > 0$ other than $1/\log 49$ gives a probability of a right answer below
$25/32$. -/
example (b : ℝ) (hb : 0 < b) (hne : b ≠ 1 / log 49) :
    ∑ y ∈ ({0} : Finset (Fin 3)), (optimalPolicy a3 πq b () y).toReal < 25 / 32 := by
  have hlog : 0 < log 49 := log_pos (by norm_num)
  obtain ⟨βs, hβs, -, huniq, -, -, -, hmax, -⟩ := exists_penalty_mean_acceptance_eq a3 πq ()
    {0} (c := 1 / 2) (fun i => by fin_cases i <;> simp [a3])
    (fun y hy => by rw [Finset.mem_singleton.1 hy]; simp [a3])
    ⟨0, Finset.mem_singleton_self 0, by simp [πq, q3, PMF.ofFintype_apply]⟩
    (by simp [Fin.sum_univ_three, q3_toReal, a3]; norm_num)
    ⟨1, by simp, by simp [πq, q3, PMF.ofFintype_apply], by norm_num [a3]⟩
  have hβ : 1 / log 49 = βs := huniq _ (by positivity) at_best.1
  rw [← at_best.2, hβ]
  exact hmax b hb (hβ ▸ hne)

/-- As $\beta \to \infty$ the probability of a right answer tends to its reference value $1/2$. -/
example : Tendsto (fun b => ∑ y ∈ ({0} : Finset (Fin 3)), (optimalPolicy a3 πq b () y).toReal)
    atTop (𝓝 (1 / 2)) := by
  have h := Cslib.MachineLearning.VerifiableRewards.tendsto_optimalPolicy_atTop a3 πq () 0
  rw [q3_toReal] at h
  simpa using h

/-- As $\beta \to 0$ the probability of a right answer tends to $0$. -/
example : Tendsto (fun b => ∑ y ∈ ({0} : Finset (Fin 3)), (optimalPolicy a3 πq b () y).toReal)
    (𝓝[>] 0) (𝓝 0) := by
  have hE : Tendsto (fun b : ℝ => exp (1 / 2 / b)) (𝓝[>] 0) atTop := by
    have h := (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
    exact tendsto_exp_atTop.comp (h.congr fun b => (div_eq_mul_inv _ _).symm)
  have hup : Tendsto (fun b : ℝ => 50 / exp (1 / 2 / b)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atTop hE
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun b => ?_)
    (fun b => ?_)
  · exact Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  · simp only [Finset.sum_singleton, policy_eq, Matrix.cons_val_zero]
    have hu := exp_pos (1 / 2 / b)
    have hsq : exp (1 / b) = exp (1 / 2 / b) ^ 2 := by
      rw [← exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [hsq, div_le_div_iff₀ (by positivity) hu]
    nlinarith [sq_nonneg (exp (1 / 2 / b)), exp_pos (1 / 2 / b)]

end CSLibExtTest.PenaltyAgainstFalsePositives
