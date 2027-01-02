/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.VerifiableRewards.AttemptsUntilRight
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the mean number of attempts until the right answer

* One answer: every quantity is `1`.
* Three equally likely answers: every law of the power family is the uniform law, and the mean
  number of attempts is `3`.
* Two answers of probabilities `4/5` and `1/5`: the mean number of attempts is `9/5` at inverse
  temperature `1/2`, `2` at `1` and `17/4` at `2`; the law `(2/3, 1/3)` is the only one that
  attains `9/5`; trying each
  answer once takes `6/5` attempts on average, and `(∑ √p)² = 9/5` equals the upper bound, since
  `p_i (i + 1)²` is constant.
* An impossible answer: for the belief `(1, 0)` the bound is `1`, and no law `q > 0` attains it.
* Ten answers, one of probability `9/10` and nine of probability `1/90`: the mean number of
  attempts is `10` with the belief, `18/5` with the best law, and trying each answer once in the
  order of decreasing belief takes `3/2` attempts on average.

The hypotheses are proved for the beliefs above; two tests are about every law `q > 0` on two
answers.
-/

open Finset Cslib.MachineLearning.AttemptsUntilRight

namespace CSLibExtTest.MachineLearning.AttemptsUntilRight

/-! ### One answer -/

/-- **One answer.** With one answer the mean number of attempts, its lower bound and the mean
number of attempts without repetition are all `1`. -/
theorem one_answer :
    meanAttempts ![(1 : ℝ)] ![1] = 1 ∧ (∑ y, √((![(1 : ℝ)] : Fin 1 → ℝ) y)) ^ 2 = 1 ∧
      ∑ i : Fin 1, ((i : ℝ) + 1) * (![(1 : ℝ)] : Fin 1 → ℝ) i = 1 := by
  refine ⟨by simp [meanAttempts], by simp, by simp⟩

/-! ### Equally likely answers -/

/-- **Three equally likely answers.** Every law of the power family is the uniform law, with
`3` attempts on average. -/
theorem uniform_answers (β : ℝ) :
    powerLaw (fun _ : Fin 3 => (1 / 3 : ℝ)) β = (fun _ => 1 / 3) ∧
      meanAttempts (fun _ : Fin 3 => (1 / 3 : ℝ)) (powerLaw (fun _ => 1 / 3) β) = 3 := by
  have h : powerLaw (fun _ : Fin 3 => (1 / 3 : ℝ)) β = (fun _ => 1 / 3) := by
    funext y
    have hpos : (0 : ℝ) < (1 / 3) ^ β := Real.rpow_pos_of_pos (by norm_num) β
    simp only [powerLaw, Convexity.StdSimplex.normalizeWeightsOrZero_eq_div, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
    norm_num
  refine ⟨h, ?_⟩
  rw [h]
  simp [meanAttempts]

/-! ### Two answers -/

/-- The belief `(4/5, 1/5)`. -/
noncomputable def twoAnswers : Fin 2 → ℝ := ![4 / 5, 1 / 5]

/-- The belief `(4/5, 1/5)` is positive. -/
theorem twoAnswers_pos (y : Fin 2) : 0 < twoAnswers y := by
  fin_cases y <;> norm_num [twoAnswers]

/-- `√(4/5) + √(1/5) = 3 √(1/5)`. -/
theorem sqrt_twoAnswers : (∑ y, √(twoAnswers y)) ^ 2 = 9 / 5 := by
  have h : √(4 / 5 : ℝ) = 2 * √(1 / 5) := by
    rw [show (4 / 5 : ℝ) = 2 ^ 2 * (1 / 5) by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  simp only [twoAnswers, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, h]
  rw [show (2 * √(1 / 5 : ℝ) + √(1 / 5)) ^ 2 = 9 * √(1 / 5 : ℝ) ^ 2 by ring,
    Real.sq_sqrt (by norm_num)]
  norm_num

/-- **Two answers, power laws.** The mean number of attempts is `9/5` at inverse temperature
`1/2`, `2` at `1` and `17/4` at `2`. -/
theorem two_answers_powerLaw :
    meanAttempts twoAnswers (powerLaw twoAnswers (1 / 2)) = 9 / 5 ∧
      meanAttempts twoAnswers (powerLaw twoAnswers 1) = 2 ∧
      meanAttempts twoAnswers (powerLaw twoAnswers 2) = 17 / 4 := by
  obtain ⟨-, hform, -, -, hhalf, hlaw⟩ := powerLaw_attempts twoAnswers_pos
  obtain ⟨-, -, hE1, -, -⟩ := hlaw (by norm_num [twoAnswers, Fin.sum_univ_two])
  refine ⟨by rw [hhalf, sqrt_twoAnswers], by rw [hE1]; norm_num, ?_⟩
  rw [hform, show (1 : ℝ) - 2 = -1 by norm_num]
  simp only [twoAnswers, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Real.rpow_neg_one, Real.rpow_two]
  norm_num

/-- **Two answers, the best law.** The law `(2/3, 1/3)`, proportional to `√p`, attains the lower
bound `9/5`. -/
theorem two_answers_best :
    meanAttempts twoAnswers ![2 / 3, 1 / 3] = 9 / 5 ∧
      meanAttempts twoAnswers ![2 / 3, 1 / 3] = (∑ y, √(twoAnswers y)) ^ 2 := by
  have h : meanAttempts twoAnswers ![2 / 3, 1 / 3] = 9 / 5 := by
    simp only [meanAttempts, twoAnswers, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  exact ⟨h, by rw [h, sqrt_twoAnswers]⟩

/-- **Two answers, only the best law attains the bound.** A law `q > 0` on two answers takes `9/5`
attempts on average for the belief `(4/5, 1/5)` exactly when it is `(2/3, 1/3)`, and every such law
takes at least `9/5`. -/
theorem two_answers_unique {q : Fin 2 → ℝ} (hq : ∀ y, 0 < q y) (hq1 : ∑ y, q y = 1) :
    9 / 5 ≤ meanAttempts twoAnswers q ∧
      (meanAttempts twoAnswers q = 9 / 5 ↔ q = ![2 / 3, 1 / 3]) := by
  have hb : ∀ y, 0 < (![2 / 3, 1 / 3] : Fin 2 → ℝ) y := fun y => by fin_cases y <;> norm_num
  have hb1 : ∑ y, (![2 / 3, 1 / 3] : Fin 2 → ℝ) y = 1 := by norm_num [Fin.sum_univ_two]
  have h0 : twoAnswers ≠ 0 := fun h => (twoAnswers_pos 0).ne' (congrFun h 0)
  have hbest := ((meanAttempts_best hb hb1).2.2 (fun y => (twoAnswers_pos y).le) h0).1
    two_answers_best.2
  obtain ⟨-, hle, heq⟩ := meanAttempts_best (p := twoAnswers) hq hq1
  rw [sqrt_twoAnswers] at hle heq
  refine ⟨hle fun y => (twoAnswers_pos y).le, (heq (fun y => (twoAnswers_pos y).le) h0).trans ?_⟩
  exact ⟨fun h => funext fun y => (h y).trans (hbest y).symm, fun h y => h ▸ hbest y⟩

/-- **An impossible answer.** For the belief `(1, 0)` the bound is `1`, and every law `q > 0` takes
more than one attempt on average: the bound is not attained. -/
theorem impossible_answer {q : Fin 2 → ℝ} (hq : ∀ y, 0 < q y) (hq1 : ∑ y, q y = 1) :
    (∑ y, √((![1, 0] : Fin 2 → ℝ) y)) ^ 2 = 1 ∧ 1 < meanAttempts ![1, 0] q := by
  have hS : (∑ y, √((![1, 0] : Fin 2 → ℝ) y)) = 1 := by simp [Fin.sum_univ_two]
  have hp : ∀ y, 0 ≤ (![1, 0] : Fin 2 → ℝ) y := fun y => by fin_cases y <;> norm_num
  obtain ⟨-, hle, heq⟩ := meanAttempts_best (p := ![1, 0]) hq hq1
  have hle := hle hp
  have heq := heq hp fun h => one_ne_zero (congrFun h 0)
  rw [hS] at hle heq
  refine ⟨by rw [hS, one_pow], lt_of_le_of_ne (by simpa using hle) fun h => ?_⟩
  have h1 := heq.1 (by rw [← h, one_pow]) 1
  have h2 := hq 1
  rw [h1] at h2
  simp at h2

/-- **Two answers, trying each answer once.** It takes `6/5` attempts on average, and the
upper bound `(1 + 1/2) · 6/5 = 9/5` is attained, since `p_i (i + 1)²` is constant. -/
theorem two_answers_memory :
    ∑ i : Fin 2, ((i : ℝ) + 1) * twoAnswers i = 6 / 5 ∧
      (∑ i, √(twoAnswers i)) ^ 2 =
        (∑ i : Fin 2, 1 / ((i : ℝ) + 1)) * ∑ i : Fin 2, ((i : ℝ) + 1) * twoAnswers i := by
  obtain ⟨-, -, -, -, -, heq⟩ := memory_bounds (p := twoAnswers)
  refine ⟨?_, heq (fun i => (twoAnswers_pos i).le) fun i j => ?_⟩
  · simp only [twoAnswers, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    norm_num
  · fin_cases i <;> fin_cases j <;> norm_num [twoAnswers]

/-! ### Ten answers -/

/-- The belief with probability `9/10` on the first of ten answers and `1/90` on each other. -/
noncomputable def tenAnswers : Fin 10 → ℝ := fun i => if i = 0 then 9 / 10 else 1 / 90

/-- The belief on ten answers is positive. -/
theorem tenAnswers_pos (i : Fin 10) : 0 < tenAnswers i := by
  unfold tenAnswers
  split_ifs <;> norm_num

/-- The belief on ten answers sums to `1`. -/
theorem tenAnswers_sum : ∑ i, tenAnswers i = 1 := by
  simp [tenAnswers, Fin.sum_univ_succ]
  norm_num

/-- **Ten answers.** With the belief itself the mean number of attempts is `10`, with the best law
`18/5`, and trying each answer once in the order of decreasing belief takes `3/2` attempts on
average. -/
theorem ten_answers :
    meanAttempts tenAnswers (powerLaw tenAnswers 1) = 10 ∧
      meanAttempts tenAnswers (powerLaw tenAnswers (1 / 2)) = 18 / 5 ∧
      ∑ i : Fin 10, ((i : ℝ) + 1) * tenAnswers i = 3 / 2 := by
  obtain ⟨-, -, -, -, hhalf, hlaw⟩ := powerLaw_attempts tenAnswers_pos
  obtain ⟨-, -, hE1, -, -⟩ := hlaw tenAnswers_sum
  refine ⟨by rw [hE1]; norm_num, ?_, ?_⟩
  · rw [hhalf]
    have h : √(1 / 90 : ℝ) = √(9 / 10) / 9 := by
      rw [show (1 / 90 : ℝ) = (9 / 10) / 9 ^ 2 by norm_num, Real.sqrt_div' _ (by norm_num),
        Real.sqrt_sq (by norm_num)]
    simp only [tenAnswers, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_ne_zero, ↓reduceIte,
      h]
    simp only [add_zero]
    rw [show (√(9 / 10 : ℝ) + (√(9 / 10) / 9 + (√(9 / 10) / 9 + (√(9 / 10) / 9 +
      (√(9 / 10) / 9 + (√(9 / 10) / 9 + (√(9 / 10) / 9 + (√(9 / 10) / 9 + (√(9 / 10) / 9 +
      √(9 / 10) / 9))))))))) ^ 2 = 4 * √(9 / 10 : ℝ) ^ 2 by ring, Real.sq_sqrt (by norm_num)]
    norm_num
  · simp [tenAnswers, Fin.sum_univ_succ]
    norm_num

end CSLibExtTest.MachineLearning.AttemptsUntilRight
