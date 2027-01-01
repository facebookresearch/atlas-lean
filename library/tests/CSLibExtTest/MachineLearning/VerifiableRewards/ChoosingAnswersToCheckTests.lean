/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.VerifiableRewards.ChoosingAnswersToCheck

/-!
# Tests for choosing which answers to check

* Two answers of weight `1/2`, rewards `1` and `0`, a judge that says `1/2` on both, the first
  answer checked with probability `1/2` and the second always: the estimate has mean `1/2` and
  variance `1/4 + 1/8 = 3/8`.
* An answer on which the judge makes no error and one on which its error is `1/2`, unit costs and
  `c = 1`: the first one is never checked, the second one with probability `1/2`, and the variance
  is `5/16`, at most that of checking every answer with probability `1/4`.
* Costs `1` and `4`, errors `1` and `1`, `c = 1`: the optimal probabilities are `1` and `1/2`, and
  the probabilities `1/2` and `5/8`, of the same budget, give a larger sum `9/5 ≥ 3/2`.
* Unit costs, errors `1` and `3`, weights `1/2`, budget `B = 1/2`: the optimal probabilities are
  `1/4` and `3/4`, with value `8`, against `10` for checking with probability `1/2`: the gain is
  `2`, the variance `1` of the error divided by `B`.
* Equal errors: nothing is gained over checking at random.
-/

namespace CSLibExtTest.MachineLearning.VerifiableRewards.ChoosingAnswersToCheck

open Finset MathlibExt.Probability.FiniteProbability Cslib.MachineLearning.VerifiableRewards

/-- Two answers: the estimate has mean `1/2` and variance `3/8`. -/
example :
    expectation (checkedLaw (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) id ![1 / 2, 1])
        (checkedEstimate id ![1, 0] (fun _ ↦ 1 / 2) ![1 / 2, 1]) = 1 / 2 ∧
      variance (checkedLaw (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) id ![1 / 2, 1])
        (checkedEstimate id ![1, 0] (fun _ ↦ 1 / 2) ![1 / 2, 1]) = 3 / 8 := by
  obtain ⟨h1, h2⟩ := checked_estimate_variance (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) id ![1, 0]
    (fun _ ↦ 1 / 2) ![1 / 2, 1] (fun a _ h ↦ by fin_cases a <;> norm_num at h)
  refine ⟨h1.trans ?_, h2.trans ?_⟩
  · simp [expectation, Fin.sum_univ_two]
  · simp [variance, expectation, Fin.sum_univ_two]
    norm_num

/-! ### An answer on which the judge makes no error -/

-- Three outcomes, of weights `1/2`, `1/4` and `1/4`: the answer `0` with reward `1`, and the answer
-- `1` with rewards `1` and `0`. The judge says `1` on the first answer and `1/2` on the second.
private noncomputable def w3 : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]
private def ans3 : Fin 3 → Fin 2 := ![0, 1, 1]
private noncomputable def R3 : Fin 3 → ℝ := ![1, 1, 0]
private noncomputable def j3 : Fin 2 → ℝ := ![1, 1 / 2]

private theorem w3_nonneg (ω : Fin 3) : 0 ≤ w3 ω := by fin_cases ω <;> norm_num [w3]

-- Both answers have weight `1/2`.
private theorem answerWeight_three (a : Fin 2) : answerWeight w3 ans3 a = 1 / 2 := by
  rw [answerWeight, Finset.sum_filter, Fin.sum_univ_three]
  fin_cases a
  · simp [w3, ans3]
  · simp [w3, ans3]; norm_num

-- The judge makes no error on the answer `0`, and its error on the answer `1` is `1/2`.
private theorem judgeError_three : judgeError w3 ans3 R3 j3 0 = 0 ∧
    judgeError w3 ans3 R3 j3 1 = 1 / 2 := by
  constructor
  · rw [judgeError, answerWeight_three, Finset.sum_filter, Fin.sum_univ_three]
    simp [w3, ans3, R3, j3]
  · rw [judgeError, answerWeight_three, show (1 / 2 : ℝ) = Real.sqrt ((1 / 2) ^ 2) by
      rw [Real.sqrt_sq (by norm_num)]]
    rw [Finset.sum_filter, Fin.sum_univ_three]
    congr 1
    simp [w3, ans3, R3, j3]
    norm_num

/-- With unit costs and `c = 1`, the optimal probabilities are `0` on the answer where the judge
makes no error and `1/2` on the other one; the estimate has variance `5/16`, the variance `3/16` of
the reward plus `1/8`, and checking every answer with probability `1/4`, for the same budget, does
not give a smaller variance. -/
example :
    variance (checkedLaw w3 ans3 fun a ↦ min 1 (1 * judgeError w3 ans3 R3 j3 a / Real.sqrt 1))
        (checkedEstimate ans3 R3 j3 fun a ↦
          min 1 (1 * judgeError w3 ans3 R3 j3 a / Real.sqrt 1)) = 5 / 16 ∧
      variance (checkedLaw w3 ans3 fun a ↦ min 1 (1 * judgeError w3 ans3 R3 j3 a / Real.sqrt 1))
          (checkedEstimate ans3 R3 j3 fun a ↦
            min 1 (1 * judgeError w3 ans3 R3 j3 a / Real.sqrt 1)) ≤
        variance (checkedLaw w3 ans3 fun _ ↦ 1 / 4) (checkedEstimate ans3 R3 j3 fun _ ↦ 1 / 4) := by
  obtain ⟨e0, e1⟩ := judgeError_three
  have h := checked_estimate_variance_min w3_nonneg ans3 R3 j3
  constructor
  · rw [(h.1 _ fun a ha ↦ ?_).2]
    · simp only [Fin.sum_univ_two, answerWeight_three, e0, e1]
      simp [variance, expectation, w3, R3, Fin.sum_univ_three]
      norm_num
    · fin_cases a
      · exact e0
      · exact absurd ha (by
          change min 1 (1 * judgeError w3 ans3 R3 j3 1 / Real.sqrt 1) ≠ 0
          rw [e1]; norm_num)
  · refine h.2 (fun _ ↦ 1) 1 (fun _ ↦ one_pos) one_pos (fun _ ↦ 1 / 4) (fun _ ↦ by norm_num)
      (fun _ ↦ by norm_num) (fun _ ha ↦ by norm_num at ha) ?_
    simp only [Fin.sum_univ_two, answerWeight_three, e0, e1]
    norm_num

/-! ### The sum of `P e² / p` -/

-- `√4 = 2`.
private theorem sqrt_eq_two : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Costs `1` and `4`, errors `1`, `c = 1`: the probabilities `1/2` and `5/8`, with the budget of
the optimal probabilities `1` and `1/2`, give a larger sum. -/
example : ∑ a, ![1 / 2, 1 / 2] a * ((fun _ : Fin 2 ↦ (1 : ℝ)) a ^ 2 /
      min 1 (1 * (fun _ : Fin 2 ↦ (1 : ℝ)) a / Real.sqrt (![1, 4] a))) ≤
    ∑ a, ![1 / 2, 1 / 2] a * ((fun _ : Fin 2 ↦ (1 : ℝ)) a ^ 2 / ![1 / 2, 5 / 8] a) := by
  refine (check_probabilities_optimal ![1 / 2, 1 / 2] (fun _ ↦ 1)
    (fun a ↦ by fin_cases a <;> norm_num) (fun _ ↦ zero_le_one)).1 ![1, 4] 1
    (fun a ↦ by fin_cases a <;> norm_num) one_pos ![1 / 2, 5 / 8]
    (fun a ↦ by fin_cases a <;> norm_num) (fun a ↦ by fin_cases a <;> norm_num)
    (fun a h ↦ by fin_cases a <;> norm_num at h) ?_
  simp [Fin.sum_univ_two, sqrt_eq_two]
  norm_num

/-- Unit costs, errors `1` and `3`, budget `1/2`: the optimal probabilities `1/4` and `3/4` have
value `8`, and the gain over checking with probability `1/2` is `2`. -/
example : ∑ a, ![1 / 2, 1 / 2] a * (![1, 3] a ^ 2 /
      ((1 / 2) * ![1, 3] a / ∑ b, ![1 / 2, 1 / 2] b * ![(1 : ℝ), 3] b)) = 8 ∧
    ∑ a, ![1 / 2, 1 / 2] a * (![1, 3] a ^ 2 / (1 / 2)) -
      ∑ a, ![1 / 2, 1 / 2] a * (![1, 3] a ^ 2 /
        ((1 / 2) * ![1, 3] a / ∑ b, ![1 / 2, 1 / 2] b * ![(1 : ℝ), 3] b)) = 2 := by
  have hM : ∑ b, ![1 / 2, 1 / 2] b * ![(1 : ℝ), 3] b = 2 := by
    simp [Fin.sum_univ_two]; norm_num
  obtain ⟨-, -, -, h4, h5⟩ := (check_probabilities_optimal ![1 / 2, 1 / 2] ![1, 3]
    (fun a ↦ by fin_cases a <;> norm_num) (fun a ↦ by fin_cases a <;> norm_num)).2 (1 / 2)
    (by norm_num) (by simp [Fin.sum_univ_two]; norm_num) (by rw [hM]; norm_num)
    (fun a ↦ by rw [hM]; fin_cases a <;> norm_num)
  refine ⟨h4.trans ?_, h5.trans ?_⟩
  · rw [hM]; norm_num
  · rw [hM]; simp [Fin.sum_univ_two]; norm_num

/-- Equal errors `2`, weights `1/3` and `2/3`, budget `1/2`: nothing is gained over checking at
random. -/
example : ∑ a, ![1 / 3, 2 / 3] a * ((2 : ℝ) ^ 2 / (1 / 2)) -
    ∑ a, ![1 / 3, 2 / 3] a * ((2 : ℝ) ^ 2 / ((1 / 2) * 2 / ∑ b, ![1 / 3, 2 / 3] b * 2)) = 0 := by
  have hP1 : ∑ b, ![(1 : ℝ) / 3, 2 / 3] b = 1 := by simp [Fin.sum_univ_two]; norm_num
  have hM : ∑ b, ![(1 : ℝ) / 3, 2 / 3] b * 2 = 2 := by rw [← Finset.sum_mul, hP1, one_mul]
  have h := ((check_probabilities_optimal ![1 / 3, 2 / 3] (fun _ ↦ (2 : ℝ))
    (fun a ↦ by fin_cases a <;> norm_num) (fun _ ↦ by norm_num)).2 (1 / 2) (by norm_num) hP1
    (by rw [hM]; norm_num) (fun _ ↦ by rw [hM]; norm_num)).2.2.2.2
  rw [h, hM]
  simp

end CSLibExtTest.MachineLearning.VerifiableRewards.ChoosingAnswersToCheck
