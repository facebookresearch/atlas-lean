/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.JudgeAssistedMean
import Mathlib.Tactic

/-!
# Judge-assisted means: tests

* Two equally likely answers with labels `0, 1` and judge scores `1/4, 3/4`, and `n = N = 2`:
  `Var Y = 1/4`, `Var f = 1/16`, `Cov(Y, f) = 1/8`; the labels alone give `1/8`, the weight `1`
  gives `1/16`, and the best weight `λ* = 1` gives `1/16` as well.
* A judge equal to the label, with `n = N = 2`: `λ* = 1/2` and the variance drops from `Var Y/2`
  to `Var Y/4`.
* A constant judge: every weight gives the variance `Var Y/n`, and the best weight is not unique.
* A judge that hurts at the weight `1`: the labels `0, 1` with the scores `1, 0`.
-/

namespace CSLibExtTest.MachineLearning.JudgeAssistedMeanTests

open Finset MathlibExt.Probability.FiniteProbability Cslib.MachineLearning.JudgeAssistedMean

-- Two equally likely answers.
private noncomputable def half : Fin 2 → ℝ := fun _ ↦ 1 / 2

-- The labels `0, 1`.
private def lab : Fin 2 → ℝ := ![0, 1]

-- The judge scores `1/4, 3/4`.
private noncomputable def jud : Fin 2 → ℝ := ![1 / 4, 3 / 4]

private theorem values : variance half lab = 1 / 4 ∧ variance half jud = 1 / 16 ∧
    covariance half lab jud = 1 / 8 := by
  simp [variance, covariance, expectation, Fin.sum_univ_two, half, lab, jud]
  norm_num

example : judgeVariance 2 2 half lab jud 0 = 1 / 8 ∧ judgeVariance 2 2 half lab jud 1 = 1 / 16 := by
  simp only [judgeVariance, values.1, values.2.1, values.2.2]
  norm_num

example : covariance half lab jud / ((1 + ((2 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) * variance half jud) = 1 ∧
    judgeVariance 2 2 half lab jud
        (covariance half lab jud / ((1 + ((2 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) * variance half jud)) =
      1 / 16 := by
  rw [(judgeVariance_optimal (n := 2) (N := 2) (by norm_num) half lab jud
    (by rw [values.2.1]; norm_num)).2.2.1, values.1, values.2.1, values.2.2]
  constructor <;> norm_num

/-! ### A judge equal to the label -/

example : judgeVariance 2 2 half lab lab
      (covariance half lab lab / ((1 + ((2 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) * variance half lab)) =
    variance half lab / 4 := by
  have h : variance half lab = 1 / 4 := values.1
  rw [(judgeVariance_optimal (n := 2) (N := 2) (by norm_num) half lab lab
    (by rw [h]; norm_num)).2.2.1, covariance_self, h]
  norm_num

/-! ### A constant judge -/

example (n N : ℕ) (lam : ℝ) :
    judgeVariance n N half lab (fun _ ↦ 1 / 2) lam = variance half lab / n := by
  simp [judgeVariance, variance, covariance, expectation, Fin.sum_univ_two, half]

/-! ### A judge that hurts at the weight `1` -/

-- The judge scores `1, 0`.
private def bad : Fin 2 → ℝ := ![1, 0]

example : judgeVariance 2 2 half lab bad 0 < judgeVariance 2 2 half lab bad 1 := by
  rw [((sum_prod_mul_judgeEstimate (n := 2) (N := 2) (by norm_num) (by norm_num)
    (p := half) (by simp [half]) lab bad 1).2.2.2.2)]
  simp [variance, covariance, expectation, Fin.sum_univ_two, half, lab, bad]
  norm_num

end CSLibExtTest.MachineLearning.JudgeAssistedMeanTests
