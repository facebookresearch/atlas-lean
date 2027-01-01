/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.TimeSeries.RepeatedPasses
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open Filter Topology Finset MeasureTheory ProbabilityTheory
open MathlibExt.Probability.TimeSeries.RepeatedPasses

namespace MathlibExtTest.Probability.TimeSeries.RepeatedPasses

-- The run of the passes from a start `x₀`.
noncomputable def passRun (a : ℝ) (n : ℕ) (y : ℕ → ℝ) (x₀ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | t + 1 => passRun a n y x₀ t + a * (y (t % n) - passRun a n y x₀ t)

-- It is a run.
theorem isRepeatedPass_passRun (a : ℝ) (n : ℕ) (y : ℕ → ℝ) (x₀ : ℝ) :
    IsRepeatedPass a n y (passRun a n y x₀) := fun _ ↦ rfl

/-! ## One sample -/

-- With one sample its weight is `1`, for every step `0 < a < 1`.
example (a : ℝ) (ha : 0 < a) (ha1 : a < 1) : passWeight a 1 0 = 1 := by
  have h := (repeatedPass_weightedMean ha ha1 one_pos).2.2.2.1
  simpa using h

-- With one sample the limit is the sample and the squared weights sum to `1`.
example (a : ℝ) (ha : 0 < a) (ha1 : a < 1) (y : ℕ → ℝ) (x₀ : ℝ) :
    Tendsto (fun K ↦ passRun a 1 y x₀ (K * 1)) atTop (𝓝 (passWeight a 1 0 * y 0)) ∧
      passWeight a 1 0 ^ 2 = 1 := by
  obtain ⟨-, hlim, -, hsum, -, -, -, -, heq⟩ := repeatedPass_weightedMean ha ha1 one_pos
  refine ⟨by simpa using hlim y _ (isRepeatedPass_passRun a 1 y x₀), ?_⟩
  simpa using heq.mpr rfl

/-! ## Two samples with `a = 1/2`: weights `1/3` and `2/3` -/

-- The weights.
theorem passWeight_half_two : passWeight (1 / 2) 2 0 = 1 / 3 ∧ passWeight (1 / 2) 2 1 = 2 / 3 := by
  constructor <;> norm_num [passWeight]

-- The squared weights sum to `5/9`.
theorem sum_sq_passWeight_half_two : ∑ i ∈ range 2, passWeight (1 / 2) 2 i ^ 2 = 5 / 9 := by
  rw [sum_range_succ, sum_range_one, passWeight_half_two.1, passWeight_half_two.2]
  norm_num

-- The closed form agrees: `a (1 + q²) / ((2 - a)(1 - q²)) = 5/9`.
example : (1 / 2 : ℝ) * (1 + (1 - 1 / 2) ^ 2) / ((2 - 1 / 2) * (1 - (1 - 1 / 2) ^ 2)) = 5 / 9 := by
  norm_num

-- The limit of the passes is `y₀/3 + 2y₁/3`, not the mean `(y₀ + y₁)/2`.
example (y : ℕ → ℝ) (x₀ : ℝ) :
    Tendsto (fun K ↦ passRun (1 / 2) 2 y x₀ (K * 2)) atTop (𝓝 (y 0 / 3 + 2 * y 1 / 3)) := by
  have h := (repeatedPass_weightedMean (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) two_pos).2.1
    y _ (isRepeatedPass_passRun _ _ y x₀)
  have e : ∑ i ∈ range 2, passWeight (1 / 2) 2 i * y i = y 0 / 3 + 2 * y 1 / 3 := by
    simp only [sum_range_succ, sum_range_zero, zero_add, passWeight_half_two.1,
      passWeight_half_two.2]
    ring
  rwa [e] at h

-- For two samples the limit is not the mean for every choice of samples.
example : ¬ ∀ y : ℕ → ℝ, ∑ i ∈ range 2, passWeight (1 / 2) 2 i * y i =
    (∑ i ∈ range 2, y i) / 2 := by
  have h := (repeatedPass_weightedMean (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    two_pos).2.2.2.2.2.1
  push_cast at h
  rw [h]
  norm_num

-- As the step tends to `0`, both weights tend to `1/2`.
example : Tendsto (fun a ↦ passWeight a 2 0) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  simpa using tendsto_passWeight (n := 2) (i := 0) two_pos

example : Tendsto (fun a ↦ passWeight a 2 1) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  simpa using tendsto_passWeight (n := 2) (i := 1) one_lt_two

/-! ## Two uncorrelated samples of variance `1` on the equally likely outcomes `0, 1, 2, 3` -/

-- The equally likely outcomes `0, 1, 2, 3`.
noncomputable def uniform4 : PMF (Fin 4) :=
  PMF.ofFintype (fun _ ↦ (4 : ENNReal)⁻¹) (by
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))

-- Expectations under these outcomes are averages.
theorem integral_uniform4 (f : Fin 4 → ℝ) :
    ∫ ω, f ω ∂uniform4.toMeasure = (f 0 + f 1 + f 2 + f 3) / 4 := by
  rw [PMF.integral_eq_sum]
  simp [uniform4, Fin.sum_univ_succ]
  ring

-- The two samples: signs that are uncorrelated.
def signs (i : ℕ) : Fin 4 → ℝ := if i = 0 then ![1, 1, -1, -1] else ![1, -1, 1, -1]

-- The estimate with step `1/2` from the start `x₀`.
noncomputable def estimate (x₀ : ℝ) (t : ℕ) (ω : Fin 4) : ℝ :=
  passRun (1 / 2) 2 (fun i ↦ signs i ω) x₀ t

-- The mean squared error after `K` passes: `(1/4)^(2K) x₀² + (1 - (1/4)^K)² · 5/9`.
theorem meanSquaredError_uniform4 (x₀ : ℝ) :
    (∀ K : ℕ, ∫ ω, (estimate x₀ (K * 2) ω - 0) ^ 2 ∂uniform4.toMeasure =
      (((1 - 1 / 2 : ℝ)) ^ (K * 2)) ^ 2 * (x₀ - 0) ^ 2 +
        (1 - (1 - 1 / 2 : ℝ) ^ (K * 2)) ^ 2 * (1 * (5 / 9))) ∧
    (∀ᶠ K in atTop, ∫ ω, (estimate x₀ (K * 2) ω - 0) ^ 2 ∂uniform4.toMeasure < 1 * (5 / 9)) ∧
    ∀ K : ℕ, (x₀ - 0) ^ 2 * (1 * (5 / 9)) / ((x₀ - 0) ^ 2 + 1 * (5 / 9)) ≤
      ∫ ω, (estimate x₀ (K * 2) ω - 0) ^ 2 ∂uniform4.toMeasure := by
  have hmeas : ∀ i, Measurable (signs i) := fun i ↦ measurable_of_finite _
  have hmean : ∀ i < 2, ∫ ω, signs i ω ∂uniform4.toMeasure = 0 := by
    intro i hi
    interval_cases i <;> simp [integral_uniform4, signs]
  have h := repeatedPass_meanSquaredError (P := uniform4.toMeasure) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num) two_pos (Y := signs) (X := estimate x₀) (μ := 0) (v := 1) (x₀ := x₀)
    (fun i _ ↦ MemLp.of_discrete) hmean
    (fun i hi ↦ by
      rw [variance_eq_integral (hmeas i).aemeasurable, hmean i hi]
      interval_cases i <;> simp [integral_uniform4, signs] <;> norm_num)
    (fun i hi j hj hij ↦ by
      rw [covariance, hmean i hi, hmean j hj]
      interval_cases i <;> interval_cases j <;> simp_all [integral_uniform4, signs])
    (fun ω ↦ isRepeatedPass_passRun _ _ _ _) (fun ω ↦ rfl)
  rw [sum_sq_passWeight_half_two] at h
  exact ⟨h.1, h.2.2.1 one_pos, fun K ↦ (h.2.2.2.2 one_pos K).1⟩

-- With no pass the error is the squared error of the start.
example (x₀ : ℝ) : ∫ ω, (estimate x₀ (0 * 2) ω - 0) ^ 2 ∂uniform4.toMeasure = x₀ ^ 2 := by
  rw [(meanSquaredError_uniform4 x₀).1 0]
  norm_num

-- Starting at the mean, one pass gives `5/16`, below the limit `5/9`.
example : ∫ ω, (estimate 0 (1 * 2) ω - 0) ^ 2 ∂uniform4.toMeasure = 5 / 16 := by
  rw [(meanSquaredError_uniform4 0).1 1]
  norm_num

-- Starting at `1`, no number of passes gives less than `5/14`.
example (K : ℕ) : 5 / 14 ≤ ∫ ω, (estimate 1 (K * 2) ω - 0) ^ 2 ∂uniform4.toMeasure := by
  have := (meanSquaredError_uniform4 1).2.2 K
  norm_num at this ⊢
  linarith

end MathlibExtTest.Probability.TimeSeries.RepeatedPasses
