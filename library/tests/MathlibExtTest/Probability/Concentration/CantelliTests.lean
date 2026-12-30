/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Concentration.Cantelli
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Tests for Cantelli's inequality

* A constant has variance $0$, and the bound is $0$ for every $t > 0$.
* A fair coin $X \in \{0, 1\}$ has mean $1/2$ and variance $1/4$. At $t = 1/2$ both tails have
  probability $1/2$, which is Cantelli's bound: the inequality is attained. The value $1$ is a
  median of $X$ at distance $1/2 = \sigma$ from the mean: the median bound is attained too.
-/

namespace MathlibExtTest.Cantelli

open MeasureTheory ProbabilityTheory Set

/-! ### A constant -/

example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (c : ℝ)
    {t : ℝ} (ht : 0 < t) : μ.real {ω | t ≤ (fun _ => c) ω - μ[fun _ => c]} ≤ 0 := by
  have hv : variance (fun _ : Ω => c) μ = 0 := by
    rw [variance_eq_integral aemeasurable_const]
    simp
  have h := cantelli (memLp_const c) ht (μ := μ)
  rwa [hv, zero_div] at h

/-! ### A fair coin -/

private noncomputable def coin : PMF Bool :=
  PMF.ofFintype (fun _ => 2⁻¹) (by rw [Fintype.sum_bool, ENNReal.inv_two_add_inv_two])

private noncomputable def μ : Measure Bool := coin.toMeasure

private instance : IsProbabilityMeasure μ := by
  unfold μ
  infer_instance

private def X : Bool → ℝ := fun b => cond b 1 0

private theorem coin_toReal (b : Bool) : (coin b).toReal = 1 / 2 := by
  simp [coin, PMF.ofFintype_apply]

private theorem measurable_X : Measurable X := measurable_of_finite X

private theorem memLp_X : MemLp X 2 μ := MemLp.of_discrete

private theorem integral_X : μ[X] = 1 / 2 := by
  rw [μ, PMF.integral_eq_sum, Fintype.sum_bool, coin_toReal, coin_toReal]
  simp [X]

private theorem variance_X : variance X μ = 1 / 4 := by
  rw [variance_eq_sub memLp_X, integral_X, μ, PMF.integral_eq_sum, Fintype.sum_bool, coin_toReal,
    coin_toReal]
  simp [X]
  norm_num

private theorem measureReal_true : μ.real {true} = 1 / 2 := by
  rw [measureReal_def, μ, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    coin_toReal]

private theorem measureReal_false : μ.real {false} = 1 / 2 := by
  rw [measureReal_def, μ, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    coin_toReal]

-- Both tails at `t = 1/2` have probability `1/2`, and Cantelli's bound is `1/2`.
example : μ.real {ω | 1 / 2 ≤ X ω - μ[X]} = 1 / 2 ∧
    variance X μ / (variance X μ + (1 / 2) ^ 2) = 1 / 2 := by
  refine ⟨?_, by rw [variance_X]; norm_num⟩
  have h : {ω | 1 / 2 ≤ X ω - μ[X]} = {true} := by
    simp only [integral_X]
    ext b
    cases b <;> norm_num [X]
  rw [h, measureReal_true]

example : μ.real {ω | X ω - μ[X] ≤ -(1 / 2)} = 1 / 2 := by
  have h : {ω | X ω - μ[X] ≤ -(1 / 2)} = {false} := by
    simp only [integral_X]
    ext b
    cases b <;> norm_num [X]
  rw [h, measureReal_false]

example : μ.real {ω | 1 / 2 ≤ X ω - μ[X]} ≤ 1 / 2 := by
  have h := cantelli memLp_X (by norm_num : (0 : ℝ) < 1 / 2)
  rw [variance_X] at h
  norm_num at h ⊢
  exact h

-- The value `1` is a median of the coin, at distance `1/2 = σ` from the mean.
example : IsMedian (μ.map X) 1 ∧ |1 - μ[X]| = Real.sqrt (variance X μ) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [map_measureReal_apply measurable_X measurableSet_Iic]
    have h : X ⁻¹' Iic 1 = univ := by
      ext b
      cases b <;> simp [X]
    rw [h, probReal_univ]
    norm_num
  · rw [map_measureReal_apply measurable_X measurableSet_Ici]
    have h : X ⁻¹' Ici 1 = {true} := by
      ext b
      cases b <;> simp [X]
    rw [h, measureReal_true]
  · rw [integral_X, variance_X]
    rw [show (1 : ℝ) / 4 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num [abs_of_pos]

example : dist 1 μ[X] ≤ Real.sqrt (variance X μ) := by
  refine dist_integral_le_sqrt_variance_of_isMedian memLp_X ⟨?_, ?_⟩
  · rw [map_measureReal_apply measurable_X measurableSet_Iic]
    have h : X ⁻¹' Iic 1 = univ := by
      ext b
      cases b <;> simp [X]
    rw [h, probReal_univ]
    norm_num
  · rw [map_measureReal_apply measurable_X measurableSet_Ici]
    have h : X ⁻¹' Ici 1 = {true} := by
      ext b
      cases b <;> simp [X]
    rw [h, measureReal_true]

end MathlibExtTest.Cantelli
