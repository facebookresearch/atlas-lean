/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.StochasticApproximation.StepSizeWithoutInitialBias

@[expose] public section

/-!
# Tests for a constant step size without the bias of its first value

The tests with random observations take them as hypotheses and use only their means, variances and
covariances.

* For $\alpha = 1/2$ the corrected steps at $t = 1, 2, 3$ are $1$, $2/3$ and $4/7$.
* For $\alpha = 1/2$ the corrected estimates are $R_1$, $(2R_2 + R_1)/3$ and
  $(4R_3 + 2R_2 + R_1)/7$.
* For constant observations $c$ and $\alpha = 1/2$, $\hat Q_t = c$ and $Q_t = c + 2^{-t}(Q_0 - c)$.
* For $Q_0 = \mu$, $0 < \alpha < 1$ and $\sigma^2 > 0$, the exponential average has the smaller mean
  squared error.
* For $t = 3$, $\beta_3 \to 1/3$ as $\alpha \to 0$.
* For $\alpha = 1/2$ the variances of $\hat Q_1$, $\hat Q_2$, $\hat Q_3$ are $\sigma^2$,
  $5\sigma^2/9$ and $3\sigma^2/7$.
-/

open Finset MeasureTheory ProbabilityTheory
open Cslib.MachineLearning.StochasticApproximation.StepSizeWithoutInitialBias

namespace CSLibExtTest.MachineLearning.StochasticApproximation.StepSizeWithoutInitialBias

/-- For $\alpha = 1/2$ the corrected steps at $t = 1, 2, 3$ are $1$, $2/3$ and $4/7$. -/
example : correctedStep (1 / 2) 1 = 1 ∧ correctedStep (1 / 2) 2 = 2 / 3 ∧
    correctedStep (1 / 2) 3 = 4 / 7 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [correctedStep] <;> norm_num

/-- For $\alpha = 1/2$ and every first value, the corrected estimates at $t = 1, 2, 3$ are $R_1$,
$(2R_2 + R_1)/3$ and $(4R_3 + 2R_2 + R_1)/7$. -/
example (Q₀ : ℝ) (R : ℕ → ℝ) :
    corrected (1 / 2) Q₀ R 1 = R 1 ∧
    corrected (1 / 2) Q₀ R 2 = 2 / 3 * R 2 + 1 / 3 * R 1 ∧
    corrected (1 / 2) Q₀ R 3 = 4 / 7 * R 3 + 2 / 7 * R 2 + 1 / 7 * R 1 := by
  have h := (corrected_estimate (α := 1 / 2) (by norm_num) (by norm_num) Q₀ R).2.1
  refine ⟨?_, ?_, ?_⟩
  · rw [h]; simp only [sum_range_succ, sum_range_zero]; norm_num
  · rw [h]; simp only [sum_range_succ, sum_range_zero]; norm_num
  · rw [h]; simp only [sum_range_succ, sum_range_zero]; norm_num

/-- For constant observations $c$, $\alpha = 1/2$ and $t \ge 1$, the corrected estimate is $c$ and
the exponential average is $c + 2^{-t}(Q_0 - c)$. -/
example (Q₀ c : ℝ) (t : ℕ) (ht : 1 ≤ t) :
    corrected (1 / 2) Q₀ (fun _ => c) t = c ∧
    expAvg (1 / 2) Q₀ (fun _ => c) t = c + (1 / 2) ^ t * (Q₀ - c) := by
  obtain ⟨hw, hform, -⟩ := corrected_estimate (α := 1 / 2) (by norm_num) (by norm_num) Q₀
    (fun _ => c)
  obtain ⟨h1, h2⟩ := start_and_weights (1 / 2) Q₀ (fun _ => c) t
  refine ⟨?_, ?_⟩
  · rw [hform, ← sum_mul, hw t ht, one_mul]
  · rw [h1, ← sum_mul, h2]
    norm_num
    ring

/-- For pairwise uncorrelated square-integrable observations with mean $\mu$ and variance
$\sigma^2 > 0$, the first value $Q_0 = \mu$, $0 < \alpha < 1$ and $t \ge 1$, the exponential average
has a strictly smaller mean squared error than the corrected estimate. -/
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {t : ℕ} (ht : 1 ≤ t) {R : ℕ → Ω → ℝ} {μ σ2 : ℝ}
    (hσ : 0 < σ2) (hR : ∀ i, 1 ≤ i → MemLp (R i) 2 P)
    (hcov : ∀ i j, 1 ≤ i → 1 ≤ j → i ≠ j → cov[R i, R j; P] = 0)
    (hm : ∀ i, 1 ≤ i → P[R i] = μ) (hv : ∀ i, 1 ≤ i → variance (R i) P = σ2) :
    ∫ ω, (expAvg α μ (fun i => R i ω) t - μ) ^ 2 ∂P <
      ∫ ω, (corrected α μ (fun i => R i ω) t - μ) ^ 2 ∂P := by
  obtain ⟨-, -, hC, hQ, -⟩ := errors hα0.ne' (by linarith) ht μ hR hcov hm hv
  simp only at hC hQ
  rw [hC, hQ, sub_self]
  have hp : 0 < (1 - α) ^ t := pow_pos (by linarith) t
  have hp1 : (1 - α) ^ t < 1 := pow_lt_one₀ (by linarith) (by linarith) (by omega)
  have hV : 0 < σ2 * α * (1 + (1 - α) ^ t) / ((2 - α) * (1 - (1 - α) ^ t)) := by
    apply div_pos
    · positivity
    · exact mul_pos (by linarith) (by linarith)
  have h1 : (1 - (1 - α) ^ t) ^ 2 < 1 := by nlinarith
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add]
  nlinarith

/-- The corrected step $\beta_3$ tends to $1/3$ as $\alpha$ tends to $0$ with $\alpha \ne 0$. -/
example : Filter.Tendsto (fun α => correctedStep α 3) (nhdsWithin 0 {0}ᶜ) (nhds (1 / 3)) := by
  have h := steps_for_small_alpha (t := 3) (by norm_num)
  norm_num at h
  exact h

/-- For $\alpha = 1/2$, every first value and pairwise uncorrelated square-integrable observations
with mean $\mu$ and variance $\sigma^2$, the corrected estimates at $t = 1, 2, 3$ have variances
$\sigma^2$, $5\sigma^2/9$ and $3\sigma^2/7$. -/
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (Q₀ : ℝ)
    {R : ℕ → Ω → ℝ} {μ σ2 : ℝ} (hR : ∀ i, 1 ≤ i → MemLp (R i) 2 P)
    (hcov : ∀ i j, 1 ≤ i → 1 ≤ j → i ≠ j → cov[R i, R j; P] = 0)
    (hm : ∀ i, 1 ≤ i → P[R i] = μ) (hv : ∀ i, 1 ≤ i → variance (R i) P = σ2) :
    variance (fun ω => corrected (1 / 2) Q₀ (fun i => R i ω) 1) P = σ2 ∧
    variance (fun ω => corrected (1 / 2) Q₀ (fun i => R i ω) 2) P = 5 / 9 * σ2 ∧
    variance (fun ω => corrected (1 / 2) Q₀ (fun i => R i ω) 3) P = 3 / 7 * σ2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [(errors (α := 1 / 2) (by norm_num) (by norm_num) le_rfl Q₀ hR hcov hm hv).2.1]
    ring
  · rw [(errors (α := 1 / 2) (by norm_num) (by norm_num) (by norm_num : 1 ≤ 2) Q₀ hR hcov hm
      hv).2.1]
    norm_num
    ring
  · rw [(errors (α := 1 / 2) (by norm_num) (by norm_num) (by norm_num : 1 ≤ 3) Q₀ hR hcov hm
      hv).2.1]
    norm_num
    ring

end CSLibExtTest.MachineLearning.StochasticApproximation.StepSizeWithoutInitialBias
