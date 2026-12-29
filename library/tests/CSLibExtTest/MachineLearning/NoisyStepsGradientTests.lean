/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.NoisyStepsGradient
import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for likelihood-ratio and pathwise estimates with noisy steps

The hypothesis of independent standard Gaussian noises is met by the coordinates of the product
of standard Gaussian laws on `Fin n ⊕ Fin n → ℝ`. On this space:

* for $n = 4$, $\sigma = 1$, $s = 1/2$ and $\theta = b = 1$, the likelihood-ratio estimate of the
  payoff $f(x) = x$ has variance $3$;
* for $s = 0$ and $b = \theta$ its variance is $2$ for every $n \ge 1$ and $\sigma \ne 0$;
* for $n = 4$, $\sigma = 1$, $s = 1/2$ and every constant baseline, the variance of the
  likelihood-ratio estimate of a measurable payoff $f$ with $f(x_4)$ square integrable is at least
  $2$ times the variance of $f(x_4)$;
* for $s = 0$ the factor of the lower bound is $0$;
* the pathwise estimate of the payoff $\sin$ has variance at most $1$ for every $n \ge 1$.
-/

open MeasureTheory ProbabilityTheory Cslib.MachineLearning.NoisyStepsGradient

namespace CSLibExtTest.MachineLearning.NoisyStepsGradient

/-- The product of standard Gaussian laws on `Fin n ⊕ Fin n → ℝ`. -/
noncomputable abbrev noiseLaw (n : ℕ) : Measure (Fin n ⊕ Fin n → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 1

/-- The action noises: the first `n` coordinates. -/
def actionNoise (n : ℕ) (k : Fin n) (ω : Fin n ⊕ Fin n → ℝ) : ℝ := ω (Sum.inl k)

/-- The step noises: the last `n` coordinates. -/
def stepNoise (n : ℕ) (k : Fin n) (ω : Fin n ⊕ Fin n → ℝ) : ℝ := ω (Sum.inr k)

/-- The coordinates of the product of standard Gaussian laws are independent standard Gaussian
noises of `n` steps. -/
theorem isStepNoise_pi (n : ℕ) : IsStepNoise (noiseLaw n) n (actionNoise n) (stepNoise n) := by
  have hcoord : Sum.elim (actionNoise n) (stepNoise n) = fun i ω => ω i := by
    funext i ω; cases i <;> rfl
  refine ⟨?_, fun k => ?_, fun k => ?_⟩
  · rw [hcoord]
    exact iIndepFun_pi (X := fun _ x => x) fun _ => aemeasurable_id
  · exact (measurePreserving_eval (μ := fun _ : Fin n ⊕ Fin n => gaussianReal 0 1)
      (Sum.inl k)).hasLaw
  · exact (measurePreserving_eval (μ := fun _ : Fin n ⊕ Fin n => gaussianReal 0 1)
      (Sum.inr k)).hasLaw

/-- For `n = 4`, `σ = 1`, `s = 1/2` and `θ = b = 1`, the likelihood-ratio estimate of the payoff
`x ↦ x` has variance `3`. -/
example : variance (likelihoodRatioEstimate id 1 1 1 (1 / 2) (actionNoise 4) (stepNoise 4))
    (noiseLaw 4) = 3 := by
  rw [(linear_payoff (isStepNoise_pi 4) (by norm_num) one_ne_zero 1 (1 / 2) 1).2.1]
  norm_num

/-- For `s = 0` and the baseline `b = θ`, the likelihood-ratio estimate of the payoff `x ↦ x` has
variance `2` for every `n ≥ 1` and `σ ≠ 0`. -/
example (n : ℕ) (hn : 0 < n) {σ : ℝ} (hσ : σ ≠ 0) (θ : ℝ) :
    variance (likelihoodRatioEstimate id θ θ σ 0 (actionNoise n) (stepNoise n)) (noiseLaw n) =
      2 := by
  rw [(linear_payoff (isStepNoise_pi n) hn hσ θ 0 θ).2.1]
  simp

/-- For `n = 4`, `σ = 1`, `s = 1/2`, every constant baseline `b` and every measurable payoff `f`
with `f(x₄)` square integrable, the variance of the likelihood-ratio estimate is at least twice
the variance of `f(x₄)`. -/
example (θ b : ℝ) {f : ℝ → ℝ} (hf : Measurable f)
    (h2 : MemLp (fun ω => f (outcome θ 1 (1 / 2) (actionNoise 4) (stepNoise 4) ω)) 2
      (noiseLaw 4)) :
    ENNReal.ofReal (2 * variance (fun ω => f (outcome θ 1 (1 / 2) (actionNoise 4)
        (stepNoise 4) ω)) (noiseLaw 4)) ≤
      evariance (likelihoodRatioEstimate f b θ 1 (1 / 2) (actionNoise 4) (stepNoise 4))
        (noiseLaw 4) := by
  have h := (likelihood_ratio_variance_ge (isStepNoise_pi 4) (by norm_num) one_ne_zero θ (1 / 2)
    b hf).2.1 h2
  have hc : ((4 : ℕ) : ℝ) ^ 2 * (1 / 2) ^ 2 / (1 ^ 2 * (1 ^ 2 + ((4 : ℕ) : ℝ) * (1 / 2) ^ 2)) =
      2 := by norm_num
  rw [hc] at h
  exact h

/-- For `s = 0` the factor of the lower bound on the variance of the likelihood-ratio estimate is
`0`. -/
example (n : ℕ) (σ : ℝ) : (n : ℝ) ^ 2 * 0 ^ 2 / (σ ^ 2 * (σ ^ 2 + n * 0 ^ 2)) = 0 := by
  simp

/-- The pathwise estimate of the payoff `sin` has variance at most `1` for every `n ≥ 1`, `θ`,
`σ` and `s`. -/
example (n : ℕ) (hn : 0 < n) (θ σ s : ℝ) :
    variance (pathwiseEstimate Real.sin θ σ s (actionNoise n) (stepNoise n)) (noiseLaw n) ≤ 1 := by
  have h := (pathwise_estimate (isStepNoise_pi n) hn θ σ s Real.differentiable_sin
    (M := 1) fun x => by rw [Real.deriv_sin]; exact Real.abs_cos_le_one x).2.2
  simpa using h

end CSLibExtTest.MachineLearning.NoisyStepsGradient
