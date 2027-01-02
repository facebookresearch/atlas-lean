/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.FittedControlVariate
import Mathlib.Tactic.NormNum

/-!
# Tests for control variates with a fitted coefficient

* Five Gaussian runs of mean $1$ and variance $4$, with $Y = X^2$: the estimate with the fitted
  coefficient has mean $1 + 3 \cdot 4/5 = 17/5$, while $E Y = 5$.
* Two Gaussian runs of mean $\mu$ and variance $1$, with $Y = X^3$: the estimate has mean $\mu^3$.
* Two runs from a law without atoms with a finite second moment, with $Y = X^2$: the estimate has
  mean $\mu^2$.
* For $n \ge 2$ runs from such a law and an affine $g$, the estimate has mean $E g(X)$.
* A coefficient whose covariance with the control is $0$, for instance one fitted on other runs,
  keeps the mean of the target.

The examples on a general law assume a probability law without atoms with a finite second moment and
mean $\mu$, and the one with an affine $g$ also $n \ge 2$; the last example assumes a probability
measure, an integrable target, a square-integrable coefficient and control, and a zero covariance
between them. Every hypothesis of the two Gaussian examples is proved.
-/

open MeasureTheory ProbabilityTheory MathlibExt.Probability.FiniteProbability
  MathlibExt.Probability.ControlVariate

-- The second moment of a Gaussian law.
private lemma integral_sq_gaussian (m : ℝ) (v : NNReal) :
    ∫ y, y ^ 2 ∂(gaussianReal m v) = m ^ 2 + v := by
  have h := variance_eq_sub (memLp_id_gaussianReal' (μ := m) (v := v) 2 (by simp))
  simp only [Pi.pow_apply, id_eq] at h
  rw [variance_id_gaussianReal, integral_id_gaussianReal] at h
  linarith

-- Five Gaussian runs of mean 1 and variance 4, with Y = X^2: the estimate has mean 1 + 3 * 4 / 5,
-- not 1 + 4.
example :
    ∫ x, adjusted (fun x : Fin 5 → ℝ => sampleMean ((fun y => y ^ 2) ∘ x)) sampleMean 1
      (olsSlope x ((fun y => y ^ 2) ∘ x)) x ∂(Measure.pi fun _ => gaussianReal 1 4) = 17 / 5 := by
  rw [integral_fitted_gaussian (by norm_num) (by norm_num) 0 0 1 _ (fun y => by ring),
    integral_sq_gaussian]
  norm_num

-- Two Gaussian runs and Y = X^3: the estimate has mean μ^3.
example (m : ℝ) :
    ∫ x, adjusted (fun x : Fin 2 → ℝ => sampleMean ((fun y => y ^ 3) ∘ x)) sampleMean m
      (olsSlope x ((fun y => y ^ 3) ∘ x)) x ∂(Measure.pi fun _ => gaussianReal m 1) = m ^ 3 := by
  have := nullSingletonClass_gaussianReal (μ := m) (v := 1) one_ne_zero
  exact integral_fitted_two (memLp_id_gaussianReal' 2 (by simp)) integral_id_gaussianReal 0 0 0 1
    _ fun y => by ring

-- Two runs from a law without atoms with a finite second moment and Y = X^2: the estimate has
-- mean μ^2, below E X^2 by the variance.
example {ν : Measure ℝ} [IsProbabilityMeasure ν] [NullSingletonClass ν] (h2 : MemLp id 2 ν)
    {m : ℝ} (hm : ∫ y, y ∂ν = m) :
    ∫ x, adjusted (fun x : Fin 2 → ℝ => sampleMean ((fun y => y ^ 2) ∘ x)) sampleMean m
      (olsSlope x ((fun y => y ^ 2) ∘ x)) x ∂(Measure.pi fun _ => ν) = m ^ 2 :=
  integral_fitted_two h2 hm 0 0 1 0 _ fun y => by ring

-- For an affine g the fitted estimate is unbiased, for every n ≥ 2.
example {ν : Measure ℝ} [IsProbabilityMeasure ν] [NullSingletonClass ν] (h2 : MemLp id 2 ν)
    {m : ℝ} (hm : ∫ y, y ∂ν = m) {n : ℕ} (hn : 2 ≤ n) (c₀ c₁ : ℝ) :
    ∫ x, adjusted (fun x : Fin n → ℝ => sampleMean ((fun y => c₀ + c₁ * y) ∘ x)) sampleMean m
      (olsSlope x ((fun y => c₀ + c₁ * y) ∘ x)) x ∂(Measure.pi fun _ => ν) =
      ∫ y, c₀ + c₁ * y ∂ν := by
  rw [(integral_fitted_quadratic h2 hm hn c₀ c₁ 0 _ fun y => by ring).2]
  ring

-- A coefficient uncorrelated with the control, for instance fitted on independent runs, keeps
-- the mean of the target.
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {f b h : Ω → ℝ}
    (hf : Integrable f μ) (hb : MemLp b 2 μ) (hh : MemLp h 2 μ) (hcov : cov[b, h; μ] = 0) :
    ∫ ω, adjusted f h (∫ ω', h ω' ∂μ) (b ω) ω ∂μ = ∫ ω, f ω ∂μ := by
  have e := integral_adjusted_randomCoeff hf hh hb rfl
  rw [hcov, sub_zero] at e
  exact e
