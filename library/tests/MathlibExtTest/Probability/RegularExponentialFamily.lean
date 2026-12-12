/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.RegularExponentialFamily

/-!
# Tests for regular one-parameter exponential families

The Gaussian family with variance `v` has `A(θ) = v θ² / 2` and mean map `A'(θ) = v θ`; the
Poisson family has `A(θ) = e^θ`, mean map `A'(θ) = e^θ`, and its law at `θ` gives the point
`k` the Poisson probability `e^{-e^θ} (e^θ)^k / k!` with mean `e^θ`.
-/

@[expose] public section

open MeasureTheory Real MathlibExt.Probability
open scoped NNReal Nat

namespace MathlibExtTest.Probability.RegularExponentialFamily

/-! ### Gaussian family -/

theorem gaussian_logLik (v : ℝ≥0) (hv : v ≠ 0) (y θ : ℝ) :
    (gaussianFamily v hv).logLik y θ = y * θ - v * θ ^ 2 / 2 :=
  rfl

/-- Unit variance, `y = 3`, `θ = 2`: `y θ - θ² / 2 = 4`. -/
example : (gaussianFamily 1 one_ne_zero).logLik 3 2 = 4 := by
  rw [gaussian_logLik]
  norm_num

/-- The mean map of the Gaussian family is `A'(θ) = v θ`. -/
theorem deriv_gaussian_logPartition (v : ℝ≥0) (hv : v ≠ 0) (θ : ℝ) :
    deriv (gaussianFamily v hv).logPartition θ = v * θ := by
  have h : HasDerivAt (fun t : ℝ => (v : ℝ) * t ^ 2 / 2) ((v : ℝ) * (2 * θ) / 2) θ := by
    simpa using ((hasDerivAt_pow 2 θ).const_mul (v : ℝ)).div_const 2
  rw [show (gaussianFamily v hv).logPartition = fun t : ℝ => (v : ℝ) * t ^ 2 / 2 from rfl,
    h.deriv]
  ring

/-- Every natural parameter gives a probability law. -/
example (θ : ℝ) : IsProbabilityMeasure ((gaussianFamily 2 two_ne_zero).law θ) :=
  (gaussianFamily 2 two_ne_zero).isProbabilityMeasure_law (Set.mem_univ θ)

/-- The log-likelihood is strictly concave in `θ`. -/
example (y : ℝ) : StrictConcaveOn ℝ Set.univ ((gaussianFamily 1 one_ne_zero).logLik y) :=
  (gaussianFamily 1 one_ne_zero).strictConcaveOn_logLik y

/-- The natural parameter is determined by the mean `A'(θ)`. -/
example {θ₁ θ₂ : ℝ}
    (h : deriv (gaussianFamily 1 one_ne_zero).logPartition θ₁ =
      deriv (gaussianFamily 1 one_ne_zero).logPartition θ₂) : θ₁ = θ₂ :=
  (gaussianFamily 1 one_ne_zero).injOn_deriv_logPartition (Set.mem_univ _) (Set.mem_univ _) h

/-! ### Poisson family -/

/-- The mean map of the Poisson family is `A'(θ) = e^θ`. -/
theorem deriv_poisson_logPartition (θ : ℝ) : deriv poissonFamily.logPartition θ = exp θ :=
  Real.deriv_exp ▸ rfl

/-- The base measure gives `k` the mass `1 / k!`. -/
theorem poisson_baseMeasure_singleton (k : ℕ) :
    poissonFamily.baseMeasure {(k : ℝ)} = ENNReal.ofReal (1 / (k ! : ℝ)) := by
  change (Measure.sum fun n : ℕ => ENNReal.ofReal (1 / (n ! : ℝ)) • Measure.dirac (n : ℝ))
    {(k : ℝ)} = _
  rw [Measure.sum_apply _ (measurableSet_singleton _)]
  simp only [smul_apply, smul_eq_mul]
  rw [tsum_eq_single k]
  · simp
  · intro n hn
    simp [Measure.dirac_apply' _ (measurableSet_singleton _), Nat.cast_injective.ne hn]

/-- The Poisson family at `θ` is the Poisson law with mean `e^θ`. -/
theorem poisson_law_singleton (θ : ℝ) (k : ℕ) :
    poissonFamily.law θ {(k : ℝ)} = ENNReal.ofReal (exp (-exp θ) * exp θ ^ k / (k ! : ℝ)) := by
  rw [RegularExpFamily.law, withDensity_apply _ (measurableSet_singleton _),
    Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac,
    poisson_baseMeasure_singleton, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [show poissonFamily.logLik (k : ℝ) θ = k * θ - exp θ from rfl,
    show (k : ℝ) * θ - exp θ = -exp θ + k * θ by ring, exp_add, exp_nat_mul]
  field_simp

end MathlibExtTest.Probability.RegularExponentialFamily
