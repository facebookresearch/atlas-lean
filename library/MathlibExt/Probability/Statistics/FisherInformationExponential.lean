/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.FisherInformation
public import Mathlib.Probability.Distributions.Exponential
import MathlibExt.Probability.Distributions.ExponentialMoments
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Fisher information of exponential laws with a varying rate

For a rate function `r : ℝ → ℝ` and `θ` with `r(θ) > 0`, `x ↦ r(θ) e^{-r(θ) x}` is the density,
with respect to Lebesgue measure on `(0, ∞)`, of the exponential law of rate `r(θ)`. This file
shows that, for every value of `r(θ)`, the measure with density `x ↦ r(θ) e^{-r(θ) x}` on
`(0, ∞)`, negative density values read as `0`, is Mathlib's `ProbabilityTheory.expMeasure (r θ)`
(so for `r(θ) ≤ 0` both are the zero measure), and that when `r(θ) > 0` and `r` has derivative
`r'(θ)` at `θ`, the family `θ' ↦ (x ↦ r(θ') e^{-r(θ') x})` has Fisher information
`(r'(θ) / r(θ))²` at `θ`.

## Main results

* `lawOf_exponential_eq_expMeasure`: for every rate function `r` and every `θ`, the measure with
  density `x ↦ r(θ) e^{-r(θ) x}` with respect to Lebesgue measure on `(0, ∞)` is
  `ProbabilityTheory.expMeasure (r θ)`; for `r(θ) ≤ 0` both are the zero measure, since negative
  density values are read as `0`.
* `fisherInformation_exponential`: for `r(θ) > 0` and `r` with derivative `r'` at `θ`, the
  family of functions `x ↦ r(θ') e^{-r(θ') x}` on `(0, ∞)` has Fisher information
  `(r' / r(θ))²` at `θ`.

## References

* E. Kwessi, "Information theory in a Darwinian evolution population dynamics model",
  arXiv:2403.05044 (2024), Section 2, Example 1 (the rate `r(θ) = θ`).
* The article was published under the same title in *Symmetry* 16 (2024), 1522. Only the
  preprint was read; the numbering used here is the preprint's.
-/

@[expose] public section

namespace MathlibExt.Probability.Statistics.FisherInformation

open MeasureTheory Set Real

/-- **The measure with density `r e^{-r x}` on `(0, ∞)` is `expMeasure r`.** For every rate
function `r : ℝ → ℝ` and every `θ`, with no condition on the sign of `r θ`, the measure with
density `x ↦ r θ e^{-r θ x}` with respect to Lebesgue measure on `(0, ∞)` (`lawOf`) is
`ProbabilityTheory.expMeasure (r θ)`. In both, negative values of the density are read as `0`,
so for `r θ ≤ 0` both sides are the zero measure; for `r θ > 0` both are the exponential law of
rate `r θ`.

Source: derived here. -/
theorem lawOf_exponential_eq_expMeasure (r : ℝ → ℝ) (θ : ℝ) :
    lawOf (volume.restrict (Ioi 0)) (fun θ x => r θ * exp (-(r θ * x))) θ =
      ProbabilityTheory.expMeasure (r θ) := by
  rw [lawOf, ← withDensity_indicator measurableSet_Ioi, ProbabilityTheory.expMeasure,
    ProbabilityTheory.gammaMeasure]
  refine withDensity_congr_ae ?_
  -- Mathlib's density is the same function on `Ici 0`, which differs from `Ioi 0` by a point.
  have h : ProbabilityTheory.gammaPDF 1 (r θ) =
      (Ici 0).indicator fun x => ENNReal.ofReal (r θ * exp (-(r θ * x))) := by
    funext x
    by_cases hx : 0 ≤ x
    · rw [indicator_of_mem (mem_Ici.mpr hx)]
      exact ProbabilityTheory.exponentialPDF_of_nonneg hx
    · rw [indicator_of_notMem (by simpa using hx)]
      exact ProbabilityTheory.exponentialPDF_of_neg (not_le.mp hx)
  rw [h]
  exact indicator_ae_eq_of_ae_eq_set Ioi_ae_eq_Ici

/-- **Fisher information of the exponential model with a varying rate.** For a rate function
`r : ℝ → ℝ` with derivative `r'` at `θ` and `r θ > 0`, the family of functions
`x ↦ r θ' e^{-r θ' x}` (`θ' ∈ ℝ`) on `(0, ∞)` has Fisher information `(r' / r θ)²` at `θ`, as
`fisherInformation` with respect to Lebesgue measure on `(0, ∞)` defines it.

Source: E. Kwessi, "Information theory in a Darwinian evolution population dynamics model",
arXiv:2403.05044 (2024), Example 1, for the rate `r θ = θ`, with information `1 / θ²`; the
general rate is derived here. -/
theorem fisherInformation_exponential {r : ℝ → ℝ} {r' θ : ℝ} (hd : HasDerivAt r r' θ)
    (hr : 0 < r θ) :
    fisherInformation (volume.restrict (Ioi 0)) (fun θ x => r θ * exp (-(r θ * x))) θ =
      (r' / r θ) ^ 2 := by
  have := ProbabilityTheory.isProbabilityMeasure_expMeasure hr
  -- the score integrand, as a multiple of the exponential density
  have hderiv : ∀ x, deriv (fun θ' => r θ' * exp (-(r θ' * x))) θ =
      r' * exp (-(r θ * x)) * (1 - r θ * x) := by
    intro x
    have h1 : HasDerivAt (fun θ' => -(r θ' * x)) (-(r' * x)) θ := (hd.mul_const x).neg
    have h2 : HasDerivAt (fun θ' => r θ' * exp (-(r θ' * x)))
        (r' * exp (-(r θ * x)) + r θ * (exp (-(r θ * x)) * -(r' * x))) θ := hd.mul h1.exp
    rw [h2.deriv]
    ring
  have hint : ∀ x, deriv (fun θ' => r θ' * exp (-(r θ' * x))) θ ^ 2 /
      (r θ * exp (-(r θ * x))) =
      r θ * exp (-(r θ * x)) * ((r' / r θ) ^ 2 * (1 - r θ * x) ^ 2) := by
    intro x
    rw [hderiv]
    field_simp
  simp only [fisherInformation]
  simp_rw [hint]
  rw [← ProbabilityTheory.integral_expMeasure_eq_setIntegral hr]
  -- the second moment of `1 - r X` for `X` exponential of rate `r`
  have hA : Integrable (fun x : ℝ => (-2 * r θ * (r' / r θ) ^ 2) * x)
      (ProbabilityTheory.expMeasure (r θ)) :=
    (ProbabilityTheory.integrable_id_expMeasure hr).const_mul _
  have hB : Integrable (fun x : ℝ => (r θ ^ 2 * (r' / r θ) ^ 2) * x ^ 2)
      (ProbabilityTheory.expMeasure (r θ)) :=
    (ProbabilityTheory.integrable_pow_expMeasure hr 2).const_mul _
  have hAB : Integrable (fun x : ℝ => (-2 * r θ * (r' / r θ) ^ 2) * x +
      (r θ ^ 2 * (r' / r θ) ^ 2) * x ^ 2) (ProbabilityTheory.expMeasure (r θ)) := hA.add hB
  have hexp : ∀ x : ℝ, (r' / r θ) ^ 2 * (1 - r θ * x) ^ 2 =
      (r' / r θ) ^ 2 + ((-2 * r θ * (r' / r θ) ^ 2) * x +
        (r θ ^ 2 * (r' / r θ) ^ 2) * x ^ 2) := by
    intro x
    ring
  simp_rw [hexp]
  rw [integral_add (integrable_const _) hAB, integral_add hA hB, integral_const_mul,
    integral_const_mul,
    integral_const, ProbabilityTheory.integral_id_expMeasure hr,
    ProbabilityTheory.integral_sq_expMeasure hr]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  field_simp
  ring

end MathlibExt.Probability.Statistics.FisherInformation
