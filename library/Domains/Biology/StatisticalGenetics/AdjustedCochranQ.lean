/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import MathlibExt.Probability.Moments.TwoPredictorResidual
import Mathlib.Tactic.Ring

/-!
# Adjusted Cochran's Q for multivariable Mendelian randomization

Equation (13) of Sanderson, Davey Smith, Windmeijer and Bowden uses two exposure
associations per variant. Its inverse-variance weights depend on both direct effects
and on the covariance between the two exposure estimates. The variance calculation
below is for fixed coefficients; the observed statistic plugs in fitted coefficients.
The asymptotic calibration after fitting is a separate distributional assertion.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace MendelianRandomization

/-- For one variant and fixed real direct effects `a, b`, the adjusted residual variance is
`vy + a² v₁ + b² v₂ + 2ab c₁₂`, where `vy, v₁, v₂` are the sampling variances of the outcome
and the two exposure associations, and `c₁₂` is the covariance of the two exposure estimates
(not their correlation). The polynomial is defined for all real inputs. For square-integrable
estimates on a probability space, it equals the residual variance when the outcome estimate is
independent of each exposure estimate; the two exposure estimates may be correlated.

Sources: Sanderson, Davey Smith, Windmeijer and Bowden (2019), Eq. (13) and the following
variance formula, https://doi.org/10.1093/ije/dyy262. -/
noncomputable def adjustedVariance (a b vy v₁ v₂ c₁₂ : ℝ) : ℝ :=
  vy + a ^ 2 * v₁ + b ^ 2 * v₂ + 2 * a * b * c₁₂

/-- On a probability space, let the real outcome association `Y` and exposure associations
`X₁, X₂` be square-integrable. If `Y` is independent of each exposure estimate, the variance
of `Y − (aX₁ + bX₂)` at fixed real coefficients `a, b` is the adjusted variance calculated
from their sampling moments. The two exposure estimates need not be independent.

Sources: Sanderson, Davey Smith, Windmeijer and Bowden (2019), Eq. (13),
https://doi.org/10.1093/ije/dyy262; fixed-coefficient variance identity derived here. -/
theorem variance_residual_eq_adjustedVariance {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y X₁ X₂ : Ω → ℝ}
    (hY : MemLp Y 2 μ) (h₁ : MemLp X₁ 2 μ) (h₂ : MemLp X₂ 2 μ)
    (hi₁ : Y ⟂ᵢ[μ] X₁) (hi₂ : Y ⟂ᵢ[μ] X₂) (a b : ℝ) :
    Var[fun ω ↦ Y ω - (a * X₁ ω + b * X₂ ω); μ] =
      adjustedVariance a b Var[Y; μ] Var[X₁; μ] Var[X₂; μ] cov[X₁, X₂; μ] := by
  rw [variance_two_predictor_residual hY h₁ h₂, hi₁.covariance_eq_zero hY h₁,
    hi₂.covariance_eq_zero hY h₂]
  simp [adjustedVariance]

/-- For integrable real functions `Y, X₁, X₂` under a measure `μ`,
if the integral of `Y` is `α` plus the combination of the exposure integrals at real slopes
`a, b`, the integral of the residual is exactly `α`. For a probability measure this says the
mean residual equals the pleiotropic effect, in particular zero for a valid instrument.

Sources: derived here from the two-exposure summary-data model in Sanderson, Davey Smith,
Windmeijer and Bowden (2019), Eqs. (7), (13), https://doi.org/10.1093/ije/dyy262. -/
theorem mean_residual_eq_pleiotropicEffect {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {Y X₁ X₂ : Ω → ℝ}
    (hY : Integrable Y μ) (h₁ : Integrable X₁ μ) (h₂ : Integrable X₂ μ) (a b α : ℝ)
    (hmodel : ∫ ω, Y ω ∂μ = α + (a * (∫ ω, X₁ ω ∂μ) + b * (∫ ω, X₂ ω ∂μ))) :
    ∫ ω, Y ω - (a * X₁ ω + b * X₂ ω) ∂μ = α := by
  have hfit : Integrable (fun ω ↦ a * X₁ ω + b * X₂ ω) μ :=
    (h₁.const_mul a).add (h₂.const_mul b)
  rw [integral_sub hY hfit, integral_add (h₁.const_mul a) (h₂.const_mul b),
    integral_const_mul, integral_const_mul, hmodel]
  ring

/-- **Adjusted Cochran's Q for pleiotropy in multivariable Mendelian randomization.** For a
finite set of variants, real fitted direct effects `a,b`, outcome associations `y`, exposure
associations `x₁,x₂`, sampling variances `vy,v₁,v₂` and within-variant exposure covariances `c`,
`Q_A = ∑ⱼ (yⱼ − (a x₁ⱼ + b x₂ⱼ))² / (vyⱼ + a² v₁ⱼ + b² v₂ⱼ + 2ab cⱼ)`.
The paper uses independent variants, separate outcome and exposure samples, efficient fitted
effects and positive adjusted variances. Computing the expression needs only the supplied
numbers. Division by zero contributes zero in Lean; an empty variant set gives zero.

Sources: Sanderson, Davey Smith, Windmeijer and Bowden (2019), “Testing instrument validity:
heterogeneity is ‘bad’”, Eq. (13), https://doi.org/10.1093/ije/dyy262. -/
noncomputable def adjustedCochranQ {ι : Type*} [Fintype ι] (a b : ℝ)
    (y x₁ x₂ vy v₁ v₂ c : ι → ℝ) : ℝ :=
  ∑ j, (y j - (a * x₁ j + b * x₂ j)) ^ 2 / adjustedVariance a b (vy j) (v₁ j) (v₂ j) (c j)

/-- At fixed real slopes and finite variant summaries, if every adjusted variance is nonnegative,
`Q_A` is the sum of the squared standardized residuals: each residual is divided by its adjusted
standard deviation, then squared. A zero adjusted variance contributes zero on both sides.

Sources: derived here from Sanderson, Davey Smith, Windmeijer and Bowden (2019), Eq. (13),
https://doi.org/10.1093/ije/dyy262. -/
theorem adjustedCochranQ_eq_sum_sq_standardized {ι : Type*} [Fintype ι]
    (a b : ℝ) (y x₁ x₂ vy v₁ v₂ c : ι → ℝ)
    (hv : ∀ j, 0 ≤ adjustedVariance a b (vy j) (v₁ j) (v₂ j) (c j)) :
    adjustedCochranQ a b y x₁ x₂ vy v₁ v₂ c =
      ∑ j, ((y j - (a * x₁ j + b * x₂ j)) /
        √(adjustedVariance a b (vy j) (v₁ j) (v₂ j) (c j))) ^ 2 :=
  Finset.sum_congr rfl fun j _ ↦ by rw [div_pow, Real.sq_sqrt (hv j)]

/-- For finitely many variants with positive adjusted variances and fixed real slopes,
`Q_A = 0` if and only if every observed outcome association is its two-exposure fitted value.
This is exact fit of the observed summaries, not a characterization of the population null.

Sources: derived here from Sanderson, Davey Smith, Windmeijer and Bowden (2019), Eq. (13),
https://doi.org/10.1093/ije/dyy262. -/
theorem adjustedCochranQ_eq_zero_iff {ι : Type*} [Fintype ι]
    (a b : ℝ) (y x₁ x₂ vy v₁ v₂ c : ι → ℝ)
    (hv : ∀ j, 0 < adjustedVariance a b (vy j) (v₁ j) (v₂ j) (c j)) :
    adjustedCochranQ a b y x₁ x₂ vy v₁ v₂ c = 0 ↔ ∀ j, y j = a * x₁ j + b * x₂ j := by
  unfold adjustedCochranQ
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ div_nonneg (sq_nonneg _) (hv j).le)]
  have hn (j : ι) : adjustedVariance a b (vy j) (v₁ j) (v₂ j) (c j) ≠ 0 := (hv j).ne'
  simp [div_eq_zero_iff, hn, sub_eq_zero]

/-- Interchanging the two exposures, their slopes, associations and variances leaves `Q_A`
unchanged for any finite family of real summaries. The shared exposure covariance is unchanged.

Sources: derived here from Sanderson, Davey Smith, Windmeijer and Bowden (2019), Eq. (13),
https://doi.org/10.1093/ije/dyy262. -/
theorem adjustedCochranQ_swap {ι : Type*} [Fintype ι]
    (a b : ℝ) (y x₁ x₂ vy v₁ v₂ c : ι → ℝ) : adjustedCochranQ b a y x₂ x₁ vy v₂ v₁ c =
    adjustedCochranQ a b y x₁ x₂ vy v₁ v₂ c := by
  unfold adjustedCochranQ
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [add_comm (b * x₂ j) (a * x₁ j)]
  congr 1
  unfold adjustedVariance
  ring

/-- For any finite family of real variant summaries and fixed real slopes, recoding each
variant's effect allele with a sign `sⱼ` satisfying `sⱼ² = 1` leaves `Q_A` unchanged: multiply
that variant's outcome and both exposure associations by its sign, leaving their sampling
variances and within-variant exposure covariance unchanged.

Sources: derived here from Sanderson, Davey Smith, Windmeijer and Bowden (2019), Eq. (13),
https://doi.org/10.1093/ije/dyy262. -/
theorem adjustedCochranQ_recode {ι : Type*} [Fintype ι]
    (a b : ℝ) (y x₁ x₂ vy v₁ v₂ c : ι → ℝ) (s : ι → ℝ) (hs : ∀ j, s j ^ 2 = 1) :
    adjustedCochranQ a b (fun j ↦ s j * y j) (fun j ↦ s j * x₁ j) (fun j ↦ s j * x₂ j)
      vy v₁ v₂ c = adjustedCochranQ a b y x₁ x₂ vy v₁ v₂ c := by
  unfold adjustedCochranQ
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only
  rw [show s j * y j - (a * (s j * x₁ j) + b * (s j * x₂ j)) =
    s j * (y j - (a * x₁ j + b * x₂ j)) by ring, mul_pow, hs j, one_mul]

/-- For any finite set of real variant summaries, setting the second direct effect to zero
reduces `Q_A` to the single-exposure sum with denominator `vyⱼ + a² v₁ⱼ`, regardless of the
second exposure's associations, variances or covariances. Division is totalized at zero.

Sources: Sanderson, Davey Smith, Windmeijer and Bowden (2019), discussion after Eq. (13),
https://doi.org/10.1093/ije/dyy262; specialization derived here. -/
theorem adjustedCochranQ_zero_second {ι : Type*} [Fintype ι]
    (a : ℝ) (y x₁ x₂ vy v₁ v₂ c : ι → ℝ) : adjustedCochranQ a 0 y x₁ x₂ vy v₁ v₂ c =
    ∑ j, (y j - a * x₁ j) ^ 2 / (vy j + a ^ 2 * v₁ j) := by
  simp [adjustedCochranQ, adjustedVariance]

end MendelianRandomization
