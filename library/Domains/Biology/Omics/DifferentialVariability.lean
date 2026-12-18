/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.ResidualOverdispersion

/-!
# The differential variability test on residual over-dispersion

In the BASiCS regression model, the over-dispersion `δ_i` of gene `i` satisfies
`log δ_i = f(μ_i) + ε_i`, where `f` is the mean–dispersion trend and `ε_i` the residual
over-dispersion (`Domains.Biology.Omics.ResidualOverdispersion`). For two populations `A` and
`B`, `log₂(δ_i^A / δ_i^B) = log₂(e) [(f^A(μ_i^A) - f^B(μ_i^B)) + (ε_i^A - ε_i^B)]`, and the
differential variability test thresholds the posterior law of the residual change
`ε_i^A - ε_i^B`, which is not confounded by the change in mean expression.

## Main definitions

* `IsDifferentiallyVariable Q ψ₀ α_R`: the decision rule, for the posterior law `Q` of
  `(ε_i^A, ε_i^B)`, a tolerance `ψ₀ ≥ 0` and a threshold `α_R`.

## Main results

* `isDifferentiallyVariable_iff_of_ne_zero`, `isDifferentiallyVariable_zero_iff`: the two
  branches of the rule, the second in terms of `π_i = Q(ε_i^A - ε_i^B > 0)`.
* `isDifferentiallyVariable_zero_iff_abs_sub`: without ties, the zero-tolerance rule compares
  the posterior probabilities of an increase and of a decrease.
* `isDifferentiallyVariable_of_threshold_le`, `isDifferentiallyVariable_of_tolerance_le`: a
  lower threshold, or a smaller positive tolerance, calls every gene that a higher one calls.
* `not_isDifferentiallyVariable_of_one_le`: a threshold `α_R ≥ 1` calls no gene.

Source: N. Eling, A. C. Richard, S. Richardson, J. C. Marioni, C. A. Vallejos, *Correcting the
mean-variance dependency for differential variability testing using single-cell RNA sequencing
data*, Cell Systems **7**(3) (2018), 284–294, STAR Methods, “Probabilistic Rule Associated to
the Differential Test”, Equations 33–35, https://doi.org/10.1016/j.cels.2018.06.011
(PMCID PMC6167088).
-/

@[expose] public noncomputable section

open MeasureTheory
open Domains.Biology.Omics.ResidualOverdispersion

namespace Domains.Biology.Omics.DifferentialVariability

/-- **Residual over-dispersion regression and the differential variability test.** Let `X_ij`
be the count of gene `i` in cell `j`, with
`X_ij ∣ μ_i, φ_j, ν_j, ρ_ij ∼ Poisson(φ_j ν_j μ_i ρ_ij)`, `ν_j ∼ Gamma(1/θ, 1/(s_j θ))` and
`ρ_ij ∼ Gamma(1/δ_i, 1/δ_i)` (shape, rate), where `μ_i > 0` is the mean expression of gene `i`,
`φ_j`, `s_j` are cell normalization factors, `θ` is the global technical noise and `δ_i > 0` the
biological over-dispersion. Under the regression prior `μ_i ∼ log-N(0, s_μ²)`,
`log δ_i = f(μ_i) + ε_i`, `ε_i ∼ t_η(0, σ²)` for an integer number of degrees of freedom `η ≥ 1`,
with trend
`f(μ) = α₀ + α₁ log μ + ∑_{l=1}^{L} β_l exp(-½ ((log μ - m_l)/h_l)²)` (fixed centres `m_l` and
widths `h_l`), `β ∣ σ² ∼ N(m_β, σ² V_β)` and `σ² ∼ Inv-Gamma(a_σ², b_σ²)`, the residual
over-dispersion is `ε_i = log δ_i - f(μ_i)`: positive when gene `i` varies more than the trend
predicts at its mean. For two populations `A`, `B`,
`log₂(δ_i^A / δ_i^B) = log₂(e) [(f^A(μ_i^A) - f^B(μ_i^B)) + (ε_i^A - ε_i^B)]`, a mean
contribution plus a residual change.

For the posterior law `Q` of `(ε_i^A, ε_i^B)` given the data, a tolerance `ψ₀` and a threshold
`α_R`, gene `i` is called differentially variable when `ψ₀ ≠ 0` and
`Q(|ε_i^A - ε_i^B| > ψ₀) > α_R`, or when `ψ₀ = 0` and `2 max{π_i, 1 - π_i} - 1 > α_R` with
`π_i = Q(ε_i^A - ε_i^B > 0)`. The test uses `ψ₀ ≥ 0`, with `α_R` calibrated to a target
expected false discovery rate; the rule is defined for every real `ψ₀` and `α_R`, and for a
negative `ψ₀` the tail branch reads the total mass of `Q`. -/
def IsDifferentiallyVariable (Q : Measure (ℝ × ℝ)) (ψ₀ αR : ℝ) : Prop :=
  if ψ₀ = 0 then αR < signStatistic Q else αR < tailProb Q ψ₀

/-- **The tail branch of the differential variability test.** For a law `Q` of `(ε^A, ε^B)`, a
nonzero tolerance `ψ₀` and a threshold `α_R`, the gene is called differentially variable if and
only if `Q(|ε^A - ε^B| > ψ₀) > α_R`. -/
theorem isDifferentiallyVariable_iff_of_ne_zero (Q : Measure (ℝ × ℝ)) {ψ₀ : ℝ} (hψ : ψ₀ ≠ 0)
    (αR : ℝ) : IsDifferentiallyVariable Q ψ₀ αR ↔ αR < tailProb Q ψ₀ := by
  simp [IsDifferentiallyVariable, hψ]

/-- **The zero-tolerance branch of the differential variability test.** For a law `Q` of
`(ε^A, ε^B)` and a threshold `α_R`, at tolerance `ψ₀ = 0` the gene is called differentially
variable if and only if `π > (1 + α_R)/2` or `π < (1 - α_R)/2`, where
`π = Q(ε^A - ε^B > 0)`. -/
theorem isDifferentiallyVariable_zero_iff (Q : Measure (ℝ × ℝ)) (αR : ℝ) :
    IsDifferentiallyVariable Q 0 αR ↔ (1 + αR) / 2 < upProb Q ∨ upProb Q < (1 - αR) / 2 := by
  simp only [IsDifferentiallyVariable, ↓reduceIte]
  exact lt_signStatistic_iff Q αR

/-- **Without ties the zero-tolerance test compares increase and decrease.** For a probability
law `Q` of `(ε^A, ε^B)` with `Q(ε^A = ε^B) = 0` and a threshold `α_R`, at tolerance `ψ₀ = 0` the
gene is called differentially variable if and only if
`|Q(ε^A - ε^B > 0) - Q(ε^A - ε^B < 0)| > α_R`. -/
theorem isDifferentiallyVariable_zero_iff_abs_sub (Q : Measure (ℝ × ℝ)) [IsProbabilityMeasure Q]
    (hQ : Q {p | p.1 = p.2} = 0) (αR : ℝ) :
    IsDifferentiallyVariable Q 0 αR ↔ αR < |upProb Q - Q.real {p | p.1 - p.2 < 0}| := by
  simp only [IsDifferentiallyVariable, ↓reduceIte, signStatistic_eq_abs_sub Q hQ]

/-- **Lowering the threshold keeps every call.** For a law `Q` of `(ε^A, ε^B)`, a tolerance `ψ₀`
and thresholds `α_R ≤ α_R'`, a gene called differentially variable at threshold `α_R'` is also
called at threshold `α_R`. -/
theorem isDifferentiallyVariable_of_threshold_le {Q : Measure (ℝ × ℝ)} {ψ₀ αR αR' : ℝ}
    (hα : αR ≤ αR') (h : IsDifferentiallyVariable Q ψ₀ αR') :
    IsDifferentiallyVariable Q ψ₀ αR := by
  unfold IsDifferentiallyVariable at h ⊢
  split_ifs at h ⊢ <;> exact lt_of_le_of_lt hα h

/-- **A smaller positive tolerance keeps every call.** For a finite law `Q` of `(ε^A, ε^B)`,
tolerances `0 < ψ₀' ≤ ψ₀` and a threshold `α_R`, a gene called differentially variable at
tolerance `ψ₀` is also called at tolerance `ψ₀'`. -/
theorem isDifferentiallyVariable_of_tolerance_le {Q : Measure (ℝ × ℝ)} [IsFiniteMeasure Q]
    {ψ₀ ψ₀' αR : ℝ} (hpos : 0 < ψ₀') (hle : ψ₀' ≤ ψ₀) (h : IsDifferentiallyVariable Q ψ₀ αR) :
    IsDifferentiallyVariable Q ψ₀' αR := by
  rw [isDifferentiallyVariable_iff_of_ne_zero Q (hpos.trans_le hle).ne'] at h
  rw [isDifferentiallyVariable_iff_of_ne_zero Q hpos.ne']
  exact lt_of_lt_of_le h (tailProb_antitone Q hle)

/-- **A threshold of one calls no gene.** For a probability law `Q` of `(ε^A, ε^B)`, every
tolerance `ψ₀` and a threshold `α_R ≥ 1`, no gene is called differentially variable, since both
`Q(|ε^A - ε^B| > ψ₀)` and `2 max{π, 1 - π} - 1` are at most `1`. -/
theorem not_isDifferentiallyVariable_of_one_le (Q : Measure (ℝ × ℝ)) [IsProbabilityMeasure Q]
    (ψ₀ : ℝ) {αR : ℝ} (hα : 1 ≤ αR) : ¬IsDifferentiallyVariable Q ψ₀ αR := by
  unfold IsDifferentiallyVariable
  split_ifs
  · exact not_lt.2 ((signStatistic_mem_Icc Q).2.trans hα)
  · exact not_lt.2 ((tailProb_mem_Icc Q ψ₀).2.trans hα)

end Domains.Biology.Omics.DifferentialVariability
