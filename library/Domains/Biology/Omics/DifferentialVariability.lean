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

/-- **Differential variability decision rule.** Let `Q` be a measure on pairs `(u, v)` of real
numbers and let the tolerance `ψ₀` and threshold `α_R` be real. Put `π = Q.real {u - v > 0}`,
where `Q.real` gives an event's mass as a real number, with infinite mass sent to zero. The rule
holds exactly when `Q.real {|u - v| > ψ₀} > α_R` if `ψ₀ ≠ 0`, and when
`2 max{π, 1 - π} - 1 > α_R` if `ψ₀ = 0`. Neither finiteness nor absence of ties is assumed; at
negative tolerance the tail event is the whole space. In the test, `Q` is the joint posterior
probability law of the two residual over-dispersions and `ψ₀ ≥ 0`. The threshold is supplied.

Source: Eling et al., *Correcting the mean-variance dependency for differential variability testing
using single-cell RNA sequencing data*, Cell Systems 7(3) (2018), STAR Methods, Equations 34–35,
https://doi.org/10.1016/j.cels.2018.06.011, for the positive- and zero-tolerance rules. -/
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
