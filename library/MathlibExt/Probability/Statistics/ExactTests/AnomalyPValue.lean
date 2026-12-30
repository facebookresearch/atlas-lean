/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Decision.BinaryCostAdapter
public import MathlibExt.Probability.Statistics.ExactTests.TailPValue
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Likelihood-ratio p-values for anomaly detection

The nominal law assigns mass only to the part of the cube with positive nominal density.
A test point can still have zero nominal density. At such a point a positive mixing density
gives an infinite ratio and a zero p-value, while a common zero leaves both undefined.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace MathlibExt.Probability.Statistics.ExactTests

noncomputable section

/-- A nominal density and a known mixing density on the unit cube in positive dimension.
Both are nonnegative and integrate to one against Lebesgue measure on the cube. The mixing
density is also measurable for the nominal law, with measurability taken up to null sets.
There is no relative open ball with positive nominal density and constant nonzero ratio.
This last condition restricts the model even though evaluating a tail needs no regularity of
the level sets.

Source: M. Zhao and V. Saligrama, [*Anomaly Detection with Score functions based on Nearest
Neighbor Graphs*](https://proceedings.neurips.cc/paper_files/paper/2009/file/996a7fa078cc36c46d02f9af3bef918b-Paper.pdf),
Advances in Neural Information Processing Systems 22 (2009), §3, Definition 1 and the paragraph
following it, p. 4 (not read; unverified). -/
structure AnomalyModel (d : ℕ) [NeZero d] where
  /-- The nominal density on the cube. -/
  f₀ : (Fin d → ℝ) → ℝ
  /-- The known mixing density on the cube. -/
  f₁ : (Fin d → ℝ) → ℝ
  /-- Both densities are pointwise nonnegative on the cube. -/
  nonneg : ∀ x ∈ Icc (0 : Fin d → ℝ) 1, 0 ≤ f₀ x ∧ 0 ≤ f₁ x
  /-- Lebesgue measurability of the nominal density on the cube. -/
  nominalMeas : AEMeasurable f₀ (volume.restrict (Icc 0 1))
  /-- Lebesgue measurability of the mixing density on the cube. -/
  mixingMeas : AEMeasurable f₁ (volume.restrict (Icc 0 1))
  /-- The nominal density has unit integral. -/
  nominalMass : ∫⁻ x in Icc 0 1, ENNReal.ofReal (f₀ x) = 1
  /-- The mixing density has unit integral. -/
  mixingMass : ∫⁻ x in Icc 0 1, ENNReal.ofReal (f₁ x) = 1
  /-- The mixing density is also measurable up to nominal null sets. -/
  known : AEMeasurable f₁ ((volume.restrict (Icc 0 1)).withDensity
    (fun x => ENNReal.ofReal (f₀ x)))
  /-- No relative open ball with positive nominal density has a constant nonzero ratio. -/
  noFlat : ∀ x ∈ Icc (0 : Fin d → ℝ) 1, ∀ ε : ℝ, 0 < ε → ∀ c : ℝ, c ≠ 0 →
    ¬∀ y ∈ Metric.ball x ε ∩ Icc 0 1, 0 < f₀ y ∧ f₁ y / f₀ y = c

namespace AnomalyModel

variable {d : ℕ} [NeZero d] (M : AnomalyModel d)

/-- The nominal law, with density `f₀` relative to Lebesgue measure on the unit cube. -/
def nominal : Measure (Fin d → ℝ) :=
  (volume.restrict (Icc 0 1)).withDensity (fun x => ENNReal.ofReal (M.f₀ x))

/-- The nominal law is a probability measure by
`BinaryCostAdapter.isProbabilityMeasure_withDensity_of_lintegral_eq_one` applied to the
unit mass of `f₀` on the cube. -/
instance isProbabilityMeasure_nominal : IsProbabilityMeasure M.nominal :=
  Decision.BinaryCostAdapter.isProbabilityMeasure_withDensity_of_lintegral_eq_one
    (volume.restrict (Icc 0 1)) M.f₀ M.nominalMass

variable (η : Icc (0 : Fin d → ℝ) 1)

/-- At a point of the cube the ratio is `f₁ / f₀` for positive `f₀`, positive infinity
when only `f₀` vanishes, and undefined when both densities vanish.

Source: M. Zhao and V. Saligrama, [*Anomaly Detection with Score functions based on Nearest
Neighbor Graphs*](https://proceedings.neurips.cc/paper_files/paper/2009/file/996a7fa078cc36c46d02f9af3bef918b-Paper.pdf),
Advances in Neural Information Processing Systems 22 (2009), §3, Definition 1 and the paragraph
following it, p. 4 (not read; unverified). -/
def likelihoodRatio : Option (WithTop ℝ) :=
  if 0 < M.f₀ η then some ↑(M.f₁ η / M.f₀ η)
  else if 0 < M.f₁ η then some ⊤ else none

/-- The multivariate p-value of a test point in the cube is the nominal probability of
points with positive nominal density and likelihood ratio at least the observed ratio,
including all ties. A singular test point has p-value zero. A common zero has no p-value.

Source: M. Zhao and V. Saligrama, [*Anomaly Detection with Score functions based on Nearest
Neighbor Graphs*](https://proceedings.neurips.cc/paper_files/paper/2009/file/996a7fa078cc36c46d02f9af3bef918b-Paper.pdf),
Advances in Neural Information Processing Systems 22 (2009), §3, Definition 1 and the paragraph
following it, p. 4 (not read; unverified). -/
def pValue : Option ℝ :=
  (M.likelihoodRatio η).map fun r =>
    M.nominal.real {x ∈ Icc 0 1 | 0 < M.f₀ x ∧ r ≤ ↑(M.f₁ x / M.f₀ x)}

/-- At a point of positive nominal density, the p-value uses the inclusive upper tail
of the real quotient on the part of the cube with positive nominal density. -/
theorem pValue_of_pos (h : 0 < M.f₀ η) :
    M.pValue η = some (M.nominal.real
      {x ∈ Icc 0 1 | 0 < M.f₀ x ∧ M.f₁ η / M.f₀ η ≤ M.f₁ x / M.f₀ x}) := by
  simp [pValue, likelihoodRatio, h]

/-- At a test point of positive nominal density, the p-value equals `upperTailPValue`
for a count with nominal law `ν` if the observed cut selects the same points for the count
and the ratio throughout the cube where the nominal density is positive. -/
theorem pValue_eq_upperTailPValue (h : 0 < M.f₀ η)
    {N : (Fin d → ℝ) → ℕ} {ν : Measure ℕ} (hN : HasLaw N ν M.nominal)
    (horder : ∀ x ∈ Icc (0 : Fin d → ℝ) 1, 0 < M.f₀ x →
      (M.f₁ η / M.f₀ η ≤ M.f₁ x / M.f₀ x ↔ N η ≤ N x)) :
    M.pValue η = some (upperTailPValue ν N η) := by
  rw [M.pValue_of_pos η h, upperTailPValue, upperTail,
    ← hN.measureReal_eq (p := fun k => N η ≤ k) MeasurableSet.of_discrete]
  apply congrArg some
  apply measureReal_congr
  apply (ae_withDensity_iff' M.nominalMeas.ennreal_ofReal).mpr
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx hpos
  have hx₀ : 0 < M.f₀ x := ENNReal.ofReal_pos.mp (pos_of_ne_zero hpos)
  simp only [hx, hx₀, horder x hx hx₀, true_and]

/-- If the nominal density vanishes at the test point and the mixing density is positive,
the p-value is zero. -/
theorem pValue_of_singular (h₀ : M.f₀ η = 0) (h₁ : 0 < M.f₁ η) :
    M.pValue η = some 0 := by
  simp [pValue, likelihoodRatio, h₀, h₁]

/-- A point of the cube has no p-value exactly when both densities vanish there. -/
theorem pValue_eq_none_iff :
    M.pValue η = none ↔ M.f₀ η = 0 ∧ M.f₁ η = 0 := by
  obtain ⟨ha, hb⟩ := M.nonneg η η.property
  rcases ha.eq_or_lt with h₀ | h₀
  · rcases hb.eq_or_lt with h₁ | h₁
    · simp [pValue, likelihoodRatio, ← h₀, ← h₁]
    · simp [pValue, likelihoodRatio, ← h₀, h₁, h₁.ne']
  · simp [pValue, likelihoodRatio, h₀, h₀.ne']

end AnomalyModel
end
end MathlibExt.Probability.Statistics.ExactTests
