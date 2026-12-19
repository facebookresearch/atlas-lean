/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.StochasticDominationCharacterizations

/-!
# Tests for the characterizations and closure properties of stochastic domination

* On `ℕ`: the Dirac mass at `1` is dominated by the Dirac mass at `2` (by tails) but not
  conversely; the successor map, convolution and the integral of the identity respect the
  domination; and mutual domination of finite measures gives equality.
* On `ℝ`: the Dirac mass at `0` is dominated by the Dirac mass at `1` through a coupling of two
  constant maps, so their distribution functions compare the other way and the means compare.
-/

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set
open scoped ENNReal

namespace MathlibExtTest.Probability.StochasticDominationCharacterizations

/-- On `ℕ`, the Dirac mass at `1` is dominated by the Dirac mass at `2`: compare tails. -/
theorem dirac_one_le_dirac_two :
    (dirac 1 : Measure ℕ).IsStochasticallyDominated (dirac 2) := by
  rw [isStochasticallyDominated_iff_measure_Ici_le]
  intro n
  rw [dirac_apply' _ MeasurableSet.of_discrete, dirac_apply' _ MeasurableSet.of_discrete]
  by_cases h : n ≤ 1
  · have h2 : n ≤ 2 := by omega
    simp [h, h2]
  · simp [h]

/-- The Dirac mass at `2` is not dominated by the Dirac mass at `1`: the tail `[2, ∞)` has mass
`1` and `0`. -/
example : ¬ (dirac 2 : Measure ℕ).IsStochasticallyDominated (dirac 1) := by
  rw [isStochasticallyDominated_iff_measure_Ici_le]
  intro h
  have := h 2
  rw [dirac_apply' _ MeasurableSet.of_discrete, dirac_apply' _ MeasurableSet.of_discrete] at this
  simp at this

/-- The successor map preserves the domination. -/
example : ((dirac 1 : Measure ℕ).map Nat.succ).IsStochasticallyDominated
    ((dirac 2 : Measure ℕ).map Nat.succ) :=
  dirac_one_le_dirac_two.map measurable_from_top fun _ _ h => Nat.succ_le_succ h

/-- Convolution: `δ₁ ∗ δ₁` is dominated by `δ₂ ∗ δ₂`. -/
example : ((dirac 1 : Measure ℕ) ∗ dirac 1).IsStochasticallyDominated (dirac 2 ∗ dirac 2) :=
  dirac_one_le_dirac_two.conv dirac_one_le_dirac_two

/-- Monotone integrals: the mean of `δ₁` is at most that of `δ₂`, through the characterization
by monotone functions with values in `[0, ∞]`. -/
example : ∫⁻ n, (n : ℝ≥0∞) ∂(dirac 1 : Measure ℕ) ≤ ∫⁻ n, (n : ℝ≥0∞) ∂(dirac 2 : Measure ℕ) :=
  dirac_one_le_dirac_two.lintegral_le measurable_from_top fun _ _ h => Nat.cast_le.2 h

/-- Mutual domination of finite measures on `ℕ` gives equality. -/
example (ν μ : Measure ℕ) [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    (h₁ : ν.IsStochasticallyDominated μ) (h₂ : μ.IsStochasticallyDominated ν) : ν = μ :=
  h₁.antisymm_nat h₂

/-- On `ℝ`, the Dirac mass at `0` is dominated by the Dirac mass at `1`: couple the constant maps
`0 ≤ 1` on a one-point space. -/
theorem dirac_zero_le_dirac_one :
    (dirac 0 : Measure ℝ).IsStochasticallyDominated (dirac 1) := by
  have h := isStochasticallyDominated_map_of_ae_le (P := (dirac () : Measure Unit))
    (X := fun _ => (1 : ℝ)) (Y := fun _ => (0 : ℝ)) aemeasurable_const aemeasurable_const
    (Filter.Eventually.of_forall fun _ => zero_le_one)
  simpa [Measure.map_const] using h

/-- Hence the distribution functions compare the other way. -/
example (x : ℝ) : cdf (dirac 1) x ≤ cdf (dirac 0) x :=
  isStochasticallyDominated_iff_cdf_le.1 dirac_zero_le_dirac_one x

/-- And the identity, a monotone integrable function, has the larger mean under `δ₁`. -/
example : ∫ x, x ∂(dirac 0 : Measure ℝ) ≤ ∫ x, x ∂(dirac 1 : Measure ℝ) :=
  dirac_zero_le_dirac_one.integral_le measurable_id monotone_id (integrable_dirac (by simp))
    (integrable_dirac (by simp))

end MathlibExtTest.Probability.StochasticDominationCharacterizations
