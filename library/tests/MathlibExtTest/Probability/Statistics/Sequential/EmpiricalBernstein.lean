/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.Sequential.EmpiricalBernstein
import Mathlib.Tactic

open MeasureTheory
open scoped ProbabilityTheory
open MathlibExt.Probability.Statistics

-- At the left endpoint of the allowed residual interval the one-step bound is an equality.
example (c l : ℝ) (hc : 0 < c) (hcl : c * l < 1) :
    Real.exp (l * (-c) - empiricalBernsteinPsi c l * (-c) ^ 2) = 1 - c * l := by
  have h : l * (-c) - empiricalBernsteinPsi c l * (-c) ^ 2 = Real.log (1 - c * l) := by
    simp only [empiricalBernsteinPsi, ite_eq_right hc.ne', neg_sq]
    field_simp [hc.ne']; ring
  rw [h, Real.exp_log (sub_pos.mpr hcl)]

-- A fixed tilt and a zero forecast give a directly computable radius for observations in [0,1].
example {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m} {X : ℕ → Ω → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hX : ∀ i, StronglyMeasurable[ℱ (i + 1)] (X i))
    (hx : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1) :
    1 - δ ≤ μ.real {ω | ∀ t : ℕ, 0 < t →
      |(∑ i ∈ Finset.range t, (X i ω - (μ[X i | ℱ i]) ω)) / t| <
        ((Real.log (1 / (δ / 2)) + empiricalBernsteinPsi 1 (1 / 2) *
          (∑ i ∈ Finset.range t, (X i ω) ^ 2)) / (1 / 2)) / t} := by
  have hb := isSubExponentialBoundary_linear (ℱ := ℱ) (μ := μ)
    (c := (1 : ℝ) - 0) (l := 1 / 2) (by norm_num) (by norm_num) (half_pos hδ)
  have h := empiricalBernstein_confidenceSequence (P := fun _ _ => 0) zero_lt_one hX
    (fun _ => stronglyMeasurable_const) hx (fun _ => .of_forall fun _ => ⟨le_rfl, zero_le_one⟩) hb
  simpa [two_mul] using h
