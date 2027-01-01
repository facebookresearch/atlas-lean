/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.FunctionalAnalysis.PositiveCompactEigenfunctional
import MathlibExt.MeasureTheory.Function.L1PositiveDual

open MeasureTheory
open scoped ENNReal

-- The abstract argument applies in dimension one, where the source uses dimension > 1.
example : ∃ F : ℝ →L[ℝ] ℝ, F ≠ 0 ∧ (∀ x, 0 ≤ x → 0 ≤ F x) ∧ ∀ x, F x = 1 * F x := by
  let A : ℝ →L[ℝ] ℝ := 1
  have hr : gelfandRadius A = 1 := gelfandRadius_one
  have h := ContinuousLinearMap.exists_nonneg_eigenfunctional_of_gelfandRadius_pos A
    (fun _ hx => hx) (isCompactOperator_of_locallyCompactSpace_dom A)
    (ContinuousLinearMap.id ℝ ℝ) (fun _ hx => (Real.norm_of_nonneg hx).symm)
    (by rw [hr]; exact zero_lt_one)
  simpa only [hr, A, one_apply_eq_self] using h

-- The positive dual representation has no finite-measure hypothesis.
example {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (F : Lp ℝ 1 μ →L[ℝ] ℝ) (hF : ∀ f, 0 ≤ f → 0 ≤ F f) :
    ∃ ψ : Lp ℝ ∞ μ, 0 ≤ᵐ[μ] ψ ∧ ∀ f : Lp ℝ 1 μ,
      F f = ∫ x, ψ x * f x ∂μ :=
  exists_nonneg_Linfty_density_of_positiveL1Functional F hF
