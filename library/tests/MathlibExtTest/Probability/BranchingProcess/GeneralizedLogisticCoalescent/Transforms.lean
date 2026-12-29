/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BranchingProcess.GeneralizedLogisticCoalescent.Transforms

open MeasureTheory ProbabilityTheory.SizeDependentBranching MathlibExt.Probability
open scoped NNReal

-- The second factorial moment of one individual vanishes.
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {s : ℝ} (hs : s ∈ Set.Ioo 0 1) :
    iteratedDeriv 2 (pgf (fun _ ↦ 1) μ) s = 0 := by
  rw [(iteratedDeriv_pgf (μ := μ) (X := fun _ ↦ 1) measurable_const 2 hs).2]
  simp

example {Λ : ℕ → ℕ → ℕ → ℝ≥0} {ρ : ℕ → ℝ≥0} {T : ℕ → Steps → ℝ≥0}
    (h : IsGeneralizedLogistic Λ ρ T) {v : ℝ} (hv : 0 < v) :
    iteratedDeriv 1 (laplaceLimit ρ) v ≤ 0 := by
  have he := (Splitting.laplace_deriv h hv 1).2
  have hn : 0 ≤ (-1 : ℝ) ^ 1 * iteratedDeriv 1 (laplaceLimit ρ) v := by
    rw [he]
    apply integral_nonneg_of_ae
    filter_upwards [h.ae_tendsto_martingaleLimit] with ω hw
    exact mul_nonneg (pow_nonneg hw.1.le _) (Real.exp_pos _).le
  simpa using hn
