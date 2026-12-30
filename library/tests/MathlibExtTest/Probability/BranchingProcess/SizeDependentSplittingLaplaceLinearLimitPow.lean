/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BranchingProcess.SizeDependentSplittingLaplaceLinearLimitPow

/-!
# Tests for the branching property of the linear replication limit
-/

open MeasureTheory MathlibExt.Probability.SizeDependentSplitting
open WantedExt.Probability.BranchingProcess.SizeDependentSplittingWanted

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {U : ℕ → ℕ → Ω → ℝ}

-- Two independent groups of founders give a product of Laplace transforms.
example (hU : IsUniformArray U μ) (m n : ℕ) (s : ℝ) (hs : 0 ≤ s) :
    ∫ ω, Real.exp (-s * linearLimit (1 / 2) U (m + n) ω) ∂μ =
      (∫ ω, Real.exp (-s * linearLimit (1 / 2) U m ω) ∂μ) *
      (∫ ω, Real.exp (-s * linearLimit (1 / 2) U n ω) ∂μ) := by
  have h := fun k => laplace_linearLimit_pow hU (v := 1 / 2) (by norm_num) (by norm_num) k s hs
  rw [h (m + n), h m, h n, pow_add]

-- At certain splitting, the single-founder limit equals one almost surely.
example (hU : IsUniformArray U μ) (z : ℕ) (s : ℝ) (hs : 0 ≤ s) :
    ∫ ω, Real.exp (-s * linearLimit 1 U z ω) ∂μ = Real.exp (-s) ^ z := by
  rw [laplace_linearLimit_pow hU zero_lt_one le_rfl z s hs]
  have h : (∫ ω, Real.exp (-s * linearLimit 1 U 1 ω) ∂μ) = ∫ _ : Ω, Real.exp (-s) ∂μ := by
    apply integral_congr_ae
    filter_upwards [linearLimit_ae_eq_of_one hU 1] with ω hω
    simp [hω]
  rw [h]
  simp
