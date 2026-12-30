/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BranchingProcess.GeneralizedLogisticCoalescent.LimitClock

open ProbabilityTheory.SizeDependentBranching Filter Topology
open scoped NNReal ENNReal

example {Λ : ℕ → ℕ → ℕ → ℝ≥0} {ρ : ℕ → ℝ≥0} {T : ℕ → Steps → ℝ≥0}
    (h : IsGeneralizedLogistic Λ ρ T) :
    Tendsto (fun κ ↦ (Λ κ 1 0 : ℝ≥0∞)) atTop (𝓝 0) := by
  simpa [h.deathRate_eq_zero] using h.tendsto_rate one_pos 0

-- A unit death rate rules out the intrinsic law even with binary splitting at rate two.
example (Λ : ℕ → ℕ → ℕ → ℝ≥0) (T : ℕ → Steps → ℝ≥0) :
    ¬ IsGeneralizedLogistic Λ (fun i ↦ if i = 0 then 1 else if i = 2 then 2 else 0) T :=
  fun h ↦ (one_ne_zero : (1 : ℝ≥0) ≠ 0) h.deathRate_eq_zero
