/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.TwoTypePopulationLimits

open MeasureTheory ProbabilityTheory Filter Topology
open Domains.Biology.CancerGenomics.TwoTypeBirthDeath
open WantedExt.Biology.CancerGenomics.TwoTypeBirthDeathWanted

-- With no founders the wild limit has the empty convolution law.
example : HasLaw (wildLimit 0 2 1) (Measure.dirac 0) noiseLaw :=
  (growthRateTrichotomy (A₀ := 0) (αA := 2) (βA := 1) (αB := 0) (βB := 0) (ν := 1)
    (by norm_num) (by norm_num) le_rfl le_rfl (by norm_num) one_pos).1.2.1

-- Immortal, nondividing clones still contribute at the wild growth scale.
example (n : ℕ) : ∀ᵐ ω ∂noiseLaw,
    Tendsto (fun t ↦ Real.exp (-t) * mutantSize n 1 0 0 0 1 t ω) atTop
      (𝓝 (wildLimit n 1 0 ω)) := by
  simpa using (growthRateTrichotomy (A₀ := n) (αA := 1) (βA := 0) (αB := 0) (βB := 0)
    (ν := 1) zero_le_one le_rfl le_rfl le_rfl (by norm_num) one_pos).2.1.1 (by norm_num)

-- The neutral total-size normalization is logarithmic, not a power of the threshold.
example : ∀ᵐ ω ∂noiseLaw, 0 < wildLimit 1 1 0 ω →
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log n *
      (n - mutantSize 1 1 0 1 0 1 (totalHittingTime 1 1 0 1 0 1 n ω) ω)) atTop (𝓝 1) := by
  simpa using (growthRateTrichotomy (A₀ := 1) (αA := 1) (βA := 0) (αB := 1) (βB := 0)
    (ν := 1) zero_le_one le_rfl zero_le_one le_rfl (by norm_num) one_pos).2.2.2.2.1 rfl

-- Faster mutants at twice the wild growth rate give the inverse-square wild-size scaling.
example : ∀ᵐ ω ∂noiseLaw, 0 < wildLimit 1 1 0 ω →
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(2 : ℝ)) *
      mutantSize 1 1 0 2 0 1 (wildHittingTime 1 1 0 n ω) ω) atTop
      (𝓝 (mutantLimit 1 1 0 2 0 1 ω * wildLimit 1 1 0 ω ^ (-(2 : ℝ)))) := by
  simpa using (growthRateTrichotomy (A₀ := 1) (αA := 1) (βA := 0) (αB := 2) (βB := 0)
    (ν := 1) zero_le_one le_rfl (by norm_num) le_rfl (by norm_num) one_pos).2.2.1.2.2 (by norm_num)
