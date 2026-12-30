/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.EarlyStateBackwardUniqueness.Bounds

open MeasureTheory Set
open Domains.Biology.CancerGenomics.CahnHilliardEarlyStates
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

example {n : ℕ} {d : Data n} (h : StandingAssumptions d) {φ₀ σ₀ : E n → ℝ}
    {φ μ σ : ℝ → E n → ℝ} (hs : IsStrongSolution d φ₀ σ₀ φ μ σ) :
    ∃ C : ℝ, ∀ᵐ x ∂(volume.restrict d.Ω), |φ d.T x| ≤ C := by
  obtain ⟨_, _, _, hc, _⟩ := hs.1
  obtain ⟨C, _, hC⟩ := hs.2.2.1.uniform_bound h hc hs.2.1
  exact ⟨C, hC d.T (right_mem_Icc.mpr h.T_pos.le)⟩
