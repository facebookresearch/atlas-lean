/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.JumpHoldBackward

/-! Killing at the initial state allows arbitrary payoffs, even at time zero. -/

open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion.JumpHold
open MeasureTheory ProbabilityTheory Filter Set

example (K : ℕ → PMF ℕ) (g : ℕ → ℝ) (x : ℕ)
    (hne : ∀ᵐ ω ∂inputMeasure K, Tendsto (jumpTime (fun _ => 1) x ω) atTop atTop) :
    (∫ ω, {ω | ∀ j, jumpTime (fun _ => 1) x ω j ≤ 0 → ctmcJumpChain x ω j ∉ univ}.indicator
      (fun ω => g (path (fun _ => 1) x ω 0)) ω ∂inputMeasure K) = 0 := by
  exact integral_indicator_path_of_backward (A := univ) (φ := fun _ _ => 0) (g := g)
    (fun _ => one_pos) (fun _ => continuousOn_const) (by simp) (by simp) (by simp)
    (fun _ => continuousOn_const) (by simp) x le_rfl hne
