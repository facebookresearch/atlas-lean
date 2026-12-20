/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.PoissonLinearChain

/-!
# Tests for the Poisson linear-chain model

Values of `intensity`, `stageKernel`, `survival` and `eventDensity` at small stage indices,
on the diagonal and for a constant rate.
-/

open Domains.Biology.Epidemiology.PoissonLinearChain

/-- No intensity accumulates between equal times. -/
example (r : ℝ → ℝ) (t : ℝ) : intensity r t t = 0 := by
  simp [intensity]

/-- A constant rate `c` accumulates `(t - τ) * c`. -/
example (c t τ : ℝ) : intensity (fun _ => c) t τ = (t - τ) * c := by
  simp [intensity]

/-- The first stage weight is the probability of no event. -/
example (r : ℝ → ℝ) (t τ : ℝ) : stageKernel r 1 t τ = Real.exp (-intensity r t τ) := by
  simp [stageKernel]

/-- On the diagonal the first stage weight is one and the later ones vanish. -/
example (r : ℝ → ℝ) (t : ℝ) : stageKernel r 1 t t = 1 ∧ stageKernel r 2 t t = 0 := by
  simp [stageKernel, intensity]

/-- Survival through fewer than one event is the first stage weight. -/
example (r : ℝ → ℝ) (t τ : ℝ) : survival r 1 t τ = stageKernel r 1 t τ := by
  simp [survival]

/-- Survival through fewer than two events adds the second stage weight. -/
example (r : ℝ → ℝ) (t τ : ℝ) :
    survival r 2 t τ = stageKernel r 1 t τ + stageKernel r 2 t τ := by
  simp [survival, Finset.sum_Icc_succ_top]

/-- The event density at a zero rate vanishes. -/
example (k : ℕ) (t τ : ℝ) : eventDensity (fun _ => 0) k t τ = 0 := by
  simp [eventDensity]
