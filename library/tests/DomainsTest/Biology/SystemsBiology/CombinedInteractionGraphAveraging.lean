/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.SystemsBiology.CombinedInteractionGraphAveraging
import Mathlib.Tactic.NormNum

/-! # Tests for the two closed switching classes -/

@[expose] public section

open CombinedInteractionGraph ProbabilityTheory
open scoped Real

-- Speeding up a flip does not open a transition between the two velocity classes.
example (ε : ℝ) : pairGenerator ε (false, false) (false, true) = ε⁻¹ ∧
    pairGenerator ε (false, false) (true, false) = 0 := by simp [pairGenerator]

-- At the origin both classes give the same density at time one, despite opposite velocities.
example : pairDensity 1 0 (false, true) = pairDensity 1 0 (true, false) := by
  norm_num [pairDensity, pairVelocity, cauchyPDFReal]
