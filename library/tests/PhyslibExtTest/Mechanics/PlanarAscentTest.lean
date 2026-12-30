/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import PhyslibExt.Mechanics.PlanarAscent

/-!
# Tangential speed equation checks

Concrete consumers of `PhyslibExt.Mechanics.PlanarAscent`: an unpowered, drag-free vertical climb
whose speed decreases at rate `g`, the zero-length interval, and a horizontal flight whose speed
grows without thrust, which does not satisfy the equation.

## i. Overview

These are elaboration and non-vacuity checks, not new results.
-/

namespace PhyslibExtTest.Mechanics.PlanarAscent

open PhyslibExt.Mechanics.PlanarAscent Set

-- Vertical climb (γ = π/2) of unit mass with no thrust and no drag: `v t = 5 - g t`.
example (t_b g : ℝ) :
    SatisfiesTangentialSpeedEquation t_b g (fun _ => 1) (fun t => 5 - g * t) (fun _ => 0)
      (fun _ => 0) (fun _ => Real.pi / 2) := by
  refine ⟨by fun_prop, fun t _ => ⟨by fun_prop, ?_⟩⟩
  have hd : deriv (fun t : ℝ => 5 - g * t) t = -g := by simp
  rw [hd, Real.sin_pi_div_two]
  ring

-- On the zero-length interval every speed satisfies the equation: there is no interior time.
example (g : ℝ) (m v T D γ : ℝ → ℝ) : SatisfiesTangentialSpeedEquation 0 g m v T D γ := by
  refine ⟨?_, fun t ht => absurd (ht.1.trans ht.2) (lt_irrefl _)⟩
  rw [Icc_self]
  exact continuousOn_singleton _ _

-- Horizontal flight (γ = 0) of unit mass with no thrust and no drag cannot speed up: `v t = t`
-- does not satisfy the equation on `[0, 1]`.
example (g : ℝ) :
    ¬ SatisfiesTangentialSpeedEquation 1 g (fun _ => 1) (fun t => t) (fun _ => 0) (fun _ => 0)
      (fun _ => 0) := by
  rintro ⟨-, h⟩
  have := (h (1 / 2) ⟨by norm_num, by norm_num⟩).2
  simp at this

end PhyslibExtTest.Mechanics.PlanarAscent
