/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.ODE.RadialDriftRepelling

/-!
# Tests for the repelling unit circle of the radial-drift system

The explicit solution from `(1/2, 0)`, the conserved quantity it inherits, and two consequences
of the main theorem: the solution from `(1/2, 0)` tends to the origin, and the radius is
unbounded from `(2, 0)`.
-/

open Filter Set Topology
open MathlibExt.Analysis.ODE (radialDriftField)
open MathlibExt.Analysis.ODE.RadialDriftRepelling
open WantedExt.Dynamics.RadialDriftUnitCircle

-- The explicit solution from `(1/2, 0)` has squared radius `(1/4) / D(t)`, with
-- `D(t) = 1/4 + (3/4) e^{2t}`.
example (t : ℝ) :
    (curve (1 / 2, 0) t).1 ^ 2 + (curve (1 / 2, 0) t).2 ^ 2 =
      (1 / 4) / (1 / 4 + 3 / 4 * Real.exp (2 * t)) := by
  have hD : denom (1 / 2, 0) t = 1 / 4 + 3 / 4 * Real.exp (2 * t) := by
    simp only [denom]
    norm_num
  rw [curve_normSq _ (by rw [hD]; positivity), hD]
  norm_num

-- Every solution from `(1/2, 0)` on `[0, ∞)` tends to the origin.
example (γ : ℝ → ℝ × ℝ) (hγ0 : γ 0 = (1 / 2, 0))
    (hγ : IsIntegralCurveOn γ (fun _ => radialDriftField 1) (Ici 0)) :
    Tendsto γ atTop (𝓝 0) := by
  have h := unitCircle_repels_on_both_sides.2.2.2.1 (1 / 2, 0)
    (Real.sqrt_pos.2 (by norm_num)) (by rw [Real.sqrt_lt' one_pos]; norm_num)
  exact (h.2 γ hγ0 hγ).2.1

-- From `(2, 0)` the radius exceeds `10` along some solution.
example : ∃ T : ℝ, 0 ≤ T ∧ ∃ γ : ℝ → ℝ × ℝ, γ 0 = (2, 0) ∧
    IsIntegralCurveOn γ (fun _ => radialDriftField 1) (Icc 0 T) ∧
      10 < Real.sqrt ((γ T).1 ^ 2 + (γ T).2 ^ 2) := by
  have h := unitCircle_repels_on_both_sides.2.2.2.2 (2, 0)
    (by rw [Real.lt_sqrt zero_le_one]; norm_num)
  exact h.2 10
