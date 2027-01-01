/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.ODE.RadialDriftAttracting
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Tests for the unit circle that attracts only from inside

The unit circle as a polar curve of the squared-factor system, the squared radius along it, and
three consequences of the main theorem: a solution from `(1/2, 0)` exists, its radius tends to
`1`, and the radius is unbounded from `(2, 0)`.
-/

open Filter Set Topology
open MathlibExt.Analysis.ODE (radialDriftField)
open MathlibExt.Analysis.ODE.RadialDriftAttracting
open WantedExt.Dynamics.RadialDriftUnitCircle

-- With constant radius `1` the polar curve is the unit circle, and it solves the system for
-- every power of the radial factor.
example (k : ℕ) (hk : k ≠ 0) (φ₀ t : ℝ) :
    HasDerivAt (fun s => (1 * Real.cos (φ₀ - s), 1 * Real.sin (φ₀ - s)))
      (radialDriftField k (1 * Real.cos (φ₀ - t), 1 * Real.sin (φ₀ - t))) t :=
  hasDerivAt_polarCurve k (R := fun _ => 1) (by simpa [zero_pow hk] using hasDerivAt_const t 1)

-- Along the circle traced by `(sin t, cos t)` the squared radius has derivative `0`.
example (t : ℝ) :
    HasDerivWithinAt (fun u => (Real.sin u, Real.cos u).1 ^ 2 + (Real.sin u, Real.cos u).2 ^ 2)
      0 univ t := by
  have hγ : HasDerivWithinAt (fun u => (Real.sin u, Real.cos u))
      (radialDriftField 2 (Real.sin t, Real.cos t)) univ t := by
    have h := (Real.hasDerivAt_sin t).prodMk (Real.hasDerivAt_cos t)
    convert h.hasDerivWithinAt using 1
    simp [radialDriftField, Real.sin_sq_add_cos_sq]
  convert hasDerivWithinAt_normSq 2 hγ using 1
  simp [Real.sin_sq_add_cos_sq]

-- A solution from `(1/2, 0)` exists for all `t ≥ 0`, and the radius of every such solution
-- tends to `1`.
example : ∃ γ : ℝ → ℝ × ℝ, γ 0 = (1 / 2, 0) ∧
    IsIntegralCurveOn γ (fun _ => radialDriftField 2) (Ici 0) := by
  have h := unitCircle_attracts_only_from_inside.2.2.2.1 (1 / 2, 0)
    (Real.sqrt_pos.2 (by norm_num)) (by rw [Real.sqrt_lt' one_pos]; norm_num)
  exact h.1

example (γ : ℝ → ℝ × ℝ) (hγ0 : γ 0 = (1 / 2, 0))
    (hγ : IsIntegralCurveOn γ (fun _ => radialDriftField 2) (Ici 0)) :
    Tendsto (fun t => Real.sqrt ((γ t).1 ^ 2 + (γ t).2 ^ 2)) atTop (𝓝 1) := by
  have h := unitCircle_attracts_only_from_inside.2.2.2.1 (1 / 2, 0)
    (Real.sqrt_pos.2 (by norm_num)) (by rw [Real.sqrt_lt' one_pos]; norm_num)
  exact (h.2 γ hγ0 hγ).2.1

-- From `(2, 0)` the radius exceeds `10` along some solution.
example : ∃ T : ℝ, 0 ≤ T ∧ ∃ γ : ℝ → ℝ × ℝ, γ 0 = (2, 0) ∧
    IsIntegralCurveOn γ (fun _ => radialDriftField 2) (Icc 0 T) ∧
      10 < Real.sqrt ((γ T).1 ^ 2 + (γ T).2 ^ 2) := by
  have h := unitCircle_attracts_only_from_inside.2.2.2.2 (2, 0)
    (by rw [Real.lt_sqrt zero_le_one]; norm_num)
  exact h.2 10
