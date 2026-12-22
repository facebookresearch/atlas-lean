/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.RadialDrift
import MathlibExt.Analysis.ODE.PlanarFlowStability
import MathlibExt.Topology.ConwayKnotShared
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace MathlibExtTest.Analysis.ODE.RadialDrift

open MathlibExt.Analysis.ODE
open MathlibExt.Analysis.ODE.PlanarFlowStability (IsPeriodicOrbit)
open MathlibExt.Topology.ConwayKnotShared.KnotTheory (circle1)

-- Inside the circle the squared radial factor is positive: at `(1/2, 0)` it is `(1/4 - 1)^2`.
example : radialDriftField 2 (1 / 2, 0) = (9 / 32, -1 / 2) := by
  norm_num [radialDriftField]

-- Outside the circle the first-power radial factor is positive: at `(2, 0)` it is `3`.
example : radialDriftField 1 (2, 0) = (6, -2) := by
  norm_num [radialDriftField]

-- For `k ≥ 1` the radial term vanishes on the unit circle, leaving the rotation `(y, -x)`.
example {k : ℕ} (hk : 1 ≤ k) {p : ℝ × ℝ} (hp : p ∈ circle1) :
    radialDriftField k p = (p.2, -p.1) := by
  have h : p.1 ^ 2 + p.2 ^ 2 - 1 = 0 := by
    have h1 : p.1 ^ 2 + p.2 ^ 2 = 1 := hp
    linarith
  simp [radialDriftField, h, zero_pow (Nat.one_le_iff_ne_zero.mp hk)]

-- For `k ≥ 1`, `(sin t, cos t)` traces the unit circle as a periodic orbit of the field: the
-- first item of both statements about the two systems.
example {k : ℕ} (hk : 1 ≤ k) :
    IsPeriodicOrbit (radialDriftField k) Set.univ (fun t => (Real.sin t, Real.cos t)) := by
  refine ⟨fun t => ?_, fun _ => Set.mem_univ _, ⟨2 * Real.pi, Real.two_pi_pos, fun t => ?_⟩,
    ⟨Real.pi / 2, ?_⟩⟩
  · have hv : radialDriftField k (Real.sin t, Real.cos t) = (Real.cos t, -Real.sin t) := by
      simp [radialDriftField, zero_pow (Nat.one_le_iff_ne_zero.mp hk)]
    show HasDerivAt _ (radialDriftField k (Real.sin t, Real.cos t)) t
    rw [hv]
    exact (Real.hasDerivAt_sin t).prodMk (Real.hasDerivAt_cos t)
  · simp [Real.sin_add_two_pi, Real.cos_add_two_pi]
  · simp

end MathlibExtTest.Analysis.ODE.RadialDrift
