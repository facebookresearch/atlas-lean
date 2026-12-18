/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.FluidDynamics.PlanarPIV
import Mathlib.Tactic.NormNum

/-!
# Planar particle-image velocimetry checks

The estimate scales the displacement by `s / Δt`: a zero displacement gives the zero estimate,
and with `s = 3` and `Δt = 6` the estimate is half the displacement.
-/

public section

open WantedExt.Physics

namespace PhyslibExtTest.FluidDynamics.PlanarPIV

-- A zero displacement gives the zero velocity estimate.
example {Δt s : ℝ} (hΔt : 0 < Δt) (hs : 0 < s) :
    (planar_piv_displacement_estimator hΔt hs 0).val = 0 := by
  rw [(planar_piv_displacement_estimator hΔt hs 0).property, smul_zero]

-- With `s = 3` and `Δt = 6`, the estimate is half the displacement.
example (h6 : (0 : ℝ) < 6) (h3 : (0 : ℝ) < 3) (d : EuclideanSpace ℝ (Fin 2)) :
    (planar_piv_displacement_estimator h6 h3 d).val = (1 / 2 : ℝ) • d := by
  rw [(planar_piv_displacement_estimator h6 h3 d).property]
  norm_num

end PhyslibExtTest.FluidDynamics.PlanarPIV
