/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PDE.MidpointAlignment

/-! # Boundary cases of the spherical midpoint rule -/

open MeasureTheory ProbabilityTheory InnerProductGeometry Metric MidpointAlignment

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "S" => sphere (0 : V) 1

-- The input directions can coincide: the outgoing displacement then vanishes exactly.
example {K : Kernel (S × S) S} [IsMarkovKernel K] (hK : IsMidpointKernel K) (x : S) :
    ∫ z, angle (x : V) (z : V) ^ 2 ∂K (x, x) = 0 := by
  simpa [angle_self (ne_zero_of_mem_unit_sphere x)] using hK.integral_angle_sq x x

-- At the cut locus the output law is arbitrary on the equator, not a chosen point.
example {K : Kernel (S × S) S} [IsMarkovKernel K] (hK : IsMidpointKernel K) (x y : S)
    (hy : (y : V) = -(x : V)) : ∫ z, angle (x : V) (z : V) ^ 2 ∂K (x, y) = Real.pi ^ 2 / 4 := by
  simpa only [hy, angle_self_neg_of_ne_zero (ne_zero_of_mem_unit_sphere x)] using
    hK.integral_angle_sq x y
