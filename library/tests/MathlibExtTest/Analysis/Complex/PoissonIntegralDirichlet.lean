/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.PoissonIntegralDirichlet

/-!
# Tests for the Dirichlet problem on a disc via the Poisson integral
-/

@[expose] public section

open Complex Metric Filter Topology

namespace MathlibExtTest.Analysis.Complex.PoissonIntegralDirichlet

-- The kernel on the disc of centre `1` and radius `2`: nonnegative on the circle and of average
-- one; constants are reproduced.
example (ζ : ℂ) (hζ : ζ ∈ sphere (1 : ℂ) 2) : 0 ≤ poissonKernel 1 (1 / 2) ζ :=
  poissonKernel_nonneg hζ (by rw [mem_ball, dist_eq_norm]; norm_num)

example : Real.circleAverage (poissonKernel 1 0) 1 2 = 1 :=
  circleAverage_poissonKernel (by rw [mem_ball, dist_eq_norm]; norm_num)

example : poissonIntegral (fun _ ↦ (3 : ℝ)) 0 1 (1 / 2) = 3 :=
  poissonIntegral_const 3 (by simp; norm_num)

-- The Poisson integral is the real part of the Herglotz integral off the circle, here at a point
-- outside the unit disc.
example : poissonIntegral (fun z ↦ z.re) 0 1 2 = (herglotzIntegral (fun z ↦ z.re) 0 1 2).re :=
  poissonIntegral_eq_re_herglotzIntegral (continuous_re.continuousOn.circleIntegrable zero_le_one)
    (by simp)

-- The Dirichlet problem on the unit disc with data `Re`, a value on the circle, and the radial
-- limit at `1`.
example : InnerProductSpace.HarmonicContOnCl (poissonExtension (fun z ↦ z.re) 0 1) (ball 0 1) ∧
    Set.EqOn (poissonExtension (fun z ↦ z.re) 0 1) (fun z ↦ z.re) (sphere 0 1) :=
  dirichletProblem_poissonExtension one_pos continuous_re.continuousOn

example : poissonExtension (fun z ↦ z.re) 0 1 I = 0 := by
  rw [poissonExtension_eq_of_mem_sphere (by simp)]
  simp

example :
    Tendsto (fun r : ℝ ↦ poissonIntegral (fun z ↦ z.re) 0 1 (r • (1 : ℂ))) (𝓝[<] 1) (𝓝 1) := by
  simpa using tendsto_poissonIntegral_radial one_pos continuous_re.continuousOn (c := 0)
    (ζ₀ := 1) (by simp)

-- The Dirichlet problem on the disc of centre `1` and radius `2` with data `‖z‖`, and its boundary
-- value at `3`.
example : InnerProductSpace.HarmonicContOnCl (poissonExtension (fun z ↦ ‖z‖) 1 2) (ball 1 2) ∧
    Set.EqOn (poissonExtension (fun z ↦ ‖z‖) 1 2) (fun z ↦ ‖z‖) (sphere 1 2) :=
  dirichletProblem_poissonExtension two_pos continuous_norm.continuousOn

example : poissonExtension (fun z ↦ ‖z‖) 1 2 3 = 3 := by
  rw [poissonExtension_eq_of_mem_sphere (by norm_num [dist_eq_norm])]
  norm_num

-- The extension is continuous on the closed disc, and tends to the data at a boundary point.
example : ContinuousOn (poissonExtension (fun z ↦ ‖z‖) 1 2) (closedBall 1 2) :=
  continuousOn_poissonExtension two_pos continuous_norm.continuousOn

example : Tendsto (poissonExtension (fun z ↦ ‖z‖) 1 2) (𝓝[closedBall 1 2] 3) (𝓝 ‖(3 : ℂ)‖) :=
  tendsto_poissonExtension_nhdsWithin_closedBall two_pos continuous_norm.continuousOn
    (by norm_num [dist_eq_norm])

end MathlibExtTest.Analysis.Complex.PoissonIntegralDirichlet
