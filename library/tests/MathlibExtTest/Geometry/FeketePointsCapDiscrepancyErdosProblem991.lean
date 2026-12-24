/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.FeketePointsCapDiscrepancyErdosProblem991

namespace MathlibExtTest.Geometry.FeketePointsCapDiscrepancyErdosProblem991

open MathlibExt.Geometry.FeketePointsCapDiscrepancyErdosProblem991Wanted
open MathlibExt.Geometry.SphericalCapDiscrepancyErdosProblem988Wanted
open Filter
open scoped Topology

private noncomputable def north : UnitSphere :=
  ⟨EuclideanSpace.single (0 : Fin 3) (1 : ℝ), by
    simp [PiLp.norm_single]⟩

-- The fraction of points in a fixed proper cap converges along a sequence of maximizers.
example (A : ℕ → Finset UnitSphere) (hcard : ∀ n, (A n).card = n)
    (hmax : ∀ n (B : Finset UnitSphere), B.card = n →
      pairDistanceProduct B ≤ pairDistanceProduct (A n)) :
    Tendsto (fun n : ℕ ↦
      (((A n : Set UnitSphere) ∩ sphericalCap north (1 / 2)).ncard : ℝ) / n)
      atTop (𝓝 (normalizedArea (sphericalCap north (1 / 2)))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [feketePointsCapDiscrepancySmall_holds (ε / 2) (by positivity),
    eventually_ge_atTop 1] with n hn hn'
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb := hn (A n) (hcard n) (hmax n) north (1 / 2)
  rw [Real.dist_eq, div_sub' hp.ne', abs_div, abs_of_pos hp, div_lt_iff₀ hp]
  rw [mul_comm (n : ℝ)]
  exact hb.trans_lt (mul_lt_mul_of_pos_right (by linarith) hp)

end MathlibExtTest.Geometry.FeketePointsCapDiscrepancyErdosProblem991
