/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Covering.InfDistAtDensityOne

/-!
# Tests for the distance to a set at a point of density one

A set $A$ with $|A \cap B(x, r)| = |B(x, r)|$ (outer measure) for every $r > 0$, for instance a set
that fills every such ball up to a null set, has density one at $x$. The theorem then applies to
the whole space, to the level set of a constant function (the page's statement), and to the
complement of $\{x\}$ in the plane, at the point $x$ outside the set.
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal

namespace InfDistAtDensityOneTest

open MathlibExt.MeasureTheory

/-- A set $A$ has density one at $x$ when $|A \cap B(x, r)| = |B(x, r)|$ (outer measure) for
every $r > 0$, for instance when it fills every such ball up to a null set. -/
theorem density_one_of_measure_inter_ball {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} (h : ∀ r > 0, volume (A ∩ ball x r) = volume (ball x r)) :
    Tendsto (fun r : ℝ => volume (A ∩ ball x r) / volume (ball x r)) (𝓝[>] 0) (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  rw [h r hr, ENNReal.div_self (measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne]

/-- The whole space has density one everywhere, so every point of a small ball around $x$ is
within $o(r)$ of it. -/
example (x : EuclideanSpace ℝ (Fin 3)) :
    Tendsto (fun r : ℝ => r⁻¹ * sSup ((fun y => infDist y Set.univ) '' ball x r)) (𝓝[>] 0)
      (𝓝 0) :=
  tendsto_inv_mul_sSup_infDist_of_density_one
    (density_one_of_measure_inter_ball fun _ _ => by rw [Set.univ_inter])

/-- The page's statement for the level set $\{u = 0\}$ of the constant function $u = 0$: every
point of a small ball around $x$ is within $o(r)$ of it. -/
example (x : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun r : ℝ => r⁻¹ *
        sSup ((fun y => infDist y {z : EuclideanSpace ℝ (Fin 2) | (fun _ => (0 : ℝ)) z = 0}) ''
          ball x r)) (𝓝[>] 0) (𝓝 0) :=
  tendsto_inv_mul_sSup_infDist_levelSet_of_lipschitz (by norm_num) (LipschitzWith.const 0) rfl
    (density_one_of_measure_inter_ball fun _ _ => by simp)

/-- The complement of $\{x\}$ in the plane has density one at $x$, which it does not contain, so
every point of a small ball around $x$ is within $o(r)$ of it. -/
example (x : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun r : ℝ => r⁻¹ * sSup ((fun y => infDist y {x}ᶜ) '' ball x r)) (𝓝[>] 0)
      (𝓝 0) := by
  refine tendsto_inv_mul_sSup_infDist_of_density_one
    (density_one_of_measure_inter_ball fun r _ => ?_)
  rw [Set.inter_comm, ← Set.sdiff_eq]
  exact measure_sdiff_null (measure_singleton x)

end InfDistAtDensityOneTest
