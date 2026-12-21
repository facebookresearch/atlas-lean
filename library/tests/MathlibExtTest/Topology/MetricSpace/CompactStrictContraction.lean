/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.MetricSpace.CompactStrictContraction
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter Function Topology

namespace MathlibExtTest.Topology.MetricSpace.CompactStrictContraction

-- A strict distance reducer whose secant slopes approach one at the origin.
private noncomputable def slow (x : unitInterval) : unitInterval :=
  ⟨(x : ℝ) - (x : ℝ) ^ 2 / 2, by
    constructor
    · nlinarith [mul_nonneg x.property.1 (sub_nonneg.mpr x.property.2)]
    · nlinarith [x.property.2, sq_nonneg (x : ℝ)]⟩

private theorem slow_strict (x y : unitInterval) (hxy : x ≠ y) :
    dist (slow x) (slow y) < dist x y := by
  have hne : (x : ℝ) ≠ y := fun he => hxy (Subtype.ext he)
  have hsum : 0 < (x : ℝ) + y := by
    rcases lt_or_gt_of_ne hne with h | h <;> linarith [x.property.1, y.property.1]
  have hfac : (0 : ℝ) ≤ 1 - ((x : ℝ) + y) / 2 := by linarith [x.property.2, y.property.2]
  change |((x : ℝ) - (x : ℝ) ^ 2 / 2) - ((y : ℝ) - (y : ℝ) ^ 2 / 2)| < |(x : ℝ) - y|
  rw [show ((x : ℝ) - (x : ℝ) ^ 2 / 2) - ((y : ℝ) - (y : ℝ) ^ 2 / 2) =
    ((x : ℝ) - y) * (1 - ((x : ℝ) + y) / 2) by ring, abs_mul, abs_of_nonneg hfac]
  exact mul_lt_of_lt_one_right (abs_pos.mpr (sub_ne_zero.mpr hne)) (by linarith)

private theorem slow_zero : IsFixedPt slow 0 := by
  apply Subtype.ext
  change (0 : ℝ) - 0 ^ 2 / 2 = 0
  norm_num

-- No Banach contraction constant works: test the secant from 0 to 1 − K.
example : ¬ ∃ K, ContractingWith K slow := by
  rintro ⟨K, hK⟩
  have hlt : (K : ℝ) < 1 := by exact_mod_cast hK.1
  let t : unitInterval := ⟨1 - (K : ℝ), sub_nonneg.mpr hlt.le, sub_le_self _ K.coe_nonneg⟩
  have hi := hK.toLipschitzWith.dist_le_mul t 0
  rw [slow_zero.eq] at hi
  change |(slow t : ℝ) - 0| ≤ (K : ℝ) * |(t : ℝ) - 0| at hi
  simp only [sub_zero, abs_of_nonneg (slow t).property.1, abs_of_nonneg t.property.1] at hi
  change 1 - (K : ℝ) - (1 - (K : ℝ)) ^ 2 / 2 ≤ (K : ℝ) * (1 - (K : ℝ)) at hi
  nlinarith [sq_pos_of_pos (sub_pos.mpr hlt)]

-- Every starting point nevertheless converges to the same, explicitly identified fixed point.
example (x : unitInterval) : Tendsto (fun n : ℕ => slow^[n] x) atTop (𝓝 0) := by
  obtain ⟨z, _, hu, hc⟩ := Metric.exists_fixedPoint_tendsto_iterate_of_dist_lt slow slow_strict
  rw [hu 0 slow_zero]
  exact hc x

end MathlibExtTest.Topology.MetricSpace.CompactStrictContraction
