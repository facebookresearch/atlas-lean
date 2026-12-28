/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.MetricSpace.MetricTransforms
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # The positive half-line, a nonmonotone example, and the two-point boundary -/

open Set Metric
open scoped NNReal

namespace MetricTransformsTest

-- Use the exercise's actual half-line domain instead of specifying values at negative inputs.
example {X : Type*} [d : MetricSpace X] (F : ℝ≥0 → ℝ) (hm : Monotone F) (hn : ∀ r, 0 ≤ F r)
    (hz : ∀ r, F r = 0 ↔ r = 0) (hs : ∀ r s, F (r + s) ≤ F r + F s) :
    ∃ m : MetricSpace X, ∀ x y : X,
      m.dist x y = F (@nndist X d.toPseudoMetricSpace.toNNDist x y) := by
  obtain ⟨m, he⟩ := preservesMetricsOn_of_monotone_subadditive hm hn hz hs X d
  exact ⟨m, fun x y ↦ (he x y).trans (congrArg F (@nndist_dist X d.toPseudoMetricSpace x y).symm)⟩

private noncomputable def spike (x : ℝ) : ℝ := if x = 0 then 0 else if x = 1 then 2 else 1

-- Positive transformed distances all belong to [1,2], even though F(1) > F(2).
example : ¬ MonotoneOn spike (Ici 0) ∧ PreservesMetricsOn spike ℝ := by
  constructor
  · intro hm
    have h := hm (a := 1) (b := 2) (by norm_num) (by norm_num) (by norm_num)
    norm_num [spike] at h
  · apply PreservesMetricsOn.of_fin_three
    apply (preservesMetricsOn_fin_three_iff _).mpr
    refine ⟨by simp [spike], ?_, ?_⟩
    · intro r hr
      simp only [spike, hr.ne', ite_false]
      split_ifs <;> norm_num
    · intro a b c ha hb hc _ _ _
      simp only [spike, ha.ne', hb.ne', hc.ne', ite_false]
      split_ifs <;> norm_num

-- Squaring is positive and nondecreasing on nonnegative inputs, but breaks the (2,1,1) triangle.
example : ¬ PreservesMetricsOn (fun r : ℝ ↦ r ^ 2) (Fin 3) := by
  intro hs
  have h := ((preservesMetricsOn_fin_three_iff _).mp hs).2.2 2 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h

-- Every two-point metric does pass that same squaring test: its only positive distance is r.
example : PreservesMetricsOn (fun s : ℝ ↦ s ^ 2) (Fin 2) := by
  intro d
  let r := d.dist 0 1
  have hr : 0 < r := @dist_pos (Fin 2) d 0 1 |>.mpr (by decide)
  have h := preservesMetricsOn_of_monotone_subadditive (F := fun s ↦ r * (s : ℝ))
    (fun _ _ h ↦ mul_le_mul_of_nonneg_left h hr.le) (fun s ↦ mul_nonneg hr.le s.2)
    (fun s ↦ by simp [hr.ne']) (fun _ _ ↦ by simp [mul_add]) (Fin 2)
  obtain ⟨m, he⟩ := h d
  refine ⟨m, fun i j ↦ ?_⟩
  rw [he]
  change r * ↑(d.dist i j).toNNReal = d.dist i j ^ 2
  rw [Real.coe_toNNReal _ (@dist_nonneg _ d.toPseudoMetricSpace i j)]
  fin_cases i <;> fin_cases j <;> simp [r, d.dist_self, d.dist_comm 1 0, pow_two]

-- A transform cannot identify distinct points by mapping a positive length to zero.
example : ¬ PreservesMetricsOn (fun _ ↦ (0 : ℝ)) (Fin 3) := by
  intro h
  exact lt_irrefl (0 : ℝ) (((preservesMetricsOn_fin_three_iff _).mp h).2.1 1 zero_lt_one)

end MetricTransformsTest
