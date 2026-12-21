/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.ContinuousMap.Basic

open Set Metric

-- A continuous positive displacement bound on an arbitrary open patch. The complement may
-- be empty; infDist to the empty set alone would not give a positive radius there.
public theorem Metric.exists_openStepRadius {Y : Type*} [PseudoMetricSpace Y] {U : Set Y}
    (ho : IsOpen U) : ∃ r : C(U, ℝ), (∀ x, 0 < r x) ∧ ∀ x : U, closedBall x.val (r x) ⊆ U := by
  by_cases h : Uᶜ.Nonempty
  · have hp (x : U) : 0 < infDist x.val Uᶜ :=
      (ho.isClosed_compl.notMem_iff_infDist_pos h).mp (not_not_intro x.property)
    refine ⟨⟨fun x => infDist x.val Uᶜ / 2,
      ((continuous_infDist_pt Uᶜ).comp continuous_subtype_val).div_const _⟩,
      fun x => half_pos (hp x), fun x => ?_⟩
    exact (closedBall_subset_ball (half_lt_self (hp x))).trans ball_infDist_compl_subset
  · exact ⟨.const _ 1, fun _ => zero_lt_one, fun _ y _ => by_contra fun hy => h ⟨y, hy⟩⟩
