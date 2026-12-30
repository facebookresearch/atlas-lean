/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Semicontinuity.Defs
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Closed-ball mass as the center moves

A small translation of a compact ball stays inside any prescribed open neighborhood
of that ball. Outer regularity turns this containment into an upper bound on the mass.
-/

open Metric

namespace MeasureTheory

/-- **Upper semicontinuity of closed-ball mass.** Fix a radius `r` and an outer regular
measure `μ` on a seminormed additive commutative group in which closed balls are compact.
As the center `y` tends to `x`, the upper limit of `μ (closedBall y r)` is at most
`μ (closedBall x r)`. The masses take values in the extended nonnegative reals.

Kinnunen proves the Euclidean case for Radon measures at each fixed positive radius.
The general result above for any real radius without a finiteness assumption is derived here.

Source: [J. Kinnunen, *Real Analysis*, Aalto University, 2026
(§4.2, proof of Lemma 4.16, p. 98, first claim)][kinnunen2026real]. -/
public theorem upperSemicontinuous_measure_closedBall {E : Type*} [SeminormedAddCommGroup E]
    [ProperSpace E] [MeasurableSpace E] (μ : Measure E) [Measure.OuterRegular μ] (r : ℝ) :
    UpperSemicontinuous (fun x : E => μ (closedBall x r)) := by
  intro x c hc
  obtain ⟨U, hball, hU, hμ⟩ := Set.exists_isOpen_lt_of_lt (closedBall x r) c hc
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall x r).exists_thickening_subset_open hU hball
  refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, ?_⟩
  intro y hy
  refine lt_of_le_of_lt (measure_mono ?_) hμ
  intro z hz
  apply hsub
  refine Metric.mem_thickening_iff.mpr ⟨z - y + x, ?_, ?_⟩
  · simpa only [mem_closedBall, dist_eq_norm, add_sub_cancel_right] using hz
  · simpa only [dist_eq_norm, sub_add_eq_sub_sub, sub_sub_cancel] using hy

end MeasureTheory
