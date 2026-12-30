/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.ErdosProblem353CyclicQuadrilateralHolds

/-! # A unit-area cyclic quadrilateral avoiding a prescribed closed disk -/

open EuclideanGeometry MeasureTheory Metric Set
open scoped EuclideanSpace

example (p : ℝ²) (r : ℝ) : ∃ Q : Set ℝ², Disjoint Q (closedBall p r) ∧
    Q.ncard = 4 ∧ Cospherical Q ∧ volume (convexHull ℝ Q) = 1 := by
  have h : volume (closedBall p r)ᶜ = ⊤ := by
    rw [compl_eq_univ_sdiff]
    exact measure_sdiff_eq_top (measure_univ_of_isAddLeftInvariant volume)
      measure_closedBall_lt_top.ne
  obtain ⟨Q, hQ, hn, hc, hv⟩ :=
    MathlibExt.Geometry.ErdosProblem353Wanted.cyclicQuadrilateral_holds _
      measurableSet_closedBall.compl h
  exact ⟨Q, disjoint_left.mpr fun _ hx ↦ hQ hx, hn, hc, hv⟩
