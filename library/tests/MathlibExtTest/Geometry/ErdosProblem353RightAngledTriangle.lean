/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.ErdosProblem353RightAngledTriangle
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.NormNum

/-! Test the cutoff radius, a bounded deletion, and a set of finite positive measure. -/

open EuclideanGeometry MeasureTheory Metric Set
open scoped EuclideanSpace ENNReal

open MathlibExt.Geometry.ErdosProblem353Wanted

namespace MathlibExtTest.Geometry.ErdosProblem353RightAngledTriangle

-- The construction includes the boundary of the excluded ball.
example (c x : ℝ²) (h : dist x c = 2) :
    ∃ v : ℝ², dist v x ≤ 1 ∧ IsRightAngled c x v ∧ volume (convexHull ℝ {c, x, v}) = 1 := by
  obtain ⟨G, hG, _⟩ := exists_right_map c
  obtain ⟨hs, hp⟩ := hG x h.ge
  refine ⟨G x, ?_, hp⟩
  simpa [h] using hs

-- Delete any closed ball from the plane before applying the original theorem.
example (R : ℝ) :
    ∃ c : ℝ², R < ‖c‖ ∧ ∃ x : ℝ², R < ‖x‖ ∧ ∃ v : ℝ², R < ‖v‖ ∧
      IsRightAngled c x v ∧ volume (convexHull ℝ {c, x, v}) = 1 := by
  let B := closedBall (0 : ℝ²) R
  have hvol : volume Bᶜ = ⊤ := by
    by_contra h
    have hb : volume B < ⊤ := (isCompact_closedBall (0 : ℝ²) R).measure_lt_top
    have hu := measure_union_le (μ := volume) B Bᶜ
    rw [union_compl_self, measure_univ_of_isAddLeftInvariant] at hu
    exact (ENNReal.add_lt_top.mpr ⟨hb, lt_top_iff_ne_top.mpr h⟩).not_ge hu
  simpa [B, mem_closedBall] using
    rightAngledTriangle_holds Bᶜ measurableSet_closedBall.compl hvol

-- Positive measure and unboundedness suffice for the overlap argument.
example :
    let A := Icc (0 : ℝ) 1 ∪ range (fun n : ℕ => (n : ℝ))
    ∃ c ∈ A, ∃ x ∈ A, 2 ≤ dist x c ∧ x ∈ A := by
  intro A
  have hm : MeasurableSet A := measurableSet_Icc.union (countable_range _).measurableSet
  have hp : 0 < volume A := by
    apply lt_of_lt_of_le _ (measure_mono (show Icc (0 : ℝ) 1 ⊆ A from subset_union_left))
    simp [Real.volume_Icc]
  have hu : ¬ Bornology.IsBounded A := by
    intro h
    obtain ⟨M, hM⟩ := h.exists_norm_le
    obtain ⟨n, hn⟩ := exists_nat_gt M
    have hn' := hM (n : ℝ) (Or.inr ⟨n, rfl⟩)
    exact hn.not_ge (by simpa using hn')
  exact exists_distant_pair hm hp hu (fun _ x => x)
    (fun _ _ _ => by rw [dist_self]; exact div_nonneg (by norm_num) dist_nonneg)
    (fun _ _ _ _ _ => by rw [two_mul]; exact le_add_of_nonneg_right dist_nonneg)

end MathlibExtTest.Geometry.ErdosProblem353RightAngledTriangle
