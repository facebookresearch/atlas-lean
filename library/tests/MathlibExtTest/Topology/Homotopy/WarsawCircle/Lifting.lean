/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Homotopy.WarsawCircle.Lifting

/-! # Tests for the Warsaw circle collapse and its parametrization -/

noncomputable section

open WarsawCircle Set Real Function Topology ContinuousMap
open scoped unitInterval

namespace WarsawCircleTest

private def foot : Parameter := ⟨1, by norm_num⟩
private def topEnd : Parameter := ⟨3, by norm_num⟩
private def tip : Parameter := ⟨cutoff, cutoff_pos, by linarith [cutoff_lt_one]⟩

-- Two different Cartesian points have exactly the same marked circle value. The
-- distant end of the joining arc is (c,-1), distinct from the collapsed segment.
example : planar (param foot) = (0, -1) ∧ planar (param topEnd) = (0, 1) ∧
    projection (param foot) = projection (param topEnd) ∧ param foot ≠ param topEnd ∧
    planar (param tip) = (cutoff, -1) := by
  have f := planar_vertical foot (by norm_num [foot])
  have e := planar_vertical topEnd (by norm_num [topEnd])
  refine ⟨f.trans (Prod.ext rfl (by norm_num [foot])),
    e.trans (Prod.ext rfl (by norm_num [topEnd])), ?_, ?_, ?_⟩
  · change ((min (1 : ℝ) 1 : ℝ) : UnitAddCircle) = ((min (3 : ℝ) 1 : ℝ) : UnitAddCircle); norm_num
  · intro h; have h' := congrArg Subtype.val (param_injective h)
    norm_num [foot, topEnd] at h'
  · have h := planar_graph tip le_rfl
    change planar (param tip) = (cutoff, sin cutoff⁻¹) at h
    rw [← height_eq (le_refl cutoff), height_tail (le_refl cutoff)] at h
    exact h

-- Every path from the oscillating graph endpoint to the top of the limiting
-- segment passes through the bottom. It cannot jump directly to the vertical limit.
example (p : Path (param tip) (param topEnd)) : ∃ t : I, p t = param foot := by
  obtain ⟨q, eq, _⟩ := unique_path p
  have h := intermediate_value_univ (0 : I) 1 (continuous_subtype_val.comp q.continuous)
  obtain ⟨t, ht⟩ := h (show (1 : ℝ) ∈ Icc ((q 0).val) ((q 1).val) by
    rw [q.source, q.target]; exact ⟨cutoff_lt_one.le, by norm_num [topEnd]⟩)
  refine ⟨t, ?_⟩; rw [← eq]
  exact congrArg param (Subtype.ext ht : q t = foot)

-- All loops contract, but even the negatively wound triple of the angular map
-- has no continuous real representative. The zero multiple, in contrast, does.
example (w : Space) : Subsingleton (FundamentalGroup Space w) ∧
    (¬ ∃ L : C(Space, ℝ), ∀ x, (L x : UnitAddCircle) = (-3 : ℤ) • projection x) ∧
    (∃ L : C(Space, ℝ), ∀ x, (L x : UnitAddCircle) = (0 : ℤ) • projection x) := by
  let : SimplyConnectedSpace Space := simplyConnected
  exact ⟨inferInstance, fun h => (by decide : (-3 : ℤ) ≠ 0) ((lift_iff _).1 h), (lift_iff _).2 rfl⟩

-- A global continuous inverse to the parametrization would give the forbidden lift,
-- despite unique lifts of all paths. This distinguishes a continuous bijection from
-- a homeomorphism for the actual topology used here.
example : ¬ ∃ s : C(Space, Parameter), ∀ w, param (s w) = w := by
  rintro ⟨s, hs⟩; apply lifting_counterexample.2.1
  exact ⟨⟨fun w => angle (s w), continuous_angle.comp s.continuous⟩, fun w =>
    congrArg projection (hs w)⟩

end WarsawCircleTest
