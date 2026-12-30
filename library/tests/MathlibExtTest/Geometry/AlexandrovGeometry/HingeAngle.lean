/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.AlexandrovGeometry.HingeAngleBasic

/-!
# Tests for the angle of a geodesic hinge

On the real line at `p = 0`, with the identity as a geodesic segment from `0` to `1` and negation as
a geodesic segment from `0` to `-1`: the hinge formed by the identity with itself has angle `0` for
curvature `0` and for curvature `1`; the hinge formed by the identity and negation has angle `π` for
curvature `0`; and, by `HasHingeAngle.mem_Icc`, `5` is not the curvature-`0` angle of the hinge
formed by the identity with itself.
-/

namespace MathlibExtTest.Geometry.AlexandrovGeometry.HingeAngle

open _root_.AlexandrovGeometry Filter Topology

-- The identity of `ℝ` is a geodesic segment from `0` to `1`.
private theorem isGeodesicSegment_id : Metric.IsGeodesicSegment (id : ℝ → ℝ) 0 1 := by
  refine ⟨rfl, ?_, fun s _ t _ => ?_⟩
  · simp [Real.dist_eq]
  · simp [Real.dist_eq]

-- Negation on `ℝ` is a geodesic segment from `0` to `-1`.
private theorem isGeodesicSegment_neg : Metric.IsGeodesicSegment (fun t : ℝ => -t) 0 (-1) := by
  refine ⟨neg_zero, ?_, fun s _ t _ => ?_⟩
  · simp [Real.dist_eq]
  · rw [Real.dist_eq, neg_sub_neg, abs_sub_comm]

/-- On the real line, the hinge at `0` formed by the identity with itself, as a geodesic segment
from `0` to `1` on both sides, has angle `0` for curvature `0`. -/
example : HasHingeAngle 0 (0 : ℝ) 1 1 id id 0 := by
  refine hasHingeAngle_iff.2 ⟨isGeodesicSegment_id, isGeodesicSegment_id, one_ne_zero,
    one_ne_zero, ?_⟩
  refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun st hst => ?_)
  obtain ⟨⟨hs, -⟩, ⟨ht, -⟩, -⟩ := hst
  have hq : ((|0 - st.1|) ^ 2 + (|0 - st.2|) ^ 2 - (|st.1 - st.2|) ^ 2) /
      (2 * |0 - st.1| * |0 - st.2|) = 1 := by
    rw [sq_abs, sq_abs, sq_abs, zero_sub, zero_sub, abs_neg, abs_neg, abs_of_pos hs,
      abs_of_pos ht]
    field_simp
    ring
  simp only [comparisonAngle, modelAngle_zero_left, id, Real.dist_eq]
  rw [hq, Real.arccos_one]

/-- On the real line, the hinge at `0` formed by the identity, as a geodesic segment from `0` to
`1`, and negation, as a geodesic segment from `0` to `-1`, has angle `π` for curvature `0`. -/
example : HasHingeAngle 0 (0 : ℝ) 1 (-1) id (fun t => -t) Real.pi := by
  refine hasHingeAngle_iff.2 ⟨isGeodesicSegment_id, isGeodesicSegment_neg, one_ne_zero,
    by norm_num, ?_⟩
  refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun st hst => ?_)
  obtain ⟨⟨hs, -⟩, ⟨ht, -⟩, -⟩ := hst
  have hq : ((|0 - st.1|) ^ 2 + (|0 - -st.2|) ^ 2 - (|st.1 - -st.2|) ^ 2) /
      (2 * |0 - st.1| * |0 - -st.2|) = -1 := by
    rw [sq_abs, sq_abs, sq_abs, zero_sub, zero_sub, neg_neg, abs_neg, abs_of_pos hs,
      abs_of_pos ht]
    field_simp
    ring
  simp only [comparisonAngle, modelAngle_zero_left, id, Real.dist_eq]
  rw [hq, Real.arccos_neg_one]

/-- On the real line, the hinge at `0` formed by the identity with itself, as a geodesic segment
from `0` to `1` on both sides, has angle `0` for curvature `1`. -/
example : HasHingeAngle 1 (0 : ℝ) 1 1 id id 0 := by
  refine hasHingeAngle_iff.2 ⟨isGeodesicSegment_id, isGeodesicSegment_id, one_ne_zero,
    one_ne_zero, ?_⟩
  refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun st hst => ?_)
  obtain ⟨⟨hs, hs1⟩, ⟨ht, ht1⟩, -⟩ := hst
  have hs1' : st.1 ≤ 1 := by simpa [Real.dist_eq] using hs1
  have ht1' : st.2 ≤ 1 := by simpa [Real.dist_eq] using ht1
  have hsin1 : 0 < Real.sin st.1 :=
    Real.sin_pos_of_pos_of_lt_pi hs (by linarith [Real.two_le_pi])
  have hsin2 : 0 < Real.sin st.2 :=
    Real.sin_pos_of_pos_of_lt_pi ht (by linarith [Real.two_le_pi])
  have hq : (Real.cos (st.1 - st.2) - Real.cos st.1 * Real.cos st.2) /
      (Real.sin st.1 * Real.sin st.2) = 1 := by
    rw [Real.cos_sub]
    field_simp
    ring
  simp only [comparisonAngle, id, Real.dist_eq, modelAngle_of_ne_zero one_ne_zero,
    modelCos_of_pos one_pos, modelSin_of_pos one_pos, Real.sqrt_one, one_mul, div_one]
  rw [zero_sub, zero_sub, abs_neg, abs_neg, abs_of_pos hs, abs_of_pos ht, Real.cos_abs, hq,
    Real.arccos_one]

/-- On the real line, by `HasHingeAngle.mem_Icc`, `5` is not the curvature-`0` angle of the hinge at
`0` formed by the identity with itself, as a geodesic segment from `0` to `1` on both sides. -/
example : ¬ HasHingeAngle 0 (0 : ℝ) 1 1 id id 5 := fun h => by
  linarith [h.mem_Icc.2, Real.pi_le_four]

end MathlibExtTest.Geometry.AlexandrovGeometry.HingeAngle
