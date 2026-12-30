/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Covering.EuclideanDensityPoint

namespace EuclideanDensityPointTest

open MeasureTheory Filter Topology Metric MathlibExt.MeasureTheory.EuclideanDensityPoint

/-- If every small ball around `x` lies in `A`, then `x` is a density point of `A`: the ratio is
eventually `1`. -/
theorem isDensityPoint_of_ball_subset {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} {ε : ℝ} (hε : 0 < ε) (h : ball x ε ⊆ A) :
    IsDensityPoint A x := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr
  rw [Set.inter_eq_right.mpr ((ball_subset_ball hr.2.le).trans h),
    ENNReal.div_self (measure_ball_pos volume x hr.1).ne' measure_ball_lt_top.ne]

/-- If some ball around `x` misses `A`, then `x` is not a density point of `A`: the ratio is
eventually `0`. -/
theorem not_isDensityPoint_of_disjoint_ball {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} {ε : ℝ} (hε : 0 < ε) (h : Disjoint A (ball x ε)) :
    ¬ IsDensityPoint A x := by
  intro hA
  have h0 : Tendsto (fun r : ℝ => volume (A ∩ ball x r) / volume (ball x r)) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hε] with r hr
    rw [(h.mono_right (ball_subset_ball hr.2.le)).inter_eq, measure_empty, ENNReal.zero_div]
  exact zero_ne_one (tendsto_nhds_unique h0 hA)

/-- Every point of an open set is a density point of it. -/
example {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n))) (hU : IsOpen U) (x : EuclideanSpace ℝ (Fin n))
    (hx : x ∈ U) : IsDensityPoint U x := by
  obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.mp hU x hx
  exact isDensityPoint_of_ball_subset hε h

/-- The empty set has no density points. -/
example {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ¬ IsDensityPoint ∅ x :=
  not_isDensityPoint_of_disjoint_ball one_pos (Set.empty_disjoint _)

/-- In `ℝ¹`, a point is not a density point of the set consisting of that point alone: the
outer measure of a point is `0`. -/
example (x : EuclideanSpace ℝ (Fin 1)) : ¬ IsDensityPoint {x} x := by
  intro hA
  have h0 : Tendsto (fun r : ℝ => volume ({x} ∩ ball x r) / volume (ball x r)) (𝓝[>] 0)
      (𝓝 0) := by
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun r => ?_)
    change 0 = volume ({x} ∩ ball x r) / volume (ball x r)
    rw [measure_mono_null Set.inter_subset_left (measure_singleton x), ENNReal.zero_div]
  exact zero_ne_one (tendsto_nhds_unique h0 hA)

/-- In `ℝ⁰`, a single point, `x` is a density point of `A` exactly when `x ∈ A`. -/
example (A : Set (EuclideanSpace ℝ (Fin 0))) (x : EuclideanSpace ℝ (Fin 0)) :
    IsDensityPoint A x ↔ x ∈ A := by
  constructor
  · intro hA
    by_contra hx
    exact not_isDensityPoint_of_disjoint_ball one_pos
      (Set.disjoint_left.mpr fun y hy _ => hx (Subsingleton.elim y x ▸ hy)) hA
  · intro hx
    exact isDensityPoint_of_ball_subset one_pos fun y _ => Subsingleton.elim x y ▸ hx

end EuclideanDensityPointTest
