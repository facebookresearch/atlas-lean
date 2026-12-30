/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Physiology.HexagonalEquilibrium

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Area, diameter and displacement of the concentric hexagonal airway -/

@[expose] public section

noncomputable section

namespace WantedExt.Biology.HexagonalSpringNetworkWanted.Mesh

/-- Wall loop at contraction parameter `t`. -/
def loop (t : ℝ) (i : Fin 6) := pos t (node 0 i)

/-- The airway enclosed by the wall. -/
def airway (t : ℝ) := inside (loop t)

/-- Fractional loss of airway area. -/
def reduction (t : ℝ) := 1 - area (airway t) / area (airway 0)

open MeasureTheory
open scoped Pointwise

private lemma loop_zero : loop 0 = corners 18 := by
  funext i
  unfold loop
  rw [pos_zero]
  rfl

/-- At baseline the airway is the interior of the central cell, numbered `18`. -/
theorem airway_zero : airway 0 = inside (corners 18) := by rw [airway, loop_zero]

private lemma initial_supported : Supported (loop 0) := loop_zero.symm ▸ supported 18

private lemma radius_pos {t : ℝ} (ht : t ≤ 1 / 100) : 0 < radius t := by
  unfold radius
  linarith

private lemma turn_scale (r : ℝ) (a b x : Plane) :
    turn (r • a) (r • b) (r • x) = r ^ 2 * turn a b x := by
  simp only [turn_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma loop_scale (t : ℝ) (i : Fin 6) : loop t i = (radius t / 6) • loop 0 i := by
  unfold loop
  rw [pos_wall, pos_wall, smul_smul]
  simp [radius]

/-- For `t ≤ 1 / 100`, the airway is a bounded, open, connected set of positive area with boundary
equal to the trace of `loop t`. -/
theorem airway_spec {t : ℝ} (ht : t ≤ 1 / 100) :
    IsPolygonInterior (loop t) (airway t) ∧ 0 < area (airway t) := by
  have hr := div_pos (radius_pos ht) (by norm_num : (0 : ℝ) < 6)
  have hs : Supported (loop t) := by
    intro i
    obtain ⟨ha, j, hj⟩ := initial_supported i
    simp only [loop_scale t, turn_scale]
    exact ⟨fun k => mul_nonneg (sq_nonneg _) (ha k), j, mul_pos (pow_pos hr _) hj⟩
  have hp := hs.polygon
  exact ⟨hp, ENNReal.toReal_pos (hp.1.measure_pos volume hp.2.1.nonempty).ne'
    hp.2.2.1.measure_lt_top.ne⟩

/-- Each baseline wall vertex lies at distance `6` from the origin. -/
theorem radial (i : Fin 6) : dist (loop 0 i) 0 = 6 := by
  rw [dist_zero_right, loop, pos_wall, norm_smul, norm_axis, Real.norm_eq_abs]
  norm_num [radius]

private lemma radius_bound : tile (loop 0) ⊆ Metric.closedBall 0 6 :=
  initial_supported.tile_subset (convex_closedBall _ _)
    fun i => Metric.mem_closedBall.mpr (radial i).le

/-- The closure of the baseline airway lies in the interior of the centered square of side
`252`. -/
theorem enclosed : closure (airway 0) ⊆ interior (square 252) := by
  rw [airway, initial_supported.closure_inside]
  intro x hx
  have h := Metric.mem_closedBall.mp (radius_bound hx)
  rw [dist_zero_right] at h
  have hs : Metric.ball (0 : Plane) 126 ⊆ square 252 := by
    intro y hy j
    rw [Metric.mem_ball, dist_zero_right] at hy
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le y j).trans (by linarith)
  exact interior_maximal hs Metric.isOpen_ball (by rw [Metric.mem_ball, dist_zero_right]; linarith)

private lemma opposite (i : Fin 6) : loop 0 (i + 3) = -loop 0 i := by
  unfold loop
  rw [pos_wall, pos_wall, axis_opposite, smul_neg]

private lemma neg_mem {x : Plane} (hx : x ∈ airway 0) : -x ∈ airway 0 := by
  intro i
  have hn : next (i + 3) = next i + 3 := by clear hx; revert i; decide
  have h := hx (i + 3)
  rw [hn, opposite, opposite] at h
  have he (a b : Plane) : turn a b (-x) = turn (-a) (-b) x := by
    simp only [turn_apply, PiLp.neg_apply]
    ring
  rwa [he]

/-- The area centroid of the baseline airway is the origin. -/
theorem centered : centroid (airway 0) = 0 := by
  let f := (airway 0).indicator (fun p : Plane => p)
  have odd : (fun x => f (-x)) = fun x => -f x := by
    funext x
    by_cases hx : x ∈ airway 0
    · simp [f, hx, neg_mem hx]
    have hn : -x ∉ airway 0 := fun h => hx (by simpa using neg_mem h)
    simp [f, hx, hn]
  have hm : MeasurePreserving (fun x : Plane => -x) volume volume :=
    (LinearIsometryEquiv.neg ℝ).measurePreserving
  have he := hm.integral_comp measurableEmbedding_neg f
  rw [odd, integral_neg] at he
  have hz : (∫ x, f x) = 0 := by
    apply smul_right_injective Plane (by norm_num : (2 : ℝ) ≠ 0)
    dsimp only
    rw [smul_zero, two_smul, ← neg_eq_iff_add_eq_zero]
    exact he
  have hs : MeasurableSet (airway 0) := (inside_open _).measurableSet
  unfold centroid
  rw [← integral_indicator hs]
  change _ • (∫ x, f x) = 0
  rw [hz, smul_zero]

/-- The trace of the baseline wall has diameter `12`. -/
theorem diameter : Metric.diam (polygonTrace (loop 0)) = 12 := by
  have hs := (trace_sub initial_supported).trans radius_bound
  refine le_antisymm (Metric.diam_le_of_forall_dist_le (by norm_num) ?_) ?_
  · intro x hx y hy
    have h₁ := Metric.mem_closedBall.mp (hs hx)
    have h₂ := Metric.mem_closedBall.mp (hs hy)
    linarith [dist_triangle x 0 y, dist_comm y 0]
  have hv (i : Fin 6) : loop 0 i ∈ polygonTrace (loop 0) :=
    Set.mem_iUnion.mpr ⟨i, left_mem_segment ℝ _ _⟩
  have h := Metric.dist_le_diam_of_mem (Metric.isBounded_closedBall.subset hs) (hv 0) (hv (0 + 3))
  rw [opposite, dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, norm_smul, Real.norm_eq_abs,
    ← dist_zero_right, radial] at h
  norm_num at h
  exact h

private lemma airway_scale {t : ℝ} (ht : t ≤ 1 / 100) :
    airway t = (radius t / 6) • airway 0 := by
  have hr := div_pos (radius_pos ht) (by norm_num : (0 : ℝ) < 6)
  have he (x : Plane) : (radius t / 6) • x ∈ airway t ↔ x ∈ airway 0 := by
    simp only [airway, inside, Set.mem_ofPred_eq, loop_scale t, turn_scale,
      mul_pos_iff_of_pos_left (pow_pos hr 2)]
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne', ← he, smul_inv_smul₀ hr.ne']

/-- For `0 < t ≤ 1 / 100`, the fractional reduction lies strictly between zero and one. The airway
area is `1 - reduction t` times its baseline value and is strictly smaller than that value. -/
theorem area_loss {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 100) :
    0 < reduction t ∧ reduction t < 1 ∧
    area (airway t) = (1 - reduction t) * area (airway 0) ∧
    (1 - reduction t) * area (airway 0) < area (airway 0) := by
  have h₀ := (airway_spec (t := 0) (by norm_num)).2
  have hr := div_pos (radius_pos ht') (by norm_num : (0 : ℝ) < 6)
  have hr' : radius t / 6 < 1 := by unfold radius; linarith
  have he : area (airway t) = (radius t / 6) ^ 2 * area (airway 0) := by
    rw [airway_scale ht']
    simp only [area, measureReal_def, Measure.addHaar_smul_of_nonneg volume hr.le,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le _), Plane,
      finrank_euclideanSpace, Fintype.card_fin]
  have hs : area (airway t) < area (airway 0) := by
    rw [he]
    exact mul_lt_of_lt_one_left h₀ (by nlinarith)
  have h₁ := (airway_spec ht').2
  unfold reduction
  rw [sub_sub_cancel, div_mul_cancel₀ _ h₀.ne']
  exact ⟨sub_pos.mpr ((div_lt_one h₀).mpr hs), sub_lt_self _ (div_pos h₁ h₀), rfl, hs⟩

/-- For `t > 0`, each wall vertex moves a distance `34 * t` from its baseline position. -/
theorem motion {t : ℝ} (ht : 0 < t) (i : Fin 6) : dist (loop t i) (loop 0 i) = 34 * t := by
  unfold loop
  rw [pos_wall, pos_wall, dist_eq_norm, ← sub_smul, norm_smul, norm_axis, Real.norm_eq_abs,
    abs_of_neg (by unfold radius; linarith)]
  unfold radius
  ring

end WantedExt.Biology.HexagonalSpringNetworkWanted.Mesh
