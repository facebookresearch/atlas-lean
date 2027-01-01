/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.MetricSpace.GromovHausdorff
import Mathlib.Tactic.Linarith

/-!
# Distance levels in a space close to an interval

In a nonempty compact metric space at Gromov–Hausdorff distance less than
`δ` from a compact interval, measure height from a point matching
the left endpoint. The triangle inequality bounds the diameter of
each level by `6 * δ`.
-/

namespace MathlibExt.Geometry.TorusCollapse

/-- If a nonempty compact metric space is within Gromov–Hausdorff
distance strictly less than `δ` of `[0, L]` with `0 ≤ L`, there is a
point `a` with a farthest point `b` at distance at least `L - 2 * δ`.
Any two points equidistant from `a` are at most `6 * δ` apart. -/
public theorem interval_levels {M : Type*} [MetricSpace M] [CompactSpace M] [Nonempty M]
    {L δ : ℝ} [hL : Fact (0 ≤ L)]
    (hd : GromovHausdorff.ghDist M (Set.Icc (0 : ℝ) L) < δ) :
    ∃ a b : M, L - 2 * δ ≤ dist a b ∧ (∀ x, dist a x ≤ dist a b) ∧
      ∀ x y, dist a x = dist a y → dist x y ≤ 6 * δ := by
  obtain ⟨φ, ψ, hi, hj, he⟩ :=
    GromovHausdorff.ghDist_eq_hausdorffDist M (Set.Icc (0 : ℝ) L)
  rw [he] at hd
  have hf := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
    (Set.range_nonempty φ) (Set.range_nonempty ψ)
    (isCompact_range hi.continuous).isBounded (isCompact_range hj.continuous).isBounded
  let u : Set.Icc (0 : ℝ) L := ⟨0, le_rfl, hL.out⟩
  let v : Set.Icc (0 : ℝ) L := ⟨L, hL.out, le_rfl⟩
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt'
    (Set.mem_range_self u) hd hf
  obtain ⟨_, ⟨c, rfl⟩, hc⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt'
    (Set.mem_range_self v) hd hf
  obtain ⟨b, _, hb⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (continuous_const.dist continuous_id : Continuous (fun x => dist a x)).continuousOn
  have approx (x : M) (t : Set.Icc (0 : ℝ) L) (h : dist (φ x) (ψ t) < δ) :
      |dist a x - t.val| ≤ 2 * δ := by
    have h' := dist_dist_dist_le (φ a) (φ x) (ψ u) (ψ t)
    rw [hi.dist_eq, hj.dist_eq, dist_comm u t, Subtype.dist_eq, Real.dist_eq,
      Real.dist_eq, show u.val = 0 from rfl, sub_zero, abs_of_nonneg t.property.1] at h'
    linarith
  refine ⟨a, b, ?_, fun x => hb (Set.mem_univ x), fun x y hxy => ?_⟩
  · have h : dist a c ≤ dist a b := hb (Set.mem_univ c)
    have h' : |dist a c - L| ≤ 2 * δ := approx c v hc
    linarith [(abs_le.mp h').1]
  obtain ⟨_, ⟨s, rfl⟩, hs⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt
    (Set.mem_range_self x) hd hf
  obtain ⟨_, ⟨t, rfl⟩, ht⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt
    (Set.mem_range_self y) hd hf
  have hst : |s.val - t.val| ≤ 4 * δ := by
    rcases abs_le.mp (approx x s hs) with ⟨h₁, h₂⟩
    rcases abs_le.mp (approx y t ht) with ⟨h₃, h₄⟩
    rw [abs_le]
    constructor <;> linarith
  have h := dist_triangle4_right (φ x) (φ y) (ψ s) (ψ t)
  rw [hi.dist_eq, hj.dist_eq, Subtype.dist_eq, Real.dist_eq] at h
  linarith

end MathlibExt.Geometry.TorusCollapse
