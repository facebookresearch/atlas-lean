/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GraphTheory.PlanarQueueNumber.SegmentMotion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Proper crossings detected by triangle orientations -/

namespace PlanarQueueNumber.Geometry

open SimpleGraph

-- A cyclic permutation of the three points preserves the signed area.
public theorem orient_cyclic (a b c : ℝ × ℝ) : orient b c a = orient a b c := by unfold orient; ring

-- Swapping two points reverses the signed area.
public theorem orient_swap (a b c : ℝ × ℝ) : orient a c b = -orient a b c := by unfold orient; ring

private theorem crossing_fraction {x y : ℝ} (h : x * y < 0) :
    0 ≤ x / (x - y) ∧ x / (x - y) ≤ 1 ∧ x - y ≠ 0 := by
  rcases mul_neg_iff.mp h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · have hpos : 0 < x - y := by linarith
    exact ⟨div_nonneg hx.le hpos.le, (div_le_one hpos).mpr (by linarith), hpos.ne'⟩
  · have hneg : x - y < 0 := by linarith
    exact ⟨div_nonneg_of_nonpos hx.le hneg.le, (div_le_one_of_neg hneg).mpr (by linarith), hneg.ne⟩

/-- **Intersection by mutual straddling.** When both pairs of endpoints strictly straddle the
other supporting line, the two closed segments intersect. -/
public theorem intersect_of_straddle {a b c d : ℝ × ℝ}
    (h₁ : orient a b c * orient a b d < 0) (h₂ : orient c d a * orient c d b < 0) :
    (Segment a b ∩ Segment c d).Nonempty := by
  obtain ⟨ht₀, ht₁, ht'⟩ := crossing_fraction h₁
  obtain ⟨hs₀, hs₁, hs'⟩ := crossing_fraction h₂
  let s := orient c d a / (orient c d a - orient c d b)
  let t := orient a b c / (orient a b c - orient a b d)
  refine ⟨(a.1 + s * (b.1 - a.1), a.2 + s * (b.2 - a.2)), ⟨s, hs₀, hs₁, rfl, rfl⟩,
    t, ht₀, ht₁, ?_, ?_⟩ <;> dsimp [s, t] <;> field_simp [ht', hs'] <;> unfold orient <;> ring

end PlanarQueueNumber.Geometry
