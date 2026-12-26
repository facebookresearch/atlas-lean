/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.Planarity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Separating projections for the cubic matching drawing

Use integer projections to check a pair of edges. If the projection intervals just touch,
neither projection may be constant. Then a meeting point must be an endpoint of both edges.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsPlanarCubic.Drawing

/-- Integer coordinates in the layout. -/
abbrev Point := ℤ × ℤ

/-- Cast the layout coordinates to the real plane used by `SimpleGraph.Segment`. -/
def plot (a : Point) : ℝ × ℝ := (a.1, a.2)

/-- Scalar projection without normalization. -/
def proj (n a : Point) : ℤ := n.1 * a.1 + n.2 * a.2

/-- A strict gap, or contact of two nonconstant projected segments. -/
def gap (a b c d : ℤ) : Bool :=
  decide (max a b < min c d ∨ (max a b = min c d ∧ a ≠ b ∧ c ≠ d))

/-- Test the projected intervals in either order. -/
def separates (n a b c d : Point) : Bool :=
  gap (proj n a) (proj n b) (proj n c) (proj n d) ||
  gap (proj n c) (proj n d) (proj n a) (proj n b)

/-- Some integer projection separates the segments between the given lattice points. -/
def Apart (a b c d : Point) : Prop := ∃ n, separates n a b c d = true

variable {a b c d : Point}

/-- A separating projection works in either order. -/
theorem Apart.symm (h : Apart a b c d) : Apart c d a b := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, by simpa only [separates, Bool.or_comm] using hn⟩

/-- Reversing the first edge preserves separation. -/
theorem Apart.flip (h : Apart a b c d) : Apart b a c d := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, ?_⟩
  simpa only [separates, gap, min_comm (proj n b) (proj n a),
    max_comm (proj n b) (proj n a), ne_comm (a := proj n b) (b := proj n a)] using hn

/-- A common lattice translation preserves separation. -/
theorem Apart.translate (h : Apart a b c d) (v : Point) :
    Apart (v + a) (v + b) (v + c) (v + d) := by
  obtain ⟨n, hn⟩ := h
  have add (w : Point) : proj n (v + w) = proj n v + proj n w := by
    simp only [proj, Prod.fst_add, Prod.snd_add]
    ring
  refine ⟨n, ?_⟩
  simp only [separates, gap, add, Bool.or_eq_true, decide_eq_true_eq] at hn ⊢
  omega

private def value (n : Point) (p : ℝ × ℝ) : ℝ := n.1 * p.1 + n.2 * p.2

private theorem bounds (n : Point) {p : ℝ × ℝ} (h : p ∈ SimpleGraph.Segment (plot a) (plot b)) :
    (min (proj n a) (proj n b) : ℤ) ≤ value n p ∧
    value n p ≤ (max (proj n a) (proj n b) : ℤ) ∧
    (proj n a ≠ proj n b → p ≠ plot a → p ≠ plot b →
      (min (proj n a) (proj n b) : ℤ) < value n p ∧
      value n p < (max (proj n a) (proj n b) : ℤ)) := by
  obtain ⟨t, h0, h1, x, y⟩ := h
  have e : value n p = (1 - t) * (proj n a : ℝ) + t * (proj n b : ℝ) := by
    unfold value proj
    rw [x, y]
    simp only [plot, Int.cast_mul, Int.cast_add]
    ring
  rw [e, Int.cast_min, Int.cast_max]
  have ht : 0 ≤ 1 - t := sub_nonneg.mpr h1
  let u : ℝ := proj n a
  let v : ℝ := proj n b
  refine ⟨?_, ?_, ?_⟩
  · nlinarith only [mul_le_mul_of_nonneg_left (min_le_left u v) ht,
      mul_le_mul_of_nonneg_left (min_le_right u v) h0]
  · nlinarith only [mul_le_mul_of_nonneg_left (le_max_left u v) ht,
      mul_le_mul_of_nonneg_left (le_max_right u v) h0]
  intro ne ha hb
  have hpos : 0 < t := h0.lt_of_ne fun eq => ha (Prod.ext
    (by simpa [← eq] using x) (by simpa [← eq] using y))
  have hlt : 0 < 1 - t := sub_pos.mpr (h1.lt_of_ne fun eq => hb (Prod.ext
    (by rw [x, eq]; ring) (by rw [y, eq]; ring)))
  have huv : u ≠ v := by unfold u v; exact_mod_cast ne
  rcases lt_or_gt_of_ne huv with h | h
  · rw [min_eq_left h.le, max_eq_right h.le]
    constructor <;> nlinarith only [mul_pos hpos (sub_pos.mpr h), mul_pos hlt (sub_pos.mpr h)]
  rw [min_eq_right h.le, max_eq_left h.le]
  constructor <;> nlinarith only [mul_pos hpos (sub_pos.mpr h), mul_pos hlt (sub_pos.mpr h)]

private theorem contact {n : Point} (h : gap (proj n a) (proj n b) (proj n c) (proj n d) = true)
    {p : ℝ × ℝ} (hp : p ∈ SimpleGraph.Segment (plot a) (plot b))
    (hq : p ∈ SimpleGraph.Segment (plot c) (plot d)) :
    (p = plot a ∨ p = plot b) ∧ (p = plot c ∨ p = plot d) := by
  obtain ⟨_, hu, hs⟩ := bounds n hp
  obtain ⟨hl, _, ht⟩ := bounds n hq
  have hle : min (proj n c) (proj n d) ≤ max (proj n a) (proj n b) := by
    exact_mod_cast hl.trans hu
  rw [gap, decide_eq_true_eq] at h
  obtain ⟨e, hab, hcd⟩ := h.resolve_left (not_lt.mpr hle)
  constructor
  · by_contra! hne
    have hh := (hs hab hne.1 hne.2).2
    rw [e] at hh
    exact hh.not_ge hl
  by_contra! hne
  rw [e] at hu
  exact (ht hcd hne.1 hne.2).1.not_ge hu

/-- Segments with a separating projection intersect only at endpoints common to both. -/
theorem Apart.meet (h : Apart a b c d) {p : ℝ × ℝ}
    (hp : p ∈ SimpleGraph.Segment (plot a) (plot b))
    (hq : p ∈ SimpleGraph.Segment (plot c) (plot d)) :
    p ∈ ({plot a, plot b} : Set (ℝ × ℝ)) ∩ {plot c, plot d} := by
  obtain ⟨n, hn⟩ := h
  rcases Bool.or_eq_true_iff.mp hn with e | e
  · exact contact e hp hq
  exact (contact e hq hp).symm

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsPlanarCubic.Drawing
