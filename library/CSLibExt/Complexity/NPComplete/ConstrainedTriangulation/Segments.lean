/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ConstrainedTriangulationDefs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integer tests for segments between lattice points

Points with natural coordinates and the closed real segments between them. `left a b c` says that
`c` lies strictly to the left of the line from `a` to `b`. The Boolean test `apart` implies that two
segments meet only in common endpoints (`meetsAtEnds_of_apart`), and the Boolean test `crosses`
implies that they meet elsewhere (`not_meetsAtEnds_of_crosses`); both tests are invariant under
translation. `false_of_mem_cone`: a segment from a vertex of a counterclockwise triangle that points
into the triangle and ends beyond the opposite side meets one of the three sides outside common
endpoints.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ConstrainedTriangulation

/-- A point with natural coordinates. -/
abbrev Pt := ℕ × ℕ

/-- The point in the real plane. -/
noncomputable def toPlane (p : Pt) : ℝ × ℝ := (p.1, p.2)

/-- Twice the signed area of the triangle `a b c`. -/
def area (a b c : Pt) : ℤ :=
  ((b.1 : ℤ) - a.1) * ((c.2 : ℤ) - a.2) - ((b.2 : ℤ) - a.2) * ((c.1 : ℤ) - a.1)

/-- `c` lies strictly to the left of the line from `a` to `b`. -/
def left (a b c : Pt) : Bool :=
  decide (a.2 * b.1 + b.2 * c.1 + c.2 * a.1 < a.1 * b.2 + b.1 * c.2 + c.1 * a.2)

/-- The left-turn test succeeds exactly when the signed area is positive. -/
theorem left_iff (a b c : Pt) : left a b c = true ↔ 0 < area a b c := by
  have h : area a b c = ((a.1 * b.2 + b.1 * c.2 + c.1 * a.2 : ℕ) : ℤ) -
      ((a.2 * b.1 + b.2 * c.1 + c.2 * a.1 : ℕ) : ℤ) := by
    unfold area; push_cast; ring
  rw [left, decide_eq_true_eq, h, sub_pos, Nat.cast_lt]

private theorem area_add (a b c t : Pt) : area (a + t) (b + t) (c + t) = area a b c := by
  simp only [area, Prod.fst_add, Prod.snd_add]; push_cast; ring

/-- A common translation preserves the left-turn test. -/
theorem left_add (a b c t : Pt) : left (a + t) (b + t) (c + t) = left a b c := by
  rw [Bool.eq_iff_iff, left_iff, left_iff, area_add]

/-- Exchanging the first two vertices negates the doubled signed area. -/
theorem area_swap (a b c : Pt) : area b a c = -area a b c := by unfold area; ring

/-- Cyclically permuting the vertices preserves the doubled signed area. -/
theorem area_rotate (a b c : Pt) : area b c a = area a b c := by unfold area; ring

/-- The closed segments `[a, b]` and `[c, d]` meet only in common endpoints. -/
def MeetsAtEnds (a b c d : Pt) : Prop :=
  SimpleGraph.Segment (toPlane a) (toPlane b) ∩ SimpleGraph.Segment (toPlane c) (toPlane d) ⊆
    ({toPlane a, toPlane b} : Set (ℝ × ℝ)) ∩ {toPlane c, toPlane d}

private theorem segment_comm (p q : ℝ × ℝ) : SimpleGraph.Segment p q = SimpleGraph.Segment q p := by
  have key (p q : ℝ × ℝ) : SimpleGraph.Segment p q ⊆ SimpleGraph.Segment q p := by
    rintro z ⟨t, h0, h1, hx, hy⟩
    exact ⟨1 - t, by linarith, by linarith, by rw [hx]; ring, by rw [hy]; ring⟩
  exact (key p q).antisymm (key q p)

/-- The condition that two segments meet only at common endpoints is symmetric. -/
theorem MeetsAtEnds.symm {a b c d : Pt} (h : MeetsAtEnds a b c d) : MeetsAtEnds c d a b := by
  unfold MeetsAtEnds at *
  rwa [Set.inter_comm, Set.inter_comm {toPlane c, toPlane d}]

/-- Reversing the first segment preserves the condition of meeting only at common endpoints. -/
theorem MeetsAtEnds.swap {a b c d : Pt} (h : MeetsAtEnds a b c d) : MeetsAtEnds b a c d := by
  unfold MeetsAtEnds at *
  rwa [segment_comm, Set.pair_comm]

/-- Whether `q` lies between `p` and `r`, inclusively and in either order. -/
def between (p q r : ℕ) : Bool := decide (p ≤ q ∧ q ≤ r) || decide (r ≤ q ∧ q ≤ p)

/-- Whether `a`, `b` and `d` are noncollinear or `a` lies between `b` and `d` in both
coordinates. -/
def share (a b d : Pt) : Bool :=
  left a b d || left b a d || (between b.1 a.1 d.1 && between b.2 a.2 d.2)

/-- A vertical or horizontal line strictly separates the two segments. -/
def boxed (a b c d : Pt) : Bool :=
  decide (a.1 < c.1 ∧ a.1 < d.1 ∧ b.1 < c.1 ∧ b.1 < d.1) ||
  decide (c.1 < a.1 ∧ d.1 < a.1 ∧ c.1 < b.1 ∧ d.1 < b.1) ||
  decide (a.2 < c.2 ∧ a.2 < d.2 ∧ b.2 < c.2 ∧ b.2 < d.2) ||
  decide (c.2 < a.2 ∧ d.2 < a.2 ∧ c.2 < b.2 ∧ d.2 < b.2)

/-- A sufficient test for `[a, b]` and `[c, d]` to meet only in common endpoints. -/
def apart (a b c d : Pt) : Bool :=
  boxed a b c d || (left a b c && left a b d) || (left b a c && left b a d) ||
    (left c d a && left c d b) || (left d c a && left d c b) ||
    (decide (a = c) && share a b d) || (decide (a = d) && share a b c) ||
    (decide (b = c) && share b a d) || (decide (b = d) && share b a c)

/-- A sufficient test for `[a, b]` and `[c, d]` to cross in an interior point of both. -/
def crosses (a b c d : Pt) : Bool :=
  (left a b c && left b a d || left b a c && left a b d) &&
    (left c d a && left d c b || left d c a && left c d b)

/-- A common translation preserves the segment separation test. -/
theorem apart_add (a b c d t : Pt) :
    apart (a + t) (b + t) (c + t) (d + t) = apart a b c d := by
  simp only [apart, boxed, share, between, left_add, Prod.fst_add, Prod.snd_add,
    add_lt_add_iff_right, add_le_add_iff_right, add_left_inj]

/-- A common translation preserves the segment crossing test. -/
theorem crosses_add (a b c d t : Pt) :
    crosses (a + t) (b + t) (c + t) (d + t) = crosses a b c d := by
  simp only [crosses, left_add]

-- The signed area as a function of a real point.
private noncomputable def areaR (a b : Pt) (z : ℝ × ℝ) : ℝ :=
  ((b.1 : ℝ) - a.1) * (z.2 - a.2) - ((b.2 : ℝ) - a.2) * (z.1 - a.1)

private theorem areaR_toPlane (a b c : Pt) : areaR a b (toPlane c) = (area a b c : ℝ) := by
  simp only [areaR, area, toPlane]; push_cast; ring

private theorem areaR_segment {a b c d : Pt} {z : ℝ × ℝ}
    (hz : z ∈ SimpleGraph.Segment (toPlane c) (toPlane d)) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ areaR a b z = (1 - t) * area a b c + t * area a b d ∧
      z.1 = c.1 + t * (d.1 - c.1) ∧ z.2 = c.2 + t * (d.2 - c.2) := by
  obtain ⟨t, h0, h1, hx, hy⟩ := hz
  simp only [toPlane] at hx hy
  refine ⟨t, h0, h1, ?_, hx, hy⟩
  rw [← areaR_toPlane, ← areaR_toPlane]
  simp only [areaR, toPlane, hx, hy]
  ring

private theorem areaR_self {a b : Pt} {z : ℝ × ℝ}
    (hz : z ∈ SimpleGraph.Segment (toPlane a) (toPlane b)) : areaR a b z = 0 := by
  obtain ⟨t, -, -, h, -⟩ := areaR_segment (a := a) (b := b) hz
  rw [h]; simp [area]; ring_nf; simp

private theorem combo_pos {t u v : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (hu : 0 < u) (hv : 0 < v) :
    0 < (1 - t) * u + t * v := by
  rcases h0.eq_or_lt with rfl | h0
  · simpa using hu
  · have := mul_pos h0 hv
    have := mul_nonneg (sub_nonneg.mpr h1) hu.le
    linarith

private theorem disjoint_of_left {a b c d : Pt} (hc : left a b c = true) (hd : left a b d = true) :
    MeetsAtEnds a b c d := by
  rintro z ⟨h1, h2⟩
  obtain ⟨t, h0, h1', h, -⟩ := areaR_segment (a := a) (b := b) h2
  rw [areaR_self h1] at h
  have := combo_pos h0 h1' (Int.cast_pos.mpr ((left_iff _ _ _).mp hc))
    (Int.cast_pos.mpr ((left_iff _ _ _).mp hd))
  exact absurd h this.ne

private theorem eq_of_between {p q r : ℕ} (h : between p q r = true) {t u x : ℝ} (ht : 0 ≤ t)
    (hu : 0 ≤ u) (h1 : x = q + t * (p - q)) (h2 : x = q + u * (r - q)) : x = q := by
  have mono (w : ℝ) (p q : ℕ) (hw : 0 ≤ w) (hpq : p ≤ q) :
      0 ≤ w * ((q : ℝ) - p) := mul_nonneg hw (sub_nonneg.mpr (by exact_mod_cast hpq))
  simp only [between, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · linarith [mono t _ _ ht h3, mono u _ _ hu h4]
  · linarith [mono t _ _ ht h4, mono u _ _ hu h3]

private theorem eq_of_share {a b d : Pt} (h : share a b d = true) {z : ℝ × ℝ}
    (h1 : z ∈ SimpleGraph.Segment (toPlane a) (toPlane b))
    (h2 : z ∈ SimpleGraph.Segment (toPlane a) (toPlane d)) : z = toPlane a := by
  obtain ⟨u, hu0, -, hu, hux, huy⟩ := areaR_segment (a := a) (b := b) h2
  rw [areaR_self h1, show area a b a = 0 by simp [area]] at hu
  obtain ⟨t, ht0, -, -, htx, hty⟩ := areaR_segment (a := a) (b := b) h1
  simp only [share, Bool.or_eq_true, Bool.and_eq_true, left_iff] at h
  have side (hs : area a b d ≠ 0) : z = toPlane a := by
    have hu' : u = 0 := by
      have : u * (area a b d : ℝ) = 0 := by simpa using hu.symm
      exact (mul_eq_zero.mp this).resolve_right (by exact_mod_cast hs)
    rw [hu'] at hux huy
    exact Prod.ext (by simpa [toPlane] using hux) (by simpa [toPlane] using huy)
  rcases h with (h | h) | ⟨hx, hy⟩
  · exact side h.ne'
  · exact side fun h0 => by rw [area_swap, h0] at h; simp at h
  · exact Prod.ext (eq_of_between hx ht0 hu0 htx hux) (eq_of_between hy ht0 hu0 hty huy)

private theorem meets_of_share {a b d : Pt} (h : share a b d = true) : MeetsAtEnds a b a d := by
  rintro z ⟨h1, h2⟩
  rw [eq_of_share h h1 h2]
  simp

private theorem combo_lt {a b c d t u : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (h1 : a < c) (h2 : a < d) (h3 : b < c) (h4 : b < d) :
    a + t * (b - a) < c + u * (d - c) := by
  have := combo_pos ht0 ht1 (combo_pos hu0 hu1 (sub_pos.mpr h1) (sub_pos.mpr h2))
    (combo_pos hu0 hu1 (sub_pos.mpr h3) (sub_pos.mpr h4))
  linarith

private theorem meetsAtEnds_of_boxed {a b c d : Pt} (h : boxed a b c d = true) :
    MeetsAtEnds a b c d := by
  rintro z ⟨⟨t, ht0, ht1, h1x, h1y⟩, ⟨u, hu0, hu1, h2x, h2y⟩⟩
  simp only [toPlane] at h1x h1y h2x h2y
  simp only [boxed, Bool.or_eq_true, decide_eq_true_eq] at h
  exfalso
  have cast {p q : ℕ} (h : p < q) : (p : ℝ) < q := by exact_mod_cast h
  rcases h with ((⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩) | ⟨h1, h2, h3, h4⟩) | ⟨h1, h2, h3, h4⟩
  · linarith [combo_lt ht0 ht1 hu0 hu1 (cast h1) (cast h2) (cast h3) (cast h4)]
  · linarith [combo_lt hu0 hu1 ht0 ht1 (cast h1) (cast h3) (cast h2) (cast h4)]
  · linarith [combo_lt ht0 ht1 hu0 hu1 (cast h1) (cast h2) (cast h3) (cast h4)]
  · linarith [combo_lt hu0 hu1 ht0 ht1 (cast h1) (cast h3) (cast h2) (cast h4)]

/-- If `apart` succeeds, the two closed segments meet only at common endpoints. -/
theorem meetsAtEnds_of_apart {a b c d : Pt} (h : apart a b c d = true) : MeetsAtEnds a b c d := by
  simp only [apart, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with (((((((h | h) | h) | h) | h) | h) | h) | h) | h
  · exact meetsAtEnds_of_boxed h
  · exact disjoint_of_left h.1 h.2
  · exact (disjoint_of_left h.1 h.2).swap
  · exact (disjoint_of_left h.1 h.2).symm
  · exact (disjoint_of_left h.1 h.2).swap.symm
  · obtain ⟨rfl, h⟩ := h
    exact meets_of_share h
  · obtain ⟨rfl, h⟩ := h
    exact (meets_of_share h).symm.swap.symm
  · obtain ⟨rfl, h⟩ := h
    exact (meets_of_share h).swap
  · obtain ⟨rfl, h⟩ := h
    exact (meets_of_share h).symm.swap.symm.swap

private theorem mem_ends_of_meets {a b c d : Pt} (h : MeetsAtEnds a b c d) {z : ℝ × ℝ}
    (h1 : z ∈ SimpleGraph.Segment (toPlane a) (toPlane b))
    (h2 : z ∈ SimpleGraph.Segment (toPlane c) (toPlane d)) :
    (z = toPlane a ∨ z = toPlane b) ∧ (z = toPlane c ∨ z = toPlane d) := by
  simpa using h ⟨h1, h2⟩

-- Two segments whose endpoints lie strictly on opposite sides of each other's lines cross.
private theorem not_meetsAtEnds_of_area {a b c d : Pt} (h1 : 0 < area a b c) (h2 : area a b d < 0)
    (h3 : area c d a < 0) (h4 : 0 < area c d b) : ¬ MeetsAtEnds a b c d := by
  intro h
  have h1' : (0 : ℝ) < area a b c := Int.cast_pos.mpr h1
  have h2' : (area a b d : ℝ) < 0 := Int.cast_lt_zero.mpr h2
  have h3' : (area c d a : ℝ) < 0 := Int.cast_lt_zero.mpr h3
  have h4' : (0 : ℝ) < area c d b := Int.cast_pos.mpr h4
  have hs : (area c d b : ℝ) - area c d a = area a b c - area a b d := by
    simp only [area]; push_cast; ring
  have hs0 : (0 : ℝ) < area c d b - area c d a := by linarith
  let t : ℝ := -area c d a / (area c d b - area c d a)
  let u : ℝ := area a b c / (area c d b - area c d a)
  have ht : t * (area c d b - area c d a) = -area c d a := div_mul_cancel₀ _ hs0.ne'
  have hu : u * (area c d b - area c d a) = area a b c := div_mul_cancel₀ _ hs0.ne'
  let z : ℝ × ℝ := (a.1 + t * (b.1 - a.1), a.2 + t * (b.2 - a.2))
  have hz1 : z ∈ SimpleGraph.Segment (toPlane a) (toPlane b) :=
    ⟨t, div_nonneg (by linarith) hs0.le, (div_le_one hs0).mpr (by linarith), rfl, rfl⟩
  have hz2 : z ∈ SimpleGraph.Segment (toPlane c) (toPlane d) := by
    refine ⟨u, div_nonneg h1'.le hs0.le, (div_le_one hs0).mpr (by linarith), ?_, ?_⟩
    · have e : (a.1 : ℝ) * (area c d b - area c d a) - area c d a * (b.1 - a.1) =
          c.1 * (area c d b - area c d a) + area a b c * (d.1 - c.1) := by
        simp only [area]; push_cast; ring
      refine mul_right_cancel₀ hs0.ne' ?_
      change ((a.1 : ℝ) + t * (b.1 - a.1)) * _ = ((c.1 : ℝ) + u * (d.1 - c.1)) * _
      linear_combination e + (b.1 - a.1 : ℝ) * ht - (d.1 - c.1 : ℝ) * hu
    · have e : (a.2 : ℝ) * (area c d b - area c d a) - area c d a * (b.2 - a.2) =
          c.2 * (area c d b - area c d a) + area a b c * (d.2 - c.2) := by
        simp only [area]; push_cast; ring
      refine mul_right_cancel₀ hs0.ne' ?_
      change ((a.2 : ℝ) + t * (b.2 - a.2)) * _ = ((c.2 : ℝ) + u * (d.2 - c.2)) * _
      linear_combination e + (b.2 - a.2 : ℝ) * ht - (d.2 - c.2 : ℝ) * hu
  have h0 := areaR_self hz2
  rcases (mem_ends_of_meets h hz1 hz2).1 with e | e <;> rw [e, areaR_toPlane] at h0
  · exact h3'.ne h0
  · exact h4'.ne' h0

/-- If `crosses` succeeds, the two closed segments meet outside their common endpoints. -/
theorem not_meetsAtEnds_of_crosses {a b c d : Pt} (h : crosses a b c d = true) :
    ¬ MeetsAtEnds a b c d := by
  have hs : area c d b - area c d a = area a b c - area a b d := by unfold area; ring
  have e1 := area_swap a b
  have e2 := area_swap c d
  simp only [crosses, Bool.and_eq_true, Bool.or_eq_true, left_iff, e1, e2] at h
  intro hm
  obtain ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, ⟨h3, h4⟩ | ⟨h3, h4⟩⟩ := h
  · omega
  · exact not_meetsAtEnds_of_area h1 (by omega) (by omega) h4 hm
  · exact not_meetsAtEnds_of_area h2 (by omega) (by rw [e2]; omega) (by rw [e2]; omega)
      hm.symm.swap.symm
  · omega

-- A segment that properly contains the segment `[p, a]` meets it outside common endpoints: `v` is
-- on the line through `p` and `a`, on the other side than `p` of a line through `a` and `b`.
private theorem not_meetsAtEnds_of_beyond {p a b v : Pt} (h1 : area p a v = 0)
    (h2 : 0 < area p a b ∧ area a b v < 0 ∨ area p a b < 0 ∧ 0 < area a b v) :
    ¬ MeetsAtEnds p v p a := by
  intro h
  have hd : area p v b = area p a b - area a b v := by
    have : area p a b = area a b v + area p a v + area p v b := by unfold area; ring
    omega
  have h1' : (area p a v : ℝ) = 0 := by rw [h1]; simp
  have hs0 : (area p v b : ℝ) ≠ 0 := by rw [Int.cast_ne_zero]; omega
  let t : ℝ := area p a b / area p v b
  have ht : t * area p v b = area p a b := div_mul_cancel₀ _ hs0
  have ht01 : 0 ≤ t ∧ t ≤ 1 := by
    rcases h2 with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · have a1 : (0 : ℝ) < area p a b := Int.cast_pos.mpr h2
      have a2 : (area p a b : ℝ) < area p v b := by rw [Int.cast_lt]; omega
      exact ⟨div_nonneg a1.le (a1.trans a2).le, (div_le_one (a1.trans a2)).mpr a2.le⟩
    · have a1 : (area p a b : ℝ) < 0 := Int.cast_lt_zero.mpr h2
      have a2 : (area p v b : ℝ) < area p a b := by rw [Int.cast_lt]; omega
      exact ⟨div_nonneg_of_nonpos a1.le (a2.trans a1).le,
        (div_le_one_of_neg (a2.trans a1)).mpr a2.le⟩
  have ha1 : toPlane a ∈ SimpleGraph.Segment (toPlane p) (toPlane v) := by
    refine ⟨t, ht01.1, ht01.2, ?_, ?_⟩
    · refine mul_right_cancel₀ hs0 ?_
      change (a.1 : ℝ) * _ = ((p.1 : ℝ) + t * (v.1 - p.1)) * _
      have e : (a.1 : ℝ) * area p v b = p.1 * area p v b + area p a b * (v.1 - p.1) -
          area p a v * (b.1 - p.1) := by simp only [area]; push_cast; ring
      linear_combination e - (v.1 - p.1 : ℝ) * ht - (b.1 - p.1 : ℝ) * h1'
    · refine mul_right_cancel₀ hs0 ?_
      change (a.2 : ℝ) * _ = ((p.2 : ℝ) + t * (v.2 - p.2)) * _
      have e : (a.2 : ℝ) * area p v b = p.2 * area p v b + area p a b * (v.2 - p.2) -
          area p a v * (b.2 - p.2) := by simp only [area]; push_cast; ring
      linear_combination e - (v.2 - p.2 : ℝ) * ht - (b.2 - p.2 : ℝ) * h1'
  have ha2 : toPlane a ∈ SimpleGraph.Segment (toPlane p) (toPlane a) :=
    ⟨1, zero_le_one, le_rfl, by ring, by ring⟩
  rcases (mem_ends_of_meets h ha1 ha2).1 with e | e
  · have := areaR_toPlane p b a
    rw [e, areaR_toPlane, show area p b p = 0 by simp [area]] at this
    have h0 : area p b a = 0 := by exact_mod_cast this.symm
    have : area p b a = -area p a b := by unfold area; ring
    omega
  · have := areaR_toPlane a b a
    rw [e, areaR_toPlane, show area a b a = 0 by simp [area]] at this
    have h0 : area a b v = 0 := by exact_mod_cast this
    omega

/-- In a counterclockwise triangle `p a b`, if `v` lies in the closed angle at `p` strictly beyond
the line through `a` and `b`, then `[p, v]` cannot meet all three sides only at common
endpoints. -/
theorem false_of_mem_cone {p a b v : Pt} (h0 : 0 < area p a b) (h1 : 0 ≤ area p a v)
    (h2 : 0 ≤ area p v b) (h3 : area a b v < 0) (ha : MeetsAtEnds p v p a)
    (hb : MeetsAtEnds p v p b) (hab : MeetsAtEnds p v a b) : False := by
  have e1 : area p b v = -area p v b := by unfold area; ring
  have e2 : area p b a = -area p a b := by unfold area; ring
  have e3 : area b a v = -area a b v := by unfold area; ring
  have e4 : area p v a = -area p a v := by unfold area; ring
  have e5 : area a b p = area p a b := by unfold area; ring
  rcases h1.eq_or_lt with h1 | h1
  · exact not_meetsAtEnds_of_beyond h1.symm (Or.inl ⟨h0, h3⟩) ha
  rcases h2.eq_or_lt with h2 | h2
  · exact not_meetsAtEnds_of_beyond (p := p) (a := b) (b := a) (v := v) (by omega)
      (Or.inr ⟨by omega, by omega⟩) hb
  exact not_meetsAtEnds_of_area (a := a) (b := b) (c := p) (d := v) (by omega) h3 (by omega) h2
    hab.symm

end MetaMathlibExt.Complexity.NPComplete.ConstrainedTriangulation
