/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Geometry.AnySegmentsIntersect
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Input and walls for a trapezoidal map

A finite collection of closed nonvertical segments lies strictly inside a nondegenerate
axis-parallel rectangle. Segments may share endpoints but have no other intersections, and
any distinct endpoints have distinct abscissas. Vertical walls stop at the first segment hit
strictly away from the launching endpoint, or at the rectangle if there is no such hit.

## References

* David M. Mount, *CMSC 754: Computational Geometry*, University of Maryland, Spring 2020,
  Lecture 8, “Trapezoidal Map”, pp. 53–54, Fig. 46.
  <https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf>
-/

@[expose] public section

open Set

namespace Cslib.Algorithms.Lean.Geometry

local notation "Plane" => ℝ × ℝ
local notation "seg[" s "]" => segment ℝ (s : Plane × Plane).1 s.2

/-- **Input to a trapezoidal map.** A finite set of closed real planar segments, each stored
left endpoint first, in the interior of a rectangle of positive width and height. Distinct
segments can meet only at endpoints of both. Distinct endpoint points have distinct
$x$-coordinates, so multiple segments can share a single endpoint. The segment set may be empty. -/
structure TrapezoidalMapInput where
  /-- **Input segments.** The finite set of endpoint pairs. -/
  segments : Finset (Plane × Plane)
  /-- **Lower left corner.** The lower left point of the enclosing rectangle. -/
  lo : Plane
  /-- **Upper right corner.** The upper right point of the enclosing rectangle. -/
  hi : Plane
  /-- **Positive width.** The left side is strictly left of the right side. -/
  width : lo.1 < hi.1
  /-- **Positive height.** The lower side is strictly below the upper side. -/
  height : lo.2 < hi.2
  /-- **Left-to-right representation.** The first endpoint is strictly left of the second. -/
  ordered : ∀ s ∈ segments, s.1.1 < s.2.1
  /-- **Interior containment.** Every closed input segment is inside the open rectangle. -/
  inside : ∀ s ∈ segments, seg[s] ⊆ Ioo lo.1 hi.1 ×ˢ Ioo lo.2 hi.2
  /-- **Common endpoint intersections.** Points of intersection of distinct input segments
  are endpoints of both segments. -/
  meet : (segments : Set (Plane × Plane)).Pairwise
    fun s t ↦ seg[s] ∩ seg[t] ⊆ ({s.1, s.2} : Set Plane) ∩ {t.1, t.2}
  /-- **Distinct endpoint abscissas.** An endpoint is determined by its $x$-coordinate. -/
  endpoint_inj : InjOn Prod.fst (⋃ s ∈ segments, ({s.1, s.2} : Set Plane))

namespace TrapezoidalMapInput

variable (D : TrapezoidalMapInput)

/-- **Segment endpoints.** The set of points that are endpoints of input segments; a shared
endpoint is a single point. Rectangle corners are not included. -/
def endpoints : Set Plane := ⋃ s ∈ D.segments, ({s.1, s.2} : Set Plane)

/-- **Possible upper and lower supports.** The input segments together with the two horizontal
sides of the rectangle, all stored left endpoint first. -/
noncomputable def supports : Finset (Plane × Plane) := by
  classical
  exact insert (D.lo, (D.hi.1, D.lo.2)) (insert ((D.lo.1, D.hi.2), D.hi) D.segments)

/-- **Vertical walls.** Points in the closed rectangle at the abscissa of an input endpoint
with no input-segment point strictly between them and that endpoint on the vertical line.
Thus the launch point and the first hit in either direction are included. The launch point
never counts as a hit. See Mount, Lecture 8, pp. 53–54. -/
def walls : Set Plane :=
  {p ∈ Icc D.lo.1 D.hi.1 ×ˢ Icc D.lo.2 D.hi.2 | ∃ e ∈ D.endpoints, p.1 = e.1 ∧
    ¬ ∃ s ∈ D.segments, ∃ y ∈ Ioo (min p.2 e.2) (max p.2 e.2), (p.1, y) ∈ seg[s]}

/-- **The region left after cutting.** The open rectangle minus the closed input segments
and the vertical walls. Points on the rectangle boundary are excluded. -/
def freeRegion : Set Plane :=
  (Ioo D.lo.1 D.hi.1 ×ˢ Ioo D.lo.2 D.hi.2) \ ((⋃ s ∈ D.segments, seg[s]) ∪ D.walls)

/-- **Wall membership.** In the closed rectangle, a point is on a wall exactly when it shares
an abscissa with an input endpoint and no input segment lies strictly between the two points
on that vertical line. -/
theorem mem_walls_iff {p : Plane} : p ∈ D.walls ↔
    p ∈ Icc D.lo.1 D.hi.1 ×ˢ Icc D.lo.2 D.hi.2 ∧
      ∃ e ∈ D.endpoints, p.1 = e.1 ∧
        ¬ ∃ s ∈ D.segments, ∃ y ∈ Ioo (min p.2 e.2) (max p.2 e.2), (p.1, y) ∈ seg[s] :=
  Iff.rfl

/-- **Free point characterization.** A point of the open rectangle is free precisely when
it lies on no input segment and every input endpoint sharing its abscissa is separated from
it by an input-segment point strictly between them. -/
theorem mem_freeRegion_iff {p : Plane} : p ∈ D.freeRegion ↔
    p ∈ Ioo D.lo.1 D.hi.1 ×ˢ Ioo D.lo.2 D.hi.2 ∧
      (∀ s ∈ D.segments, p ∉ seg[s]) ∧
      ∀ e ∈ D.endpoints, p.1 = e.1 →
        ∃ s ∈ D.segments, ∃ y ∈ Ioo (min p.2 e.2) (max p.2 e.2), (p.1, y) ∈ seg[s] := by
  classical
  constructor
  · rintro ⟨hp, hn⟩
    have hc : p ∈ Icc D.lo.1 D.hi.1 ×ˢ Icc D.lo.2 D.hi.2 :=
      ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
    refine ⟨hp, fun s hs hps ↦ hn (Or.inl (mem_iUnion₂.2 ⟨s, hs, hps⟩)), ?_⟩
    intro e he hxe
    by_contra! h
    exact hn (Or.inr ((D.mem_walls_iff).2 ⟨hc, e, he, hxe, by
      rintro ⟨s, hs, y, hy, hsy⟩
      exact h s hs y hy hsy⟩))
  · rintro ⟨hp, hs, hw⟩
    refine ⟨hp, fun hn ↦ ?_⟩
    rcases hn with hn | hn
    · obtain ⟨s, h, hps⟩ := mem_iUnion₂.1 hn
      exact hs s h hps
    · obtain ⟨_, e, he, hxe, hnone⟩ := (D.mem_walls_iff).1 hn
      exact hnone (hw e he hxe)

/-- **Endpoint membership.** An endpoint is either the left or the right endpoint of some
input segment. -/
theorem mem_endpoints_iff {p : Plane} : p ∈ D.endpoints ↔
    ∃ s ∈ D.segments, p = s.1 ∨ p = s.2 := by
  simp [endpoints]

/-- **Four bounds of an open region.** The region is between two supporting segments
(input segments or the horizontal sides of the rectangle) over an open interval $(l,r)$.
Both supports span $[l,r]$ and their heights are ordered there. Each end of the interval is the
corresponding vertical side of the rectangle or the abscissa of an input endpoint in the closed
vertical gap. At least one of the two vertical sides has positive length, allowing a triangle
when the other collapses. This predicate describes the shape and the provenance of its bounds;
it does not assert that the region is a connected component of the free region. -/
def HasTrapezoidalBounds (F : Set Plane) : Prop :=
  ∃ b ∈ D.supports, ∃ t ∈ D.supports, ∃ l r : ℝ, l < r ∧
    Icc l r ⊆ Icc b.1.1 b.2.1 ∧ Icc l r ⊆ Icc t.1.1 t.2.1 ∧
    (∀ x ∈ Icc l r, lineY b.1 b.2 x ≤ lineY t.1 t.2 x) ∧
    (l = D.lo.1 ∨ ∃ e ∈ D.endpoints, e.1 = l ∧
      e.2 ∈ Icc (lineY b.1 b.2 l) (lineY t.1 t.2 l)) ∧
    (r = D.hi.1 ∨ ∃ e ∈ D.endpoints, e.1 = r ∧
      e.2 ∈ Icc (lineY b.1 b.2 r) (lineY t.1 t.2 r)) ∧
    (lineY b.1 b.2 l < lineY t.1 t.2 l ∨ lineY b.1 b.2 r < lineY t.1 t.2 r) ∧
    F = {p | p.1 ∈ Ioo l r ∧ p.2 ∈ Ioo (lineY b.1 b.2 p.1) (lineY t.1 t.2 p.1)}

/-- **Four bounds supported by two input segments.** Two input segments spanning $[l,r]$,
$l<r$, certify the bounds of the open strip between them if their heights are ordered on
$[l,r]$, at least one end has positive height, and each end is on the corresponding rectangle
side or contains an input endpoint in the closed vertical gap. -/
theorem hasTrapezoidalBounds_of_input_supports {F : Set Plane} {b t : Plane × Plane} {l r : ℝ}
    (hb : b ∈ D.segments) (ht : t ∈ D.segments) (hlr : l < r)
    (hbSpan : Icc l r ⊆ Icc b.1.1 b.2.1) (htSpan : Icc l r ⊆ Icc t.1.1 t.2.1)
    (horder : ∀ x ∈ Icc l r, lineY b.1 b.2 x ≤ lineY t.1 t.2 x)
    (hl : l = D.lo.1 ∨ ∃ e ∈ D.endpoints, e.1 = l ∧
      e.2 ∈ Icc (lineY b.1 b.2 l) (lineY t.1 t.2 l))
    (hr : r = D.hi.1 ∨ ∃ e ∈ D.endpoints, e.1 = r ∧
      e.2 ∈ Icc (lineY b.1 b.2 r) (lineY t.1 t.2 r))
    (hpos : lineY b.1 b.2 l < lineY t.1 t.2 l ∨ lineY b.1 b.2 r < lineY t.1 t.2 r)
    (hF : F = {p | p.1 ∈ Ioo l r ∧ p.2 ∈ Ioo (lineY b.1 b.2 p.1) (lineY t.1 t.2 p.1)}) :
    D.HasTrapezoidalBounds F := by
  classical
  exact ⟨b, by simp [supports, hb], t, by simp [supports, ht], l, r, hlr, hbSpan, htSpan,
    horder, hl, hr, hpos, hF⟩

/-- **Horizontal extent of a region with four bounds.** Its projection onto the horizontal
axis is the whole open interval $(l,r)$, with $l<r$. Each endpoint of this interval is the
abscissa of the corresponding vertical side of the rectangle or of an input endpoint. -/
theorem HasTrapezoidalBounds.exists_abscissaInterval {D : TrapezoidalMapInput}
    {F : Set Plane} (h : D.HasTrapezoidalBounds F) :
    ∃ l r : ℝ, l < r ∧ (l = D.lo.1 ∨ ∃ e ∈ D.endpoints, e.1 = l) ∧
      (r = D.hi.1 ∨ ∃ e ∈ D.endpoints, e.1 = r) ∧ Prod.fst '' F = Ioo l r := by
  obtain ⟨b, _, t, _, l, r, hlr, _, _, horder, hl, hr, hpos, rfl⟩ := h
  refine ⟨l, r, hlr, hl.imp id ?_, hr.imp id ?_, ?_⟩
  · rintro ⟨e, he, hx, _⟩
    exact ⟨e, he, hx⟩
  · rintro ⟨e, he, hx, _⟩
    exact ⟨e, he, hx⟩
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact hp.1
  · intro hx
    let gap (z : ℝ) := lineY t.1 t.2 z - lineY b.1 b.2 z
    let slope (s : Plane × Plane) := (s.2.2 - s.1.2) / (s.2.1 - s.1.1)
    have hd (u v : ℝ) : gap u - gap v = (u - v) * (slope t - slope b) := by
      dsimp [gap, slope]
      linear_combination lineY_sub t.1 t.2 u v - lineY_sub b.1 b.2 u v
    have hinterp : (r - l) * gap x = (r - x) * gap l + (x - l) * gap r := by
      linear_combination (r - l) * hd x l - (x - l) * hd r l
    have hleft : 0 ≤ gap l := sub_nonneg.mpr (horder l ⟨le_rfl, hlr.le⟩)
    have hright : 0 ≤ gap r := sub_nonneg.mpr (horder r ⟨hlr.le, le_rfl⟩)
    have hmul : 0 < (r - l) * gap x := by
      rw [hinterp]
      have hxl := sub_pos.mpr hx.1
      have hrx := sub_pos.mpr hx.2
      rcases hpos with hp | hp
      · exact add_pos_of_pos_of_nonneg (mul_pos hrx (sub_pos.mpr hp)) (mul_nonneg hxl.le hright)
      · exact add_pos_of_nonneg_of_pos (mul_nonneg hrx.le hleft) (mul_pos hxl (sub_pos.mpr hp))
    have hlt : lineY b.1 b.2 x < lineY t.1 t.2 x :=
      sub_pos.mp (pos_of_mul_pos_right hmul (sub_nonneg.mpr hlr.le))
    obtain ⟨y, hy⟩ := exists_between hlt
    exact ⟨(x, y), ⟨hx, hy⟩, rfl⟩

end TrapezoidalMapInput
end Cslib.Algorithms.Lean.Geometry
