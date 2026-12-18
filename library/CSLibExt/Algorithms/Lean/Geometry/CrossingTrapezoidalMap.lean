/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Geometry.SegmentSweepAdjacency
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Constructions.SumProd

/-!
# Vertical decomposition of crossing segments

Unlike `TrapezoidalMapInput`, the segments here may cross in their interiors or touch the
bounding square. Vertical walls start both at endpoints and at intersections. Within the square,
a point at the same abscissa is on the extension if no input segment or box edge lies strictly
between it and the launch point. This includes the first hit but not points beyond it.

## References

* ETH Zürich, *Computational Geometry*, autumn 2013, Chapter 10, Definition 10.1, p. 100.
  <https://ti.inf.ethz.ch/ew/courses/CG13/lecture/Chapter%2010.pdf>
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.Geometry.CrossingTrapezoidalMap

open Set

local notation "Pt" => ℝ × ℝ
local notation "Seg" => Pt × Pt
local notation "seg[" s "]" => segment ℝ (s : Seg).1 s.2

/-- **Sweep events of a finite segment set.** A point belongs to `events S` if there is a
bijection `e` from `Fin (Fintype.card ↥S)` to the elements of `S` for which the point belongs
to `segmentSweepEvents` of the indexed family `fun i => (e i).val`.

Source: derived here from `segmentSweepEvents`. -/
def events (S : Finset Seg) : Set Pt :=
  {p | ∃ e : Fin (Fintype.card (↥S)) ≃ ↥S, p ∈ segmentSweepEvents (fun i => (e i).val)}

/-- **Event membership.** For a finite set `S` of segments, `p ∈ events S` if and only if `p`
is an endpoint of a segment in `S` or belongs to the closed segments of two distinct members
of `S`.

Source: derived here. -/
theorem mem_events_iff {S : Finset Seg} {p : Pt} :
    p ∈ events S ↔ (∃ s ∈ S, p = s.1 ∨ p = s.2) ∨
      ∃ s ∈ S, ∃ t ∈ S, s ≠ t ∧ p ∈ seg[s] ∧ p ∈ seg[t] := by
  classical
  constructor
  · rintro ⟨e, h⟩
    rcases mem_segmentSweepEvents_iff.mp h with ⟨i, he⟩ | ⟨i, j, hij, hp, hq⟩
    · exact Or.inl ⟨(e i).val, (e i).property, he⟩
    · exact Or.inr ⟨(e i).val, (e i).property, (e j).val, (e j).property,
        fun h => hij (e.injective (Subtype.ext h)), hp, hq⟩
  · intro h
    let e := Fintype.equivFin (↥S)
    refine ⟨e.symm, mem_segmentSweepEvents_iff.mpr ?_⟩
    rcases h with ⟨s, hs, he⟩ | ⟨s, hs, t, ht, hst, hp, hq⟩
    · exact Or.inl ⟨e ⟨s, hs⟩, by simpa using he⟩
    · right
      refine ⟨e ⟨s, hs⟩, e ⟨t, ht⟩, fun h => hst (congrArg Subtype.val (e.injective h)), ?_, ?_⟩
      · simpa using hp
      · simpa using hq

/-- **Events of the empty arrangement.** The empty set of segments has no events: `events ∅ = ∅`.

Source: derived here. -/
@[simp] theorem events_empty : events (∅ : Finset Seg) = ∅ := by
  ext p
  simp [mem_events_iff]

/-- **General position in the closed unit square.** Each segment lies in $[0,1]^2$ and starts
strictly to the left of its end. Two distinct segments meet at most once; any meeting point is
an endpoint of both or has abscissa strictly between the endpoint abscissas of each. No three
distinct segments share a point, and distinct events have distinct abscissas.

Source: ETH Zürich, *Computational Geometry* (autumn 2013), §10.1, assumes the unit square,
nonvertical segments, the stated types of pairwise intersection, no triple intersection, and
distinct abscissas for distinct events. Storing endpoints from left to right is local. -/
structure InGeneralPosition (S : Finset Seg) : Prop where
  /-- **Endpoint order.** Each segment in `S` starts strictly to the left of its end.

  Source: derived here. -/
  ordered : ∀ s ∈ S, s.1.1 < s.2.1
  /-- **Containment.** Every closed segment in `S` is contained in the closed unit square.

  Source: ETH Zürich, *Computational Geometry* (autumn 2013), §10.1, p. 100. -/
  inside : ∀ s ∈ S, seg[s] ⊆ Icc 0 1 ×ˢ Icc 0 1
  /-- **Unique meeting point.** The intersection of two distinct segments of `S`
  contains at most one point.

  Source: ETH Zürich, *Computational Geometry* (autumn 2013), §10.1, p. 100. -/
  uniqueMeet : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → (seg[s] ∩ seg[t]).Subsingleton
  /-- **Types of meeting point.** If a point lies on two distinct segments of `S`,
  it is an endpoint of both or its abscissa lies strictly between the endpoint abscissas
  of each segment.

  Source: ETH Zürich, *Computational Geometry* (autumn 2013), §10.1, p. 100. -/
  meetKind : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → ∀ p ∈ seg[s] ∩ seg[t],
    ((p = s.1 ∨ p = s.2) ∧ (p = t.1 ∨ p = t.2)) ∨
    (s.1.1 < p.1 ∧ p.1 < s.2.1 ∧ t.1.1 < p.1 ∧ p.1 < t.2.1)
  /-- **No triple intersection.** The intersection of any three pairwise distinct
  segments of `S` is empty.

  Source: ETH Zürich, *Computational Geometry* (autumn 2013), §10.1, p. 100. -/
  noTriple : ∀ s ∈ S, ∀ t ∈ S, ∀ u ∈ S, s ≠ t → s ≠ u → t ≠ u →
    seg[s] ∩ seg[t] ∩ seg[u] = ∅
  /-- **Distinct event abscissas.** Two members of `events S` with the same first
  coordinate are equal.

  Source: ETH Zürich, *Computational Geometry* (autumn 2013), §10.1, p. 100. -/
  distinctX : (events S).InjOn Prod.fst

/-- **Vertical extension from a point.** A point $p$ belongs to the extension from $e$ exactly
when $p$ is in the closed unit square, $p_x=e_x$, and no point $(p_x,y)$ strictly between
$e_y$ and $p_y$ lies on an input segment or on any of the lines $x=0$, $x=1$, $y=0$, $y=1$.
The open interval excludes its endpoints, so reaching a blocker is allowed.

Source: ETH Zürich, *Computational Geometry* (autumn 2013), Chapter 10, Definition 10.1, p. 100.
The closed-square convention and blocking-line formula are specified here. -/
def verticalExtension (S : Finset Seg) (e : Pt) : Set Pt :=
  {p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 | e.1 = p.1 ∧
    ¬ ∃ y ∈ Ioo (min e.2 p.2) (max e.2 p.2),
      p.1 = 0 ∨ p.1 = 1 ∨ y = 0 ∨ y = 1 ∨ ∃ s ∈ S, (p.1, y) ∈ seg[s]}

/-- **Vertical walls of an arrangement.** The union of `verticalExtension S e` over all
$e$ in `events S`, including proper crossings and shared endpoints.

Source: ETH Zürich, *Computational Geometry* (autumn 2013), Chapter 10, Definition 10.1, p. 100.
Here the walls are modeled as a union of point sets. -/
def walls (S : Finset Seg) : Set Pt := ⋃ e ∈ events S, verticalExtension S e

/-- **An event lies on its wall.** If `e ∈ events S` and $e$ is in the closed unit square,
then `e ∈ walls S`.

Source: derived here. -/
theorem mem_walls_of_event {S : Finset Seg} {e : Pt} (he : e ∈ events S)
    (hbox : e ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) : e ∈ walls S := by
  unfold walls
  refine mem_iUnion₂.mpr ⟨e, he, ?_⟩
  refine ⟨hbox, rfl, ?_⟩
  simp

/-- **Input strokes.** The union of the given closed line segments.

Source: derived here from the input segments. -/
def strokes (S : Finset Seg) : Set Pt := ⋃ s ∈ S, seg[s]

/-- **Free region.** The interior $(0,1)^2$ of the unit square, minus the union of the
input strokes and the vertical walls.

Source: derived here from the unit-square construction. -/
def freeRegion (S : Finset Seg) : Set Pt :=
  (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) \ (strokes S ∪ walls S)

/-- **Cell data.** A set of points called vertices and two families of point sets called edges
and faces. The record imposes no incidence, openness or shape conditions on these sets.

Source: derived here as a record of point sets. -/
structure Cells where
  /-- **Vertex data.** The set of planar points recorded as vertices.

  Source: derived here. -/
  vertices : Set Pt
  /-- **Edge data.** The family of sets of planar points recorded as edges.

  Source: derived here. -/
  edges : Set (Set Pt)
  /-- **Face data.** The family of sets of planar points recorded as faces.

  Source: derived here. -/
  faces : Set (Set Pt)

/-- **Trapezoidal map of possibly crossing segments.** Its vertex set $V$ is the union of
the four corners, the events, and the wall points that meet a stroke or a horizontal box edge.
The edges are the connected components of the union of the box boundary, strokes, and walls
after removing $V$. The faces are the connected components of `freeRegion S`. These sets are
defined without assuming general position or a particular face shape.

Source: ETH Zürich, *Computational Geometry* (autumn 2013), Chapter 10, Definition 10.1, p. 100.
The source constructs the map under its general-position assumptions. Here the point-set
formulas define `trapezoidalMap S` for any finite `S`; they assert no face-shape theorem. -/
def trapezoidalMap (S : Finset Seg) : Cells :=
  let box : Set Pt := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  let boundary := box \ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)
  let corners : Set Pt := ({0, 1} : Set ℝ) ×ˢ ({0, 1} : Set ℝ)
  let hits := {p ∈ walls S | p ∈ strokes S ∨ p.2 = 0 ∨ p.2 = 1}
  let vertices := corners ∪ events S ∪ hits
  let openEdges := (boundary ∪ strokes S ∪ walls S) \ vertices
  ⟨vertices, {E | ∃ p ∈ openEdges, connectedComponentIn openEdges p = E},
    {F | ∃ p ∈ freeRegion S, connectedComponentIn (freeRegion S) p = F}⟩

/-- **Trapezoidal bounds.** There are $l<r$ and functions $a,b$ such that $F$ consists exactly
of the points $(x,y)$ with $l<x<r$ and $a(x)<y<b(x)$. On $[l,r]$ the graphs of $a$ and $b$
lie on their respective supports, each an input segment or a horizontal box edge, and
$a(x)≤b(x)$. At least one of the endpoint gaps is positive: $a(l)<b(l)$ or $a(r)<b(r)$.

Source: derived here as a support-function formulation of the face shape in ETH Zürich,
*Computational Geometry* (autumn 2013), Chapter 10, p. 100. -/
def HasTrapezoidalBounds (S : Finset Seg) (F : Set Pt) : Prop :=
  let supports : Set Seg := (S : Set Seg) ∪ {((0, 0), (1, 0)), ((0, 1), (1, 1))}
  ∃ b ∈ supports, ∃ t ∈ supports, ∃ l r : ℝ, ∃ low high : ℝ → ℝ, l < r ∧
    (∀ x ∈ Icc l r, (x, low x) ∈ seg[b] ∧ (x, high x) ∈ seg[t] ∧ low x ≤ high x) ∧
    (low l < high l ∨ low r < high r) ∧
    F = {p | p.1 ∈ Ioo l r ∧ p.2 ∈ Ioo (low p.1) (high p.1)}

end Cslib.Algorithms.Lean.Geometry.CrossingTrapezoidalMap
