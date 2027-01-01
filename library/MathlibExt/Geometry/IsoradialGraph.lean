/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import MathlibExt.Combinatorics.SimpleGraph.Planarity
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Geometry.Euclidean.PerpBisector
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Isoradial graphs and the rhombic lattice

An isoradial drawing places vertices at distinct points of `ℂ`. Each straight edge contains
only its endpoints among the vertices, and distinct edges meet only at shared endpoints.
Every compact set meets finitely many vertices and edges. For every dual face, its boundary
vertices have distance `δ` from a point inside the face, with the same `δ > 0` throughout;
the face is the interior of their convex hull. Joining each such point to the corresponding
boundary vertices gives the diamond graph, with all these new edges of length `δ`.

## Main definitions

* `MathlibExt.Geometry.IsoradialGraph.IsPlaneStraightGraph G z`: the injective, locally finite
  drawing in `ℂ` with the two segment conditions above.
* `MathlibExt.Geometry.IsoradialGraph.faces G z`: the faces, the connected components of the
  complement of the drawing; `dualFaces G z` are the faces that are vertices of the dual graph.
* `MathlibExt.Geometry.IsoradialGraph.IsInscribedAt z δ c F`: the face `F` is inscribed in the
  circle of radius `δ` about `c`, with `c` strictly inside `F`; it is a polygon when the vertex set
  is locally finite.
* `MathlibExt.Geometry.IsoradialGraph.IsIsoradial δ G z`: the drawing is `δ`-isoradial.
* `MathlibExt.Geometry.IsoradialGraph.faceCenter z δ F`: the circumcenter of a face, where the dual
  vertex sits.
* `MathlibExt.Geometry.IsoradialGraph.diamondGraph G z`: the rhombic lattice, with
  `diamondPoint δ G z` the placement of its vertices in the plane.
* `MathlibExt.Geometry.IsoradialGraph.halfAngle`, `HasRhombus`, `HasBoundedAngles`: the half-angle
  of an edge's rhombus, and the bounded-angles condition.

## Main results

* `MathlibExt.Geometry.IsoradialGraph.IsPlaneStraightGraph.isPlanar`: a plane straight graph is
  straight-line planar in the sense of `SimpleGraph.IsPlanar`.
* `MathlibExt.Geometry.IsoradialGraph.IsInscribedAt.unique`: at a fixed radius `δ` the center
  of a face, if it exists, is unique.
* `MathlibExt.Geometry.IsoradialGraph.IsIsoradial.dist_diamondPoint`: adjacent vertices of the
  diamond graph are at distance `δ`.
* `MathlibExt.Geometry.IsoradialGraph.IsIsoradial.rhombus`: an edge with a face on each side is
  the diagonal of a rhombus of side `δ` whose other diagonal joins the two circumcenters; the
  diagonals are orthogonal with the same midpoint, of lengths `2 δ cos θ` and `2 δ sin θ` for the
  half-angle `θ ∈ (0, π / 2)`.
* `MathlibExt.Geometry.IsoradialGraph.HasBoundedAngles.diagonals_ge`: under the bounded-angles
  condition both diagonals have length at least `2 δ sin η > 0`.

## Conventions

* A graph is a simple graph `G` on a type `V`, drawn by an injective `z : V → ℂ`. Two distinct
  edges meet only at a common endpoint, no vertex lies on an edge it does not end, and the drawing
  is locally finite: a compact set holds finitely many vertices and meets finitely many edges. So
  the vertices are discrete and have finite degree, as the sums over neighbours of the source
  require.
* A face is a connected component of the complement of the drawing. It is a dual vertex when it
  is bounded, or when the graph is infinite; restricting a finite graph to its bounded faces is the
  convention here, as its unbounded face cannot be inscribed.
* The boundary vertices of each dual face must all be at distance `δ` from its center.
  The source uses an extra hypothesis on the position of the centers to draw the dual graph.
  Here we include that hypothesis in the definition: each center belongs to its open face.
  We also require the face to be the interior of the convex hull of the boundary vertices.
  This gives the nonempty interior used in `IsInscribedAt.unique`.
* For a bounded face the convex-hull clause follows from the other two (not formalised here). The
  drawing is locally finite with straight edges, so the boundary of the face consists of whole
  edges and of vertices. The edges are chords of the circle, and the face lies in the convex hull
  of its boundary vertices. A chord cuts the disc in two, and the connected face stays on one side
  of it. So does the hull, which therefore has the chord on its boundary. The vertices lie on the
  circle, so they are not interior to the hull either. Hence no boundary point of the face is
  interior to the hull, and the face is the whole interior.
* That the rhombi form a tiling of the domain, and the example of the square grid, are not stated
  here.

## References

* [D. Chelkak and S. Smirnov, *Discrete complex analysis on isoradial graphs* (§1.2 and
  §2.1)][chelkak2011discrete]. Version 2 of 10 May 2011 is the version read.
-/

@[expose] public section

open Metric Set

namespace MathlibExt.Geometry.IsoradialGraph

variable {V : Type*}

/-- **The straight edge of a pair of vertices.** For a drawing `z` of the vertices in `ℂ`, the
closed segment between the points of the two ends of the unordered pair `e`.

Source: [D. Chelkak and S. Smirnov, *Discrete complex analysis on isoradial graphs* (§2.1,
p. 5)][chelkak2011discrete] draws the edges as straight intervals of `ℂ`; the closed segment, with
its two ends, is the convention here. -/
noncomputable def edgeSegment (z : V → ℂ) (e : Sym2 V) : Set ℂ :=
  Sym2.lift ⟨fun a b => segment ℝ (z a) (z b), fun a b => segment_symm ℝ (z a) (z b)⟩ e

-- The segment of the edge `s(a, b)` is the segment between the points of `a` and `b`.
@[simp] theorem edgeSegment_mk (z : V → ℂ) (a b : V) :
    edgeSegment z s(a, b) = segment ℝ (z a) (z b) := rfl

/-- **A locally finite planar graph embedded in `ℂ` with straight edges.** The map `z` draws the
vertices of the simple graph `G` at distinct points; two distinct edges meet only at an endpoint
they share; no vertex lies on an edge it is not an end of; and the drawing is locally finite: every
compact set contains only finitely many vertices and meets only finitely many edges. The vertices
are then discrete and have finite degree.

Source: [D. Chelkak and S. Smirnov, *Discrete complex analysis on isoradial graphs* (§1.2, p. 2 and
§2.1, p. 5)][chelkak2011discrete] speak of a planar graph embedded in `ℂ`, with its edges drawn as
straight intervals, and sum over the finite lists of neighbours of a vertex ((1.1), p. 3;
Definition 2.1, p. 7). The four clauses are the precise reading of that here. -/
def IsPlaneStraightGraph (G : SimpleGraph V) (z : V → ℂ) : Prop :=
  Function.Injective z ∧
  (∀ e ∈ G.edgeSet, ∀ e' ∈ G.edgeSet, e ≠ e' →
    ∀ p ∈ edgeSegment z e ∩ edgeSegment z e', ∃ w ∈ e, w ∈ e' ∧ z w = p) ∧
  (∀ e ∈ G.edgeSet, ∀ w, w ∉ e → z w ∉ edgeSegment z e) ∧
  ∀ K : Set ℂ, IsCompact K → {v | z v ∈ K}.Finite ∧
    {e | e ∈ G.edgeSet ∧ (edgeSegment z e ∩ K).Nonempty}.Finite

private theorem mem_segment_iff_coords {p q w : ℂ} :
    w ∈ segment ℝ p q ↔ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      w.re = p.re + t * (q.re - p.re) ∧ w.im = p.im + t * (q.im - p.im) := by
  rw [segment_eq_image']
  constructor
  · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
    exact ⟨t, h0, h1, by simp, by simp⟩
  · rintro ⟨t, h0, h1, hr, hi⟩
    exact ⟨t, ⟨h0, h1⟩, Complex.ext (by simpa using hr.symm) (by simpa using hi.symm)⟩

private theorem mem_segment_iff_segment {p q : ℂ} {x : ℝ × ℝ} :
    x ∈ SimpleGraph.Segment (p.re, p.im) (q.re, q.im) ↔ (⟨x.1, x.2⟩ : ℂ) ∈ segment ℝ p q := by
  rw [mem_segment_iff_coords]
  rfl

/-- **A plane straight graph is straight-line planar.** If `z` draws `G` in `ℂ` as in
`IsPlaneStraightGraph`, then `G` is straight-line planar in the sense of `SimpleGraph.IsPlanar`,
by the drawing `v ↦ ((z v).re, (z v).im)`.

Source: derived here. -/
theorem IsPlaneStraightGraph.isPlanar {G : SimpleGraph V} {z : V → ℂ}
    (h : IsPlaneStraightGraph G z) : G.IsPlanar := by
  right
  refine ⟨fun v => ((z v).re, (z v).im), ?_, ?_, ?_⟩
  · intro a b hab
    apply h.1
    exact Complex.ext (congrArg Prod.fst hab) (congrArg Prod.snd hab)
  · intro v w hvw hf
    apply hvw.ne
    apply h.1
    exact Complex.ext (congrArg Prod.fst hf) (congrArg Prod.snd hf)
  · intro v w x y hvw hxy hne p ⟨hp1, hp2⟩
    have hne' : s(v, w) ≠ s(x, y) := by
      intro heq
      apply hne
      ext u
      have := congrArg (fun e : Sym2 V => u ∈ e) heq
      simpa [Sym2.mem_iff] using this
    have h1 : (⟨p.1, p.2⟩ : ℂ) ∈ edgeSegment z s(v, w) := by
      rw [edgeSegment_mk]; exact mem_segment_iff_segment.mp hp1
    have h2 : (⟨p.1, p.2⟩ : ℂ) ∈ edgeSegment z s(x, y) := by
      rw [edgeSegment_mk]; exact mem_segment_iff_segment.mp hp2
    obtain ⟨u, hu1, hu2, hzu⟩ := h.2.1 s(v, w) hvw s(x, y) hxy hne' ⟨p.1, p.2⟩ ⟨h1, h2⟩
    have hpu : p = ((z u).re, (z u).im) := by rw [hzu]
    have hu1' : u = v ∨ u = w := by simpa [Sym2.mem_iff] using hu1
    have hu2' : u = x ∨ u = y := by simpa [Sym2.mem_iff] using hu2
    refine ⟨?_, ?_⟩
    · rcases hu1' with rfl | rfl
      · exact Or.inl hpu
      · exact Or.inr hpu
    · rcases hu2' with rfl | rfl
      · exact Or.inl hpu
      · exact Or.inr hpu

/-- **The drawing of a graph.** The union of the points of the vertices and the segments of the
edges. Its complement is the set of points that lie in a face.

Source: derived here, as the point set of the embedded graph. -/
noncomputable def drawing (G : SimpleGraph V) (z : V → ℂ) : Set ℂ :=
  range z ∪ ⋃ e ∈ G.edgeSet, edgeSegment z e

/-- **The faces of a drawing.** The connected components of the complement of the drawing of `G`
by `z`.

Source: [D. Chelkak and S. Smirnov, *Discrete complex analysis on isoradial graphs* (§2.1,
p. 5)][chelkak2011discrete] call the faces of an infinite isoradial graph embedded in `ℂ` open
polygons in `ℂ`. -/
noncomputable def faces (G : SimpleGraph V) (z : V → ℂ) : Set (Set ℂ) :=
  {F | ∃ x ∈ (drawing G z)ᶜ, F = connectedComponentIn (drawing G z)ᶜ x}

/-- **The faces that are vertices of the dual graph.** Every bounded face, and every face when
the graph is infinite: a finite graph has an unbounded face that is not a dual vertex.

Source: [D. Chelkak and S. Smirnov, *Discrete complex analysis on isoradial graphs* (§1.2,
p. 2)][chelkak2011discrete] ask each face of an isoradial graph to be inscribed; the restriction
to the bounded faces of a finite graph is the convention here. -/
noncomputable def dualFaces (G : SimpleGraph V) (z : V → ℂ) : Set (Set ℂ) :=
  {F ∈ faces G z | Bornology.IsBounded F ∨ Infinite V}

/-- **The corners of a face.** The points of the vertices of the graph that lie on the boundary
of the face `F`.

Source: derived here, as the vertices of the polygon `F`. -/
noncomputable def faceCorners (z : V → ℂ) (F : Set ℂ) : Set ℂ := range z ∩ frontier F

/-- **A face inscribed in a circle.** The face `F` is inscribed in the circle of radius `δ` about
`c` when `c` lies strictly inside `F`, every vertex on the boundary of `F` lies on the circle, and
`F` is the interior of the convex hull of these vertices. When the vertex set is locally finite, `F`
is therefore a convex polygon whose corners are on the circle. Without local finiteness it need not
be a polygon: if `z` is the inclusion of the unit circle, the three clauses hold for the open unit
disc `F`, with `c = 0` and `δ = 1`.

Source: [D. Chelkak and S. Smirnov, *Discrete complex analysis on isoradial graphs* (§1.2,
p. 2)][chelkak2011discrete] use equal distances from a center to the boundary vertices.
For the dual drawing they also require the center to lie in the face. Here we impose this
interior condition in the definition itself and add the convex-hull condition. -/
def IsInscribedAt (z : V → ℂ) (δ : ℝ) (c : ℂ) (F : Set ℂ) : Prop :=
  c ∈ F ∧ faceCorners z F ⊆ sphere c δ ∧ F = interior (convexHull ℝ (faceCorners z F))

/-- **A `δ`-isoradial embedding.** The map `z` is injective. No vertex lies on the segment
of an edge it does not end, and two distinct edge segments can intersect only at an endpoint
they share. Every compact subset of `ℂ` contains finitely many vertices and intersects only
finitely many edges. Fix `δ > 0`. Each face in `dualFaces G z` must contain a point at distance
`δ` from all its boundary vertices and must equal the interior of their convex hull.

Source: [D. Chelkak and S. Smirnov, *Discrete complex analysis on isoradial graphs* (§1.2,
p. 2)][chelkak2011discrete] use one positive `δ` for all the relevant faces. We include
their additional condition on the location of the centers in `IsInscribedAt`. -/
def IsIsoradial (δ : ℝ) (G : SimpleGraph V) (z : V → ℂ) : Prop :=
  0 < δ ∧ IsPlaneStraightGraph G z ∧ ∀ F ∈ dualFaces G z, ∃ c, IsInscribedAt z δ c F

/-- **The circumcenter of a face.** The point about which the face `F` is inscribed in a circle of
radius `δ`, which is unique when there is one (`IsInscribedAt.unique`), and an arbitrary point
otherwise. This is where the dual vertex of `F` is placed.

Source: [D. Chelkak and S. Smirnov, *Discrete complex analysis on isoradial graphs* (§1.2,
p. 2)][chelkak2011discrete] take the circle centers as the vertices of the dual graph. -/
noncomputable def faceCenter (z : V → ℂ) (δ : ℝ) (F : Set ℂ) : ℂ :=
  Classical.epsilon fun c => IsInscribedAt z δ c F

/-- **Uniqueness of the face center for a fixed radius `δ`.** Two distinct candidate centers
would both be at distance `δ` from each corner. All corners would then lie on the perpendicular
bisector of the two centers. Their convex hull would have empty interior, whereas its interior
is the face and contains a center.

Source: derived here. [D. Chelkak and S. Smirnov, *Discrete complex analysis on isoradial graphs*
(§1.2, p. 2)][chelkak2011discrete] speak of the circle centers. -/
theorem IsInscribedAt.unique {z : V → ℂ} {δ : ℝ} {c c' : ℂ} {F : Set ℂ}
    (h : IsInscribedAt z δ c F) (h' : IsInscribedAt z δ c' F) : c = c' := by
  by_contra hne
  obtain ⟨hcF, hS, hF⟩ := h
  obtain ⟨-, hS', -⟩ := h'
  have hsub : convexHull ℝ (faceCorners z F) ⊆ (AffineSubspace.perpBisector c c' : Set ℂ) := by
    refine convexHull_min ?_ (AffineSubspace.perpBisector c c').convex
    intro p hp
    rw [SetLike.mem_coe, AffineSubspace.mem_perpBisector_iff_dist_eq]
    have h1 := hS hp
    have h2 := hS' hp
    rw [mem_sphere] at h1 h2
    rw [h1, h2]
  have hint : (interior (AffineSubspace.perpBisector c c' : Set ℂ)).Nonempty :=
    ⟨c, interior_mono hsub (hF ▸ hcF)⟩
  rw [(AffineSubspace.perpBisector c c').convex.interior_nonempty_iff_affineSpan_eq_top,
    AffineSubspace.affineSpan_coe, AffineSubspace.perpBisector_eq_top] at hint
  exact hne hint

-- An inscribed face is inscribed about its circumcenter.
theorem faceCenter_isInscribedAt {z : V → ℂ} {δ : ℝ} {F : Set ℂ}
    (h : ∃ c, IsInscribedAt z δ c F) : IsInscribedAt z δ (faceCenter z δ F) F :=
  Classical.epsilon_spec h

-- The circumcenter of a face inscribed about `c` is `c`.
theorem IsInscribedAt.faceCenter_eq {z : V → ℂ} {δ : ℝ} {c : ℂ} {F : Set ℂ}
    (h : IsInscribedAt z δ c F) : faceCenter z δ F = c :=
  (faceCenter_isInscribedAt ⟨c, h⟩).unique h

section Diamond

variable {δ : ℝ} {G : SimpleGraph V} {z : V → ℂ}

theorem IsIsoradial.isInscribedAt_faceCenter (h : IsIsoradial δ G z) {F : Set ℂ}
    (hF : F ∈ dualFaces G z) : IsInscribedAt z δ (faceCenter z δ F) F :=
  faceCenter_isInscribedAt (h.2.2 F hF)

-- The circumcenter of a dual face lies in the face.
theorem IsIsoradial.faceCenter_mem (h : IsIsoradial δ G z) {F : Set ℂ} (hF : F ∈ dualFaces G z) :
    faceCenter z δ F ∈ F :=
  (h.isInscribedAt_faceCenter hF).1

-- A vertex on the boundary of a dual face is at distance `δ` from its circumcenter.
theorem IsIsoradial.dist_faceCenter (h : IsIsoradial δ G z) {F : Set ℂ} (hF : F ∈ dualFaces G z)
    {v : V} (hv : z v ∈ frontier F) : dist (z v) (faceCenter z δ F) = δ :=
  mem_sphere.mp ((h.isInscribedAt_faceCenter hF).2.1 ⟨mem_range_self v, hv⟩)

-- Two faces with a common point are equal.
theorem eq_of_mem_faces_of_mem {F₁ F₂ : Set ℂ} (h₁ : F₁ ∈ faces G z) (h₂ : F₂ ∈ faces G z)
    {p : ℂ} (hp₁ : p ∈ F₁) (hp₂ : p ∈ F₂) : F₁ = F₂ := by
  obtain ⟨x₁, -, rfl⟩ := h₁
  obtain ⟨x₂, -, rfl⟩ := h₂
  rw [connectedComponentIn_eq hp₁, connectedComponentIn_eq hp₂]

/-- **The diamond graph, or rhombic lattice, `♦(G)`.** The bipartite graph on the vertices of `G`
together with the dual faces (`dualFaces`), in which a vertex is adjacent to a face when its point
lies on the boundary of the face.

Source: [D. Chelkak and S. Smirnov, *Discrete complex analysis on isoradial graphs* (§1.2,
p. 2)][chelkak2011discrete]: the bipartite graph with the vertex set `Γ ∪ Γ*`. -/
noncomputable def diamondGraph (G : SimpleGraph V) (z : V → ℂ) :
    SimpleGraph (V ⊕ ↥(dualFaces G z)) :=
  SimpleGraph.fromRel fun p q =>
    ∃ (v : V) (F : ↥(dualFaces G z)), p = Sum.inl v ∧ q = Sum.inr F ∧ z v ∈ frontier (F : Set ℂ)

/-- **The placement of the diamond graph by `z` and `faceCenter`.** A vertex of `G` sits at its
point, and a face at `faceCenter`, its circumcenter when it is inscribed in a circle and an
arbitrary point otherwise. This is an embedding for isoradial drawings; an arbitrary `z` may give
two vertices the same point.

Source: [D. Chelkak and S. Smirnov, *Discrete complex analysis on isoradial graphs* (§1.2,
p. 2)][chelkak2011discrete] embed the dual graph by taking the circle centers as its vertices. -/
noncomputable def diamondPoint (δ : ℝ) (G : SimpleGraph V) (z : V → ℂ) :
    V ⊕ ↥(dualFaces G z) → ℂ :=
  Sum.elim z fun F => faceCenter z δ F

-- The diamond graph is bipartite: the vertices of `G` on one side, the faces on the other.
theorem diamondGraph_colorable (G : SimpleGraph V) (z : V → ℂ) :
    (diamondGraph G z).Colorable 2 := by
  refine ⟨SimpleGraph.Coloring.mk (Sum.elim (fun _ => (0 : Fin 2)) fun _ => 1) ?_⟩
  intro p q hpq
  rw [diamondGraph, SimpleGraph.fromRel_adj] at hpq
  rcases hpq with ⟨-, ⟨v, F, rfl, rfl, -⟩ | ⟨v, F, rfl, rfl, -⟩⟩ <;> simp

/-- **Adjacent vertices of the diamond graph are at distance `δ`.** In a `δ`-isoradial embedding,
the point of a vertex and the circumcenter of a dual face on whose boundary it lies are `δ` apart:
the sides of the rhombi of the diamond graph have length `δ`.

Source: [D. Chelkak and S. Smirnov, *Discrete complex analysis on isoradial graphs* (§1.2,
p. 2)][chelkak2011discrete] identify the diamond edge length with the face radius. -/
theorem IsIsoradial.dist_diamondPoint (h : IsIsoradial δ G z) {v : V} {F : ↥(dualFaces G z)}
    (hv : z v ∈ frontier (F : Set ℂ)) :
    dist (diamondPoint δ G z (Sum.inl v)) (diamondPoint δ G z (Sum.inr F)) = δ :=
  h.dist_faceCenter F.2 hv

end Diamond

/-- **The half-angle of a rhombus.** For the diagonal from `p` to `q` of a rhombus of side `δ`, the
angle at `p` and `q` between the diagonal and a side, defined as `arccos (‖q - p‖ / (2 δ))`, so that
`‖q - p‖ = 2 δ cos θ` (`IsIsoradial.rhombus`). With Mathlib's conventions it is `0` when
`‖q - p‖ ≥ 2 δ > 0` and `π / 2` when `δ = 0`, values that no rhombus of an isoradial graph has;
there it lies in `(0, π / 2)`.

Source: [D. Chelkak and S. Smirnov, *Discrete complex analysis on isoradial graphs* (§1.2,
p. 2)][chelkak2011discrete] work with the half-angles of the rhombi; the formula for the angle is
derived here. -/
noncomputable def halfAngle (δ : ℝ) (p q : ℂ) : ℝ := Real.arccos (‖q - p‖ / (2 * δ))

-- The half-angle of a rhombus does not depend on the orientation of its diagonal.
theorem halfAngle_comm (δ : ℝ) (p q : ℂ) : halfAngle δ p q = halfAngle δ q p := by
  rw [halfAngle, halfAngle, norm_sub_rev]

-- The squared distance in `ℂ` in coordinates.
private theorem dist_sq_eq (p q : ℂ) : dist p q ^ 2 = (p.re - q.re) ^ 2 + (p.im - q.im) ^ 2 := by
  rw [Complex.dist_eq_re_im, Real.sq_sqrt (by positivity)]

-- Two distinct points at the same distance from two distinct points `a` and `b` form a rhombus
-- with them, in coordinates.
private theorem rhombus_real {a1 a2 b1 b2 p1 p2 q1 q2 δ : ℝ}
    (hab : (a1, a2) ≠ (b1, b2)) (hpq : (p1, p2) ≠ (q1, q2))
    (E1 : (p1 - a1) ^ 2 + (p2 - a2) ^ 2 = δ ^ 2) (E2 : (p1 - b1) ^ 2 + (p2 - b2) ^ 2 = δ ^ 2)
    (E3 : (q1 - a1) ^ 2 + (q2 - a2) ^ 2 = δ ^ 2) (E4 : (q1 - b1) ^ 2 + (q2 - b2) ^ 2 = δ ^ 2) :
    p1 + q1 = a1 + b1 ∧ p2 + q2 = a2 + b2 ∧
      (b1 - a1) * (q1 - p1) + (b2 - a2) * (q2 - p2) = 0 ∧
      (b1 - a1) ^ 2 + (b2 - a2) ^ 2 + ((q1 - p1) ^ 2 + (q2 - p2) ^ 2) = 4 * δ ^ 2 := by
  have hw : 0 < (b1 - a1) ^ 2 + (b2 - a2) ^ 2 := by
    by_contra h
    apply hab
    have h1 : b1 - a1 = 0 := by nlinarith [sq_nonneg (b1 - a1), sq_nonneg (b2 - a2)]
    have h2 : b2 - a2 = 0 := by nlinarith [sq_nonneg (b1 - a1), sq_nonneg (b2 - a2)]
    rw [Prod.mk.injEq]
    constructor <;> linarith
  have hu : 0 < (q1 - p1) ^ 2 + (q2 - p2) ^ 2 := by
    by_contra h
    apply hpq
    have h1 : q1 - p1 = 0 := by nlinarith [sq_nonneg (q1 - p1), sq_nonneg (q2 - p2)]
    have h2 : q2 - p2 = 0 := by nlinarith [sq_nonneg (q1 - p1), sq_nonneg (q2 - p2)]
    rw [Prod.mk.injEq]
    constructor <;> linarith
  -- the points p and q lie on the perpendicular bisector of ab
  have Lp : (p1 - (a1 + b1) / 2) * (b1 - a1) + (p2 - (a2 + b2) / 2) * (b2 - a2) = 0 := by
    linear_combination (E1 - E2) / 2
  have Lq : (q1 - (a1 + b1) / 2) * (b1 - a1) + (q2 - (a2 + b2) / 2) * (b2 - a2) = 0 := by
    linear_combination (E3 - E4) / 2
  have horth : (b1 - a1) * (q1 - p1) + (b2 - a2) * (q2 - p2) = 0 := by
    linear_combination Lq - Lp
  -- a and b lie on the perpendicular bisector of pq
  have La : (q1 - p1) * ((p1 + q1) / 2 - a1) + (q2 - p2) * ((p2 + q2) / 2 - a2) = 0 := by
    linear_combination (E3 - E1) / 2
  have Lb : (q1 - p1) * ((p1 + q1) / 2 - b1) + (q2 - p2) * ((p2 + q2) / 2 - b2) = 0 := by
    linear_combination (E4 - E2) / 2
  -- v = (p + q) / 2 - (a + b) / 2 is orthogonal to both w = b - a and u = q - p
  set v1 := (p1 + q1) / 2 - (a1 + b1) / 2 with hv1
  set v2 := (p2 + q2) / 2 - (a2 + b2) / 2 with hv2
  have hvw : v1 * (b1 - a1) + v2 * (b2 - a2) = 0 := by
    rw [hv1, hv2]; linear_combination (Lp + Lq) / 2
  have hvu : v1 * (q1 - p1) + v2 * (q2 - p2) = 0 := by
    rw [hv1, hv2]; linear_combination (La + Lb) / 2
  -- the determinant of (w, u) is nonzero since w ⟂ u
  have hD : ((b1 - a1) * (q2 - p2) - (b2 - a2) * (q1 - p1)) ^ 2 =
      ((b1 - a1) ^ 2 + (b2 - a2) ^ 2) * ((q1 - p1) ^ 2 + (q2 - p2) ^ 2) := by
    have hL : ((b1 - a1) * (q2 - p2) - (b2 - a2) * (q1 - p1)) ^ 2 +
        ((b1 - a1) * (q1 - p1) + (b2 - a2) * (q2 - p2)) ^ 2 =
        ((b1 - a1) ^ 2 + (b2 - a2) ^ 2) * ((q1 - p1) ^ 2 + (q2 - p2) ^ 2) := by ring
    rw [horth] at hL
    linarith
  have hDne : (b1 - a1) * (q2 - p2) - (b2 - a2) * (q1 - p1) ≠ 0 := by
    intro h0
    rw [h0] at hD
    have := mul_pos hw hu
    linarith
  have hv1z : v1 = 0 := by
    have : v1 * ((b1 - a1) * (q2 - p2) - (b2 - a2) * (q1 - p1)) = 0 := by
      linear_combination (q2 - p2) * hvw - (b2 - a2) * hvu
    exact (mul_eq_zero.mp this).resolve_right hDne
  have hv2z : v2 = 0 := by
    have : v2 * ((b1 - a1) * (q2 - p2) - (b2 - a2) * (q1 - p1)) = 0 := by
      linear_combination (b1 - a1) * hvu - (q1 - p1) * hvw
    exact (mul_eq_zero.mp this).resolve_right hDne
  refine ⟨by rw [hv1] at hv1z; linarith, by rw [hv2] at hv2z; linarith, horth, ?_⟩
  -- the norms
  have hq1 : q1 = a1 + b1 - p1 := by rw [hv1] at hv1z; linarith
  have hq2 : q2 = a2 + b2 - p2 := by rw [hv2] at hv2z; linarith
  subst hq1 hq2
  linear_combination 4 * E1 - 4 * Lp

-- The same in `ℂ`.
private theorem rhombus_complex {a b c₁ c₂ : ℂ} {δ : ℝ} (hab : a ≠ b) (hc : c₁ ≠ c₂)
    (h₁a : dist a c₁ = δ) (h₁b : dist b c₁ = δ) (h₂a : dist a c₂ = δ) (h₂b : dist b c₂ = δ) :
    c₁ + c₂ = a + b ∧ inner ℝ (b - a) (c₂ - c₁) = 0 ∧
      ‖b - a‖ ^ 2 + ‖c₂ - c₁‖ ^ 2 = 4 * δ ^ 2 := by
  have hab' : (a.re, a.im) ≠ (b.re, b.im) := fun h =>
    hab (Complex.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
  have hc' : (c₁.re, c₁.im) ≠ (c₂.re, c₂.im) := fun h =>
    hc (Complex.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
  have E1 := dist_sq_eq a c₁
  have E2 := dist_sq_eq b c₁
  have E3 := dist_sq_eq a c₂
  have E4 := dist_sq_eq b c₂
  rw [h₁a] at E1
  rw [h₁b] at E2
  rw [h₂a] at E3
  rw [h₂b] at E4
  obtain ⟨r1, r2, r3, r4⟩ := rhombus_real hab' hc'
    (by nlinarith [E1]) (by nlinarith [E2]) (by nlinarith [E3]) (by nlinarith [E4])
  refine ⟨Complex.ext (by simpa using r1) (by simpa using r2), ?_, ?_⟩
  · simp only [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_re,
      Complex.sub_im]
    linarith
  · simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    linarith

section Rhombus

variable {δ : ℝ} {G : SimpleGraph V} {z : V → ℂ}

-- The circumcenters of two different dual faces are different.
theorem faceCenter_ne (h : IsIsoradial δ G z) {F₁ F₂ : Set ℂ} (h₁ : F₁ ∈ dualFaces G z)
    (h₂ : F₂ ∈ dualFaces G z) (hne : F₁ ≠ F₂) : faceCenter z δ F₁ ≠ faceCenter z δ F₂ := fun hc =>
  hne (eq_of_mem_faces_of_mem h₁.1 h₂.1 (h.faceCenter_mem h₁) (hc ▸ h.faceCenter_mem h₂))

/-- **An edge with a face on each side is the diagonal of a rhombus.** In a `δ`-isoradial
embedding, let `a` and `b` be adjacent and let two different dual faces `F₁` and `F₂` both have
the whole edge on their boundary. Then `a`, the circumcenter `c₁` of `F₁`, `b` and the circumcenter
`c₂` of `F₂` are the corners of a rhombus of side `δ` (by `IsIsoradial.dist_diamondPoint`): the
diagonals `a b` and `c₁ c₂` have the same midpoint (`c₁ + c₂ = a + b`) and are orthogonal, and
with the half-angle `θ = halfAngle δ a b`, which lies in `(0, π / 2)`,
`‖b - a‖ = 2 δ cos θ` and `‖c₂ - c₁‖ = 2 δ sin θ`.

Source: [D. Chelkak and S. Smirnov, *Discrete complex analysis on isoradial graphs* (§1.2,
p. 2)][chelkak2011discrete] observe that the four steps around a diamond each cover the
same distance `δ` from a boundary vertex to a face center or back. The midpoint, orthogonality
and length calculations for the diagonals are derived here. -/
theorem IsIsoradial.rhombus (h : IsIsoradial δ G z) {a b : V} (hab : G.Adj a b) {F₁ F₂ : Set ℂ}
    (h₁ : F₁ ∈ dualFaces G z) (h₂ : F₂ ∈ dualFaces G z) (hne : F₁ ≠ F₂)
    (e₁ : segment ℝ (z a) (z b) ⊆ frontier F₁) (e₂ : segment ℝ (z a) (z b) ⊆ frontier F₂) :
    faceCenter z δ F₁ + faceCenter z δ F₂ = z a + z b ∧
      inner ℝ (z b - z a) (faceCenter z δ F₂ - faceCenter z δ F₁) = 0 ∧
      ‖z b - z a‖ = 2 * δ * Real.cos (halfAngle δ (z a) (z b)) ∧
      ‖faceCenter z δ F₂ - faceCenter z δ F₁‖ = 2 * δ * Real.sin (halfAngle δ (z a) (z b)) ∧
      halfAngle δ (z a) (z b) ∈ Set.Ioo 0 (Real.pi / 2) := by
  have hδ : 0 < δ := h.1
  have hza : z a ≠ z b := fun he => hab.ne (h.2.1.1 he)
  have hc := faceCenter_ne h h₁ h₂ hne
  have ha₁ := h.dist_faceCenter h₁ (e₁ (left_mem_segment ℝ _ _))
  have hb₁ := h.dist_faceCenter h₁ (e₁ (right_mem_segment ℝ _ _))
  have ha₂ := h.dist_faceCenter h₂ (e₂ (left_mem_segment ℝ _ _))
  have hb₂ := h.dist_faceCenter h₂ (e₂ (right_mem_segment ℝ _ _))
  obtain ⟨hmid, horth, hnorm⟩ := rhombus_complex hza hc ha₁ hb₁ ha₂ hb₂
  set N := ‖z b - z a‖ with hN
  set M := ‖faceCenter z δ F₂ - faceCenter z δ F₁‖ with hM
  have hNpos : 0 < N := norm_pos_iff.mpr (sub_ne_zero.mpr hza.symm)
  have hMpos : 0 < M := norm_pos_iff.mpr (sub_ne_zero.mpr hc.symm)
  have hNlt : N < 2 * δ := by nlinarith
  have hx0 : 0 < N / (2 * δ) := by positivity
  have hx1 : N / (2 * δ) < 1 := by rw [div_lt_one (by positivity)]; exact hNlt
  have hcos : Real.cos (halfAngle δ (z a) (z b)) = N / (2 * δ) :=
    Real.cos_arccos (by linarith) hx1.le
  have hsin : Real.sin (halfAngle δ (z a) (z b)) = M / (2 * δ) := by
    unfold halfAngle
    rw [Real.sin_arccos, ← hN]
    have : 1 - (N / (2 * δ)) ^ 2 = (M / (2 * δ)) ^ 2 := by
      field_simp
      linarith
    rw [this, Real.sqrt_sq (by positivity)]
  refine ⟨hmid, horth, ?_, ?_, ?_, ?_⟩
  · rw [hcos]; field_simp
  · rw [hsin]; field_simp
  · exact Real.arccos_pos.mpr hx1
  · exact Real.arccos_lt_pi_div_two.mpr hx0

end Rhombus

/-- **An edge that has a rhombus.** For an adjacent pair `a`, `b`, the edge between them has a face
of the dual graph on each side: two different dual faces both have the whole segment of the edge on
their boundary. Adjacency is not part of the condition, which can also hold with `a = b` at a corner
that two faces share.

Source: derived here, as the condition for the edge to be a diagonal of a rhombus of the diamond
graph, whose rhombi [D. Chelkak and S. Smirnov, *Discrete complex analysis on isoradial graphs*
(Definition 2.12, p. 11)][chelkak2011discrete] name by their centers. -/
def HasRhombus (G : SimpleGraph V) (z : V → ℂ) (a b : V) : Prop :=
  ∃ F₁ ∈ dualFaces G z, ∃ F₂ ∈ dualFaces G z, F₁ ≠ F₂ ∧
    segment ℝ (z a) (z b) ⊆ frontier F₁ ∧ segment ℝ (z a) (z b) ⊆ frontier F₂

/-- **The bounded-angles condition.** A `δ`-isoradial embedding satisfies the bounded-angles
condition with parameter `η ∈ (0, π / 4]` when the half-angle of the rhombus of every edge that has
one lies in `[η, π / 2 - η]`.

Source: [D. Chelkak and S. Smirnov, *Discrete complex analysis on isoradial graphs* (§1.2,
p. 3)][chelkak2011discrete] assume (♠) that the half-angles of the rhombi are uniformly bounded
away from `0` and `π / 2`, in `[η, π / 2 - η]` for some `η > 0`. -/
def HasBoundedAngles (δ η : ℝ) (G : SimpleGraph V) (z : V → ℂ) : Prop :=
  IsIsoradial δ G z ∧ η ∈ Set.Ioc 0 (Real.pi / 4) ∧
    ∀ a b, G.Adj a b → HasRhombus G z a b →
      halfAngle δ (z a) (z b) ∈ Set.Icc η (Real.pi / 2 - η)

section Bounded

variable {δ η : ℝ} {G : SimpleGraph V} {z : V → ℂ}

/-- **Under bounded angles the diagonals are uniformly non-degenerate.** For the rhombus of an edge
with a face on each side, in an embedding with the bounded-angles condition with parameter `η`,
both diagonals have length at least `2 δ sin η`, which is positive.

Source: derived here. -/
theorem HasBoundedAngles.diagonals_ge (hB : HasBoundedAngles δ η G z) {a b : V} (hab : G.Adj a b)
    {F₁ F₂ : Set ℂ} (h₁ : F₁ ∈ dualFaces G z) (h₂ : F₂ ∈ dualFaces G z) (hne : F₁ ≠ F₂)
    (e₁ : segment ℝ (z a) (z b) ⊆ frontier F₁) (e₂ : segment ℝ (z a) (z b) ⊆ frontier F₂) :
    0 < 2 * δ * Real.sin η ∧ 2 * δ * Real.sin η ≤ ‖z b - z a‖ ∧
      2 * δ * Real.sin η ≤ ‖faceCenter z δ F₂ - faceCenter z δ F₁‖ := by
  obtain ⟨hI, ⟨hη0, hη1⟩, hang⟩ := hB
  obtain ⟨-, -, hcos, hsin, -⟩ := hI.rhombus hab h₁ h₂ hne e₁ e₂
  obtain ⟨hθ1, hθ2⟩ := hang a b hab ⟨F₁, h₁, F₂, h₂, hne, e₁, e₂⟩
  have hsη : 0 < Real.sin η := Real.sin_pos_of_pos_of_lt_pi hη0 (by linarith [Real.pi_pos])
  have hδ : 0 < δ := hI.1
  refine ⟨by positivity, ?_, ?_⟩
  · rw [hcos]
    have : Real.sin η ≤ Real.cos (halfAngle δ (z a) (z b)) := by
      rw [← Real.cos_pi_div_two_sub]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]) hθ2
    nlinarith
  · rw [hsin]
    have : Real.sin η ≤ Real.sin (halfAngle δ (z a) (z b)) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) hθ1
    nlinarith

end Bounded

end MathlibExt.Geometry.IsoradialGraph
