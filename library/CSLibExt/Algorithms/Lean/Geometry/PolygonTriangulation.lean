/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Planning.MotionPlanning.PolygonalWorkspace
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.Finset.Card
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Diagonals and triangulations of a simple polygon

We use the existing closed, filled simple polygon `PolygonalWorkspace.Poly`. A diagonal
or a triangle is indexed by an unordered finite set of its vertices. A family of triangles
must cover the filled region and meet face to face. The triangle sides are exactly the
boundary edges and the chosen diagonals, so the triangulation cannot name an unrelated
maximal family of diagonals. No existence theorem or construction algorithm is assumed.

## References

* J. O'Rourke, *Art Gallery Theorems and Algorithms*, Oxford University Press, 1987,
  Chapter 1, §1.3.1, Theorem 1.2 and its proof.
  <https://www.science.smith.edu/~jorourke/books/ArtGalleryTheorems/Art_Gallery_Chapter_1.pdf>
* D. M. Mount, *CMSC 754: Computational Geometry*, University of Maryland, Spring 2020,
  Lecture 33, p. 194.
  <https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf>
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Geometry.PolygonTriangulation

open Cslib.Planning.MotionPlanning (plane)
open Cslib.Planning.MotionPlanning.PolygonalWorkspace (Poly)
open Set

variable (P : Poly)

/-- The indices of the boundary vertices of a simple polygon. -/
abbrev Vertex := Fin P.vertices.length

/-- The points at the selected indices of the fixed polygon. -/
def vertexSet (s : Finset (Vertex P)) : Set plane := P.vertices.get '' (s : Set (Vertex P))

/-- The closed convex hull of the selected vertices; a pair gives a closed segment. -/
def face (s : Finset (Vertex P)) : Set plane := convexHull ℝ (vertexSet P s)

/-- The closed hull of a pair of indices is the segment between their vertices. -/
theorem face_pair (i j : Vertex P) :
    face P {i, j} = segment ℝ (P.vertices.get i) (P.vertices.get j) := by
  rw [face, vertexSet]
  simp [convexHull_pair]

/-- An unordered pair of distinct boundary vertices is an internal diagonal when the open
segment between its endpoints is contained in the interior of the filled polygon. -/
def IsDiagonal (d : Finset (Vertex P)) : Prop :=
  ∃ i j : Vertex P, i ≠ j ∧ d = {i, j} ∧
    openSegment ℝ (P.vertices.get i) (P.vertices.get j) ⊆ interior P.region

/-- Every diagonal has exactly two vertex indices. -/
theorem IsDiagonal.card_eq_two {d : Finset (Vertex P)} (h : IsDiagonal P d) : d.card = 2 := by
  obtain ⟨i, j, hij, rfl, _⟩ := h
  simp [hij]

/-- Each member is an internal diagonal, and distinct diagonals meet only at common endpoints. -/
def Noncrossing (ds : Finset (Finset (Vertex P))) : Prop :=
  (∀ d ∈ ds, IsDiagonal P d) ∧
    (ds : Set (Finset (Vertex P))).Pairwise fun d e ↦
      face P d ∩ face P e ⊆ vertexSet P (d ∩ e)

/-- A boundary side is a pair of cyclically consecutive vertex indices, without orientation. -/
def IsBoundarySide (s : Finset (Vertex P)) : Prop :=
  ∃ i : Vertex P, s = {i, finRotate P.vertices.length i}

/-- A triangulation by internal diagonals. Its triangles are nondegenerate hulls of three original
vertices, cover the closed polygon, and intersect along exactly their common face (empty if they
have no common vertices). Their sides are precisely the boundary sides and the chosen diagonals.
The diagonal family is noncrossing and maximal under inclusion. That is, no diagonal can be
adjoined while preserving compatibility. -/
structure IsTriangulation (ds ts : Finset (Finset (Vertex P))) : Prop where
  /-- All diagonals are internal and their only intersections are common endpoints. -/
  noncrossing : Noncrossing P ds
  /-- No strictly larger compatible family of diagonals contains this one. -/
  maximal : ∀ es, ds ⊆ es → Noncrossing P es → es = ds
  /-- Each face has three affinely independent original vertices. -/
  triangles : ∀ t ∈ ts, t.card = 3 ∧ AffineIndependent ℝ (fun i : t ↦ P.vertices.get i.val)
  /-- The closed triangular faces have union equal to the whole closed polygon. -/
  cover : (⋃ t ∈ ts, face P t) = P.region
  /-- Distinct triangles meet in the hull of their common vertices. -/
  meet : (ts : Set (Finset (Vertex P))).Pairwise fun t u ↦
    face P t ∩ face P u = face P (t ∩ u)
  /-- Each triangular side is an original boundary side or a chosen diagonal, and conversely. -/
  sides : ∀ s : Finset (Vertex P), s.card = 2 →
    ((∃ t ∈ ts, s ⊆ t) ↔ IsBoundarySide P s ∨ s ∈ ds)

end Cslib.Algorithms.Lean.Geometry.PolygonTriangulation
