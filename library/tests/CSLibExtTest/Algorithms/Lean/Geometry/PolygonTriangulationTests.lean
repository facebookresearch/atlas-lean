/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Geometry.PolygonTriangulation

/-! # The segment, compatibility and coverage conditions for polygon triangulations -/

open Cslib.Algorithms.Lean.Geometry.PolygonTriangulation
open Cslib.Planning.MotionPlanning (plane)
open Cslib.Planning.MotionPlanning.PolygonalWorkspace (Poly)
open Set

variable (P : Poly)

-- The order of the two vertices is immaterial. The endpoints are included in the
-- carrier, even though the interior condition is on the open segment only.
example (i j : Vertex P) : face P {i, j} = face P {j, i} ∧
    P.vertices.get i ∈ face P {i, j} ∧ P.vertices.get j ∈ face P {i, j} := by
  rw [face_pair, face_pair, segment_symm ℝ (P.vertices.get j) (P.vertices.get i)]
  exact ⟨rfl, left_mem_segment ℝ _ _, right_mem_segment ℝ _ _⟩

-- The open segment condition suffices: endpoints need not lie in the interior.
example (i j : Vertex P) (hne : i ≠ j)
    (hin : openSegment ℝ (P.vertices.get i) (P.vertices.get j) ⊆ interior P.region) :
    IsDiagonal P {i, j} := by
  exact ⟨i, j, hne, rfl, hin⟩

-- Repeating a vertex cannot turn an empty open chord condition into a diagonal.
example (i : Vertex P) : ¬ IsDiagonal P {i} := by
  intro h
  have hcard := IsDiagonal.card_eq_two P h
  simp at hcard

-- Even if the endpoints are vertices, an open chord containing an exterior
-- point is not a diagonal. This also applies to a chord drawn on the boundary.
example (i j : Vertex P) (x : plane)
    (hx : x ∈ openSegment ℝ (P.vertices.get i) (P.vertices.get j))
    (hout : x ∉ interior P.region) : ¬ IsDiagonal P {i, j} := by
  rintro ⟨a, b, hab, hd, hin⟩
  classical
  have ha : a = i ∨ a = j := by
    have h : a ∈ ({i, j} : Finset (Vertex P)) := hd.symm ▸ Finset.mem_insert_self _ _
    simpa using h
  have hb : b = i ∨ b = j := by
    have h : b ∈ ({i, j} : Finset (Vertex P)) := hd.symm ▸ by simp
    simpa using h
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact hab rfl
  · exact hout (hin hx)
  · rw [openSegment_symm] at hx
    exact hout (hin hx)
  · exact hab rfl

example (d : Finset (Vertex P)) (hd : IsDiagonal P d) : Noncrossing P {d} := by
  refine ⟨?_, ?_⟩
  · intro e he
    rwa [Finset.mem_singleton.mp he]
  · intro a ha b hb hne
    exact (hne ((Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm)).elim

-- Two valid diagonals can cross. A common point not among the vertices they
-- share rules out compatibility, even if the listed diagonals are both internal.
example (d e : Finset (Vertex P)) (hne : d ≠ e) (x : plane)
    (hd : x ∈ face P d) (he : x ∈ face P e) (hx : x ∉ vertexSet P (d ∩ e)) :
    ¬ Noncrossing P {d, e} := by
  intro h
  exact hx (h.2 (by simp) (by simp) hne ⟨hd, he⟩)

-- Distinct internal diagonals are allowed to share an endpoint; compatibility
-- does not require all their points to be disjoint.
example (d e : Finset (Vertex P)) (hd : IsDiagonal P d) (he : IsDiagonal P e)
    (hmeet : face P d ∩ face P e ⊆ vertexSet P (d ∩ e)) : Noncrossing P {d, e} := by
  constructor
  · intro s hs
    have eq : s = d ∨ s = e := by simpa using hs
    rcases eq with rfl | rfl
    · exact hd
    · exact he
  · intro s hs t ht hne
    have es : s = d ∨ s = e := by simpa using hs
    have et : t = d ∨ t = e := by simpa using ht
    rcases es with rfl | rfl <;> rcases et with rfl | rfl
    · exact (hne rfl).elim
    · exact hmeet
    · rw [Set.inter_comm, Finset.inter_comm]
      exact hmeet
    · exact (hne rfl).elim

-- The maximality condition rules out the empty family whenever a valid
-- diagonal exists, regardless of which face data are proposed.
example (t : Finset (Finset (Vertex P))) (d : Finset (Vertex P)) (hd : IsDiagonal P d) :
    ¬ IsTriangulation P ∅ t := by
  intro h
  have one : Noncrossing P {d} := by
    refine ⟨?_, ?_⟩
    · intro e he
      rwa [Finset.mem_singleton.mp he]
    · intro a ha b hb hne
      exact (hne ((Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm)).elim
  have eq := h.maximal {d} (by simp) one
  simp at eq

-- Cover and maximality alone do not ensure that the listed diagonal is used.
example (ds ts : Finset (Finset (Vertex P))) (d : Finset (Vertex P))
    (hd : d ∈ ds) (hcard : d.card = 2) (unused : ∀ t ∈ ts, ¬ d ⊆ t) :
    ¬ IsTriangulation P ds ts := by
  intro h
  obtain ⟨t, ht, hsub⟩ := (h.sides d hcard).mpr (Or.inr hd)
  exact unused t ht hsub

-- A family with an affinely dependent face is not a triangulation, even if the
-- chosen face has three different vertex indices.
example (ds ts : Finset (Finset (Vertex P))) (t : Finset (Vertex P)) (ht : t ∈ ts)
    (hflat : ¬ AffineIndependent ℝ (fun i : t ↦ P.vertices.get i.val)) :
    ¬ IsTriangulation P ds ts := fun h ↦ hflat (h.triangles t ht).2

-- The polygon has an interior point. No choice of diagonals can make an empty
-- list of faces cover its filled region.
example (ds : Finset (Finset (Vertex P))) : ¬ IsTriangulation P ds ∅ := by
  intro h
  obtain ⟨p, hp⟩ := P.interior_nonempty
  have mem : p ∈ P.region := interior_subset hp
  rw [← h.cover] at mem
  simp at mem
