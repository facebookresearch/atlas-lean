/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Support
public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Zipper

/-!
# Groups of retained points

A retained hull point is alone in its group. A center contributes the four corners,
with only two abscissae. Supporting each group therefore implies strict convexity,
without any genericity condition on the heights.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness.Core

open Internal.Geometry Internal.Diameter

variable {n : ℕ} {t : Coeff n} {I : Instance} {M : Model t I} {w : Option (Fin n)}
  (C : Core M w)

/-- The original vertex represented by an index in the core. -/
def vertex (i : Fin C.small.1) := M.idx.symm (C.embed i)

/-- The core indices representing a given macro point. -/
def group (a : Mark n) : Set (Fin C.small.1) := {i | mark (C.vertex i) = a}

/-- Embedding an index agrees with taking the number of its original vertex. -/
@[simp] theorem vertex_idx (i : Fin C.small.1) : M.idx (C.vertex i) = C.embed i := by
  exact M.idx.apply_symm_apply _

/-- All core indices represent retained points. -/
theorem retained (i : Fin C.small.1) : Keep w (C.vertex i) := by
  rw [← C.image,C.vertex_idx]
  exact ⟨i,rfl⟩

/-- Any retained point has an index in the core. -/
theorem index {p : Vertex n} (h : Keep w p) : ∃ i, C.vertex i = p := by
  obtain ⟨i,hi⟩ := (C.image p).mpr h
  exact ⟨i,M.idx.injective ((C.vertex_idx i).trans hi)⟩

/-- The coordinates of a core index are the integer site coordinates cast to reals. -/
theorem position (i : Fin C.small.1) : pts C.small i =
    (((site t (C.vertex i)).1 : ℝ), ((site t (C.vertex i)).2 : ℝ)) := by
  rw [← C.coords,← C.vertex_idx,pts,ConstrainedTriangulation.point,M.at_site]

/-- Only the indicated hull vertex has this hull mark. -/
theorem hull {a : Hull n} {i} (h : i ∈ C.group (.inl a)) : C.vertex i = .inl a := by
  change mark (C.vertex i) = .inl a at h
  cases he : C.vertex i <;> rw [he] at h
  · exact congrArg Sum.inl (Sum.inl.inj h)
  · contradiction

/-- All core vertices with a given lens mark are corners of that lens. -/
theorem four {e : Slot n} {i} (h : i ∈ C.group (.inr e)) : Corner e (C.vertex i) := by
  have hi := C.retained i
  obtain ⟨r,j,hj⟩ := row_of_mark (show mark (C.vertex i) = .inr e from h)
  rw [hj] at hi ⊢
  obtain ⟨s,rfl⟩ := (keep_row w e r j).mp hi
  exact ⟨r,s,rfl⟩

/-- Each retained abscissa is extreme within its own group. -/
theorem extreme (i : Fin C.small.1) : EndX (pts C.small) (C.group (mark (C.vertex i))) i := by
  cases h : mark (C.vertex i) with
  | inl a =>
    left
    intro j hj
    rw [C.position,C.position,C.hull (a := a) (i := i) h,C.hull hj]
  | inr e =>
    have x (j : Fin C.small.1) (r s) (h : C.vertex j = corner e r s) :
        (pts C.small j).1 = ((unit n ^ 6 * (macroPt t (.inr e)).1 + runX (endAt n s) : ℤ) : ℝ) := by
      rw [C.position,h]
      rfl
    obtain ⟨r,s,hi⟩ := C.four (e := e) (i := i) h
    cases s
    · left
      intro j hj
      obtain ⟨r',s',hj⟩ := C.four hj
      rw [x _ _ _ hi,x _ _ _ hj,Int.cast_le,add_le_add_iff_left]
      exact (run_strict n).monotone (Fin.zero_le _)
    · right
      intro j hj
      obtain ⟨r',s',hj⟩ := C.four hj
      rw [x _ _ _ hi,x _ _ _ hj,Int.cast_le,add_le_add_iff_left]
      exact (run_strict n).monotone (Fin.le_last _)

/-- A lifting on the core is strictly convex whenever every macro group admits a
supporting plane touching exactly that group. -/
theorem strict {z : Fin C.small.1 → ℝ} (h : ∀ a, Supported (pts C.small) z (C.group a)) :
    StrictlyConvexHeight (pts C.small) z := by
  exact strict_of_support fun i => ⟨C.group (mark (C.vertex i)),rfl,h _,C.extreme i⟩

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness.Core
