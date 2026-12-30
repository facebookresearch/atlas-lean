/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.MeshTracks

/-!
# Color outside a square

A primary vertex away from the four corners can follow a row or a
column to the frame without hitting them. Thus a stable coloring
off a walk confined to the square agrees there with the color at
the origin, provided the square misses the left and bottom sides.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

open StatMech.Onsager StatMech.Onsager.BaseCase

/-- The index vertex `v` is outside the four corners of the square
with lower left corner `(x,y)`. -/
def Away (x y : ℕ) (v : ℕ × ℕ) :=
  v.1 < x ∨ x + 1 < v.1 ∨ v.2 < y ∨ y + 1 < v.2

namespace Tracks

variable {m : Mesh} {q : Link → ℤ} {x y : ℕ} {l : List Foot} {f : ℤ × ℤ → ZMod 2}
  {g : Tracks m q}

/-- Each listed site belongs to a primary vertex or a link region,
where the vertex and both link endpoints are corners of the square. -/
def Confined (g : Tracks m q) (l : List Foot) (x y : ℕ) : Prop :=
  ∀ z ∈ l.map Foot.site, ∃ u ∈ m.points, ¬Away x y u ∧
    ∃ e ∈ m.links, ¬Away x y e.1 ∧ ¬Away x y (tip e) ∧ z ∈ insert (g.p u) (g.region e)

namespace Confined

variable (h : g.Confined l x y) (hf : Stable l f)
include h

private theorem site {v} (hv : v ∈ m.points) (ha : Away x y v) :
    g.p v ∉ l.map Foot.site := by
  intro hz
  obtain ⟨u, hu, ha', e, he, _, _, heq | hr⟩ := h _ hz
  · exact ha' (g.inj hv hu heq ▸ ha)
  · exact g.clear _ hv _ he hr

private theorem region {e} (he : e ∈ m.links) (ha : Away x y e.1 ∨ Away x y (tip e)) :
    ∀ z ∈ g.region e, z ∉ l.map Foot.site := by
  intro z hz hl
  obtain ⟨u, hu, _, d, hd, hb, hc, rfl | hr⟩ := h _ hl
  · exact g.clear _ hu _ he hz
  · have hne : e ≠ d := by rintro rfl; exact ha.elim hb hc
    exact Set.disjoint_left.mp (g.sep _ he _ hd hne) hz hr

include hf

private theorem along {e} (he : e ∈ m.links) (hs : e.1 ∈ m.points) (ht : tip e ∈ m.points)
    (ha : Away x y e.1) (hb : Away x y (tip e)) : f (g.p e.1) = f (g.p (tip e)) := by
  obtain ⟨hn, hc⟩ := (g.pos e he).color hf (h.site ht hb) (h.region he (.inl ha))
  exact (hf _ _ (h.site hs ha) hn).trans hc

private theorem row {a b : ℕ} (hw : a ≤ m.w) (hh : b ≤ m.h) (hy : b < y ∨ y + 1 < b) :
    f (g.p (a,b)) = f (g.p (0,b)) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    have he : east a b ∈ m.links := Mesh.mem_east.mpr ⟨hw, hh⟩
    refine Eq.trans (h.along hf he ?_ ?_ ?_ ?_).symm (ih (by omega))
    all_goals simp [Mesh.points, Away, tip, east]; omega

private theorem col {a b : ℕ} (hw : a ≤ m.w) (hh : b ≤ m.h) (hx : a < x ∨ x + 1 < a) :
    f (g.p (a,b)) = f (g.p (a,0)) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    have he : north a b ∈ m.links := Mesh.mem_north.mpr ⟨hw, hh⟩
    refine Eq.trans (h.along hf he ?_ ?_ ?_ ?_).symm (ih (by omega))
    all_goals simp [Mesh.points, Away, tip, north]; omega

variable (hx : 0 < x) (hy : 0 < y)
include hx hy

/-- For a walk confined to a square missing the left and bottom sides
of the mesh, a stable coloring agrees with the origin's color at
every primary vertex other than the four corners. -/
theorem exterior {v} (hv : v ∈ m.points) (ha : Away x y v) : f (g.p v) = f (g.p (0,0)) := by
  obtain ⟨a,b⟩ := v
  have hv : a ≤ m.w ∧ b ≤ m.h := by simpa [Mesh.points] using hv
  by_cases hc : a < x ∨ x + 1 < a
  · exact (h.col hf hv.1 hv.2 hc).trans (h.row hf hv.1 (Nat.zero_le _) (.inl hy))
  · exact (h.row hf hv.1 hv.2 (by simp [Away] at ha; omega)).trans
      (h.col hf (Nat.zero_le _) hv.2 (.inl hx))

/-- Along a positive link ending away from the square, the first
neighbor avoids the confined walk and has the origin's color for a
stable coloring, if the square misses the left and bottom sides. -/
theorem positive {e} (he : e ∈ m.links) (hv : tip e ∈ m.points) (ha : Away x y (tip e)) :
    let z := g.p e.1 + stepOf (g.first e)
    z ∉ l.map Foot.site ∧ f z = f (g.p (0,0)) := by
  obtain ⟨hn, hc⟩ := (g.pos e he).color hf (h.site hv ha) (h.region he (.inr ha))
  exact ⟨hn, hc.trans (h.exterior hf hx hy hv ha)⟩

/-- Along a reversed link ending away from the square, the first
neighbor avoids the confined walk and has the origin's color for a
stable coloring, if the square misses the left and bottom sides. -/
theorem negative {e} (he : e ∈ m.links) (hv : e.1 ∈ m.points) (ha : Away x y e.1) :
    let z := g.p (tip e) + stepOf (g.last e + 2)
    z ∉ l.map Foot.site ∧ f z = f (g.p (0,0)) := by
  obtain ⟨hn, hc⟩ := (g.neg e he).color hf (h.site hv ha) (h.region he (.inl ha))
  exact ⟨hn, hc.trans (h.exterior hf hx hy hv ha)⟩

end Confined

end Tracks

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
