/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.WalkTurns
public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.Mesh

/-!
# Link paths in a lattice drawing of a mesh

Give each link its own interior region and an arc in each direction.
Distinct regions avoid all primary vertices. At an interior vertex
the four incident arcs must start along four distinct rays.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

open StatMech.Onsager StatMech.Onsager.BaseCase
open scoped Fin.CommRing

/-- Four directions cover every ray. -/
def Fan (a b c d : Fin 4) : Prop := ∀ i, i = a ∨ i = b ∨ i = c ∨ i = d

/-- Arcs in both directions on each link of `m`, with opposite internal
turn sums given by `q` and its negative. Each link has its own allowed
interior, disjoint from the primary sites. -/
structure Tracks (m : Mesh) (q : Link → ℤ) where
  /-- Primary vertex coordinates. -/
  p : ℕ × ℕ → ℤ × ℤ
  /-- Allowed interior sites of a link. -/
  region : Link → Set (ℤ × ℤ)
  /-- Departure heading on a positive link. -/
  first : Link → Fin 4
  /-- Arrival heading on a positive link. -/
  last : Link → Fin 4
  /-- Distinct primary sites. -/
  inj : Set.InjOn p m.points
  /-- Primary vertices avoid all link interiors. -/
  clear : ∀ u ∈ m.points, ∀ e ∈ m.links, p u ∉ region e
  /-- Link interiors are pairwise disjoint. -/
  sep : ∀ e ∈ m.links, ∀ d ∈ m.links, e ≠ d → Disjoint (region e) (region d)
  /-- Positive traversal. -/
  pos : ∀ e ∈ m.links, Arc (p e.1) (p (tip e)) (first e) (last e) (q e) (region e)
  /-- Negative traversal. -/
  neg : ∀ e ∈ m.links,
    Arc (p (tip e)) (p e.1) (last e + 2) (first e + 2) (-q e) (region e)

namespace Tracks

variable {m : Mesh} {q : Link → ℤ} (g : Tracks m q) {x y : ℕ}

/-- Adding distinct primary sites to distinct link regions keeps them disjoint. -/
theorem apart {u v : ℕ × ℕ} {e d : Link} (hu : u ∈ m.points) (hv : v ∈ m.points)
    (he : e ∈ m.links) (hd : d ∈ m.links) (hne : u ≠ v) (hed : e ≠ d) :
    Disjoint (insert (g.p u) (g.region e)) (insert (g.p v) (g.region d)) := by
  apply Set.disjoint_left.mpr
  rintro z (rfl | h) (h' | h')
  · exact hne (g.inj hu hv h')
  · exact g.clear _ hu _ hd h'
  · exact g.clear _ hv _ he (h' ▸ h)
  · exact Set.disjoint_left.mp (g.sep _ he _ hd hed) h h'

private theorem neighbor {p r : ℤ × ℤ} {i j : Fin 4} {t : ℤ} {U : Set (ℤ × ℤ)}
    (h : Arc p r i j t U) : p + stepOf i ∈ insert r U := by
  obtain ⟨l, hf, _, _, hl⟩ := h
  rcases l with _ | ⟨⟨a, b, c⟩, l⟩
  · exact .inl (congrArg Prod.fst hf)
  · exact .inr (by rw [show p + stepOf i = a from congrArg Prod.fst hf.1]; exact hl a (by simp))

private theorem distinct {u v : ℕ × ℕ} {e d : Link} {p : ℤ × ℤ}
    {i j k r : Fin 4} {s t : ℤ}
    (h : Arc p (g.p u) i j s (g.region e)) (h' : Arc p (g.p v) k r t (g.region d))
    (hu : u ∈ m.points) (hv : v ∈ m.points) (he : e ∈ m.links) (hd : d ∈ m.links)
    (hne : u ≠ v) (hed : e ≠ d) : i ≠ k := by
  rintro rfl
  exact Set.disjoint_left.mp (g.apart hu hv he hd hne hed) (neighbor h) (neighbor h')

/-- At any strictly interior vertex of the mesh, the departing
east, north, west and south tracks cover all four rays. -/
theorem fan (hx : 0 < x) (hw : x < m.w) (hy : 0 < y) (hh : y < m.h) :
    Fan (g.first (east x y)) (g.first (north x y))
      (g.last (east (x-1) y) + 2) (g.last (north x (y-1)) + 2) := by
  obtain ⟨x, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hx.ne'
  obtain ⟨y, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hy.ne'
  have a := g.pos (east (x+1) (y+1)) (Mesh.mem_east.mpr ⟨hw, hh.le⟩)
  have b := g.pos (north (x+1) (y+1)) (Mesh.mem_north.mpr ⟨hw.le, hh⟩)
  have c := g.neg (east x (y+1)) (Mesh.mem_east.mpr ⟨by omega, hh.le⟩)
  have d := g.neg (north (x+1) y) (Mesh.mem_north.mpr ⟨hw.le, by omega⟩)
  apply (by unfold Fan; decide : ∀ i j k l : Fin 4, i ≠ j → i ≠ k → i ≠ l →
    j ≠ k → j ≠ l → k ≠ l → Fan i j k l)
  · apply g.distinct a b <;> simp [Mesh.points, tip, east, north, Mesh.links] <;> omega
  · apply g.distinct a c <;> simp [Mesh.points, tip, east, Mesh.links] <;> omega
  · apply g.distinct a d <;> simp [Mesh.points, tip, east, north, Mesh.links] <;> omega
  · apply g.distinct b c <;> simp [Mesh.points, tip, east, north, Mesh.links] <;> omega
  · apply g.distinct b d <;> simp [Mesh.points, tip, north, Mesh.links] <;> omega
  · apply g.distinct c d <;> simp [Mesh.points, east, north, Mesh.links] <;> omega

end Tracks

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
