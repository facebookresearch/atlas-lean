/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UpwardPlanarityTesting.Route
public import CSLibExt.Complexity.NPComplete.UpwardPlanarityTesting.GridModel

/-!
# Mesh cells are simple circuits

Trace two paths from the southwest corner to the northeast corner. Their only common
vertices are their endpoints, since intermediate positions determine their own link.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UpwardPlanarityTesting.Grid

open SimpleGraph.UpwardFaces

/-- A horizontal or vertical link bounding the cell with lower left corner `(x,y)`. -/
def Wall (x y : ℕ) (e : Link) : Prop :=
  e = (x, y, false) ∨ e = (x + 1, y, true) ∨ e = (x, y + 1, false) ∨ e = (x, y, true)

/-- Either coordinate can be advanced once to choose a lattice corner. -/
def AtCorner (x y i j : ℕ) := (x = i ∨ x + 1 = i) ∧ (y = j ∨ y + 1 = j)

variable {d : Grid} {x y i j : ℕ} {e : Link}

/-- Each wall of a cell inside the square is a valid link. -/
theorem Wall.valid (h : Wall x y e) (a : x < d.1.length) (b : y < d.1.length) :
    e ∈ links d.1.length := by
  rcases h with rfl | rfl | rfl | rfl <;> rw [mem_links] <;> simp <;> omega

/-- Each lattice point in a nonempty square occurs in the mesh. -/
theorem active_point (a : i ≤ d.1.length) (b : j ≤ d.1.length) (n : 0 < d.1.length) :
    Active d (i, j, 0) := by
  by_cases h : i < d.1.length
  · have l : (i, j, false) ∈ links d.1.length := mem_links.mpr ⟨a, b, h⟩
    exact (active_ends l).1
  · have l : (i - 1, j, false) ∈ links d.1.length := mem_links.mpr ⟨by omega, b,
      show i - 1 < d.1.length by omega⟩
    simpa [tip, show i - 1 + 1 = i by omega] using (active_ends l).2

namespace Placed

variable (P : Placed d)

/-- The index of a lattice point. -/
def pt (x y : ℕ) := P.rank (x, y, 0)

/-- The bare path around a cell, with the bottom and right traversed forward and the
left and top traversed in reverse. -/
def square (x y : ℕ) (a b : Fin P.k) :=
  (P.Step (x, y, false) a b ∨ P.Step (x + 1, y, true) a b) ∨
    (P.Step (x, y, true) b a ∨ P.Step (x, y + 1, false) b a)

/-- Active lattice points retain their distinct coordinates in the placement. -/
theorem points {a b : ℕ} (h : Active d (i, j, 0)) (g : Active d (a, b, 0))
    (eq : P.pt i j = P.pt a b) : i = a ∧ j = b := by
  have t := P.inj h g eq
  exact ⟨(Prod.mk.inj t).1, (Prod.mk.inj (Prod.mk.inj t).2).1⟩

/-- The four routes around any cell inside the square form a simple circuit. -/
theorem circuit (a : x < d.1.length) (b : y < d.1.length) : Circuit P.F (P.square x y) := by
  have bot : (x, y, false) ∈ links d.1.length := Wall.valid (.inl rfl) a b
  have rt : (x + 1, y, true) ∈ links d.1.length := Wall.valid (.inr (.inl rfl)) a b
  have top : (x, y + 1, false) ∈ links d.1.length := Wall.valid (.inr (.inr (.inl rfl))) a b
  have lt : (x, y, true) ∈ links d.1.length := Wall.valid (.inr (.inr (.inr rfl))) a b
  have sw : Active d (x, y, 0) := (active_ends bot).1
  have se : Active d (x + 1, y, 0) := (active_ends rt).1
  have nw : Active d (x, y + 1, 0) := (active_ends top).1
  have ne : Active d (x + 1, y + 1, 0) := (active_ends top).2
  have diag : P.pt x y ≠ P.pt (x + 1) (y + 1) := fun eq => by
    have := P.points sw ne eq
    omega
  have dis {e f : Link} (he : e ∈ links d.1.length) (hf : f ∈ links d.1.length)
      (n : e ≠ f) (i : Fin P.k) (u : P.Mid e i) (v : P.Mid f i) := n (P.mid_owner he hf u v)
  have low := (P.trace bot).append (P.trace rt) diag (P.mid_ne bot ne)
    (P.mid_ne rt (active_ends bot).1) (dis bot rt (by simp))
  have high := (P.trace lt).append (P.trace top) diag (P.mid_ne lt ne)
    (P.mid_ne top (active_ends bot).1) (dis lt top (by simp))
  refine low.close P.sph high ?_ ?_
  · rintro (g | g)
    · rcases (P.trace bot).right g with eq | h
      · have := P.points ne se eq; omega
      · exact P.mid_ne bot ne h
    · rcases (P.trace rt).left g with eq | h
      · have := P.points (i := x) (j := y) sw se eq; omega
      · exact P.mid_ne rt (x := x) (y := y) sw h
  · intro i h k
    change i = P.pt (x + 1) y ∨ _ at h
    change i = P.pt x (y + 1) ∨ _ at k
    rcases h with rfl | h | h
    · rcases k with eq | k | k
      · have := P.points se nw eq; omega
      · exact P.mid_ne lt se k
      · exact P.mid_ne top se k
    · rcases k with rfl | k | k
      · exact P.mid_ne bot nw h
      · exact dis bot lt (by simp) _ h k
      · exact dis bot top (by simp) _ h k
    · rcases k with rfl | k | k
      · exact P.mid_ne rt nw h
      · exact dis rt lt (by simp) _ h k
      · exact dis rt top (by simp) _ h k

/-- The vertices of the cell circuit are its four corners and the intermediate sites
of the four walls. -/
theorem on_square (a : x < d.1.length) (b : y < d.1.length) (z : Fin P.k) :
    (∃ j, P.square x y z j) ↔
      (z = P.pt x y ∨ z = P.pt (x + 1) y ∨ z = P.pt (x + 1) (y + 1) ∨ z = P.pt x (y + 1)) ∨
      ∃ e, Wall x y e ∧ P.Mid e z := by
  have bot : (x, y, false) ∈ links d.1.length := Wall.valid (.inl rfl) a b
  have rt : (x + 1, y, true) ∈ links d.1.length := Wall.valid (.inr (.inl rfl)) a b
  have top : (x, y + 1, false) ∈ links d.1.length := Wall.valid (.inr (.inr (.inl rfl))) a b
  have lt : (x, y, true) ∈ links d.1.length := Wall.valid (.inr (.inr (.inr rfl))) a b
  have aux : (∃ e, Wall x y e ∧ P.Mid e z) ↔ P.Mid (x, y, false) z ∨
      P.Mid (x + 1, y, true) z ∨ P.Mid (x, y + 1, false) z ∨ P.Mid (x, y, true) z := by
    simp only [Wall, or_and_right, exists_or, exists_eq_left]
  rw [aux]
  simp only [square, exists_or, (P.trace bot).src, (P.trace rt).src, (P.trace lt).dst,
    (P.trace top).dst, tail, tip, pt, ite_true, Bool.false_eq_true, ite_false]
  grind

/-- An active lattice point other than the four corners of a cell is off its circuit. -/
theorem outside (a : x < d.1.length) (b : y < d.1.length)
    (act : Active d (i, j, 0)) (miss : ¬AtCorner x y i j) : ¬∃ z, P.square x y (P.pt i j) z := by
  rw [P.on_square a b]
  rintro (h | ⟨e, wall, mid⟩)
  · apply miss
    rcases h with h | h | h | h <;>
      have t := P.points act (active_point (by omega) (by omega) (by omega)) h <;>
      unfold AtCorner <;> omega
  · exact P.mid_ne (wall.valid a b) act mid

/-- A link not bounding the cell has no intermediate position on its circuit. -/
theorem off_wall (a : x < d.1.length) (b : y < d.1.length)
    (valid : e ∈ links d.1.length) (miss : ¬Wall x y e)
    {z : Fin P.k} (mid : P.Mid e z) : ¬∃ w, P.square x y z w := by
  rw [P.on_square a b]
  rintro (h | ⟨f, wall, m⟩)
  · rcases h with rfl | rfl | rfl | rfl <;>
      exact P.mid_ne valid (active_point (by omega) (by omega) (by omega)) mid
  · exact miss ((P.mid_owner valid (wall.valid a b) mid m).symm ▸ wall)

end Placed

end MetaMathlibExt.Complexity.NPComplete.UpwardPlanarityTesting.Grid
