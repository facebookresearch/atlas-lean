/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.Scaling
import Mathlib.Tactic.FinCases

/-!
# Local axes for a link device

Work in a frame whose positive axes can be any two perpendicular
headings. Coordinate intervals give all the lattice sites on a
horizontal or vertical segment of this frame.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

open scoped Fin.CommRing

/-- Move a signed number of units in a compass direction. -/
def slide (p : ℤ × ℤ) (i : Fin 4) (d : ℤ) : ℤ × ℤ :=
  match i with
  | 0 => (p.1 + d, p.2)
  | 1 => (p.1, p.2 + d)
  | 2 => (p.1 - d, p.2)
  | 3 => (p.1, p.2 - d)

variable {x y : ℤ × ℤ} {i j : Fin 4}

/-- After refinement a positive segment reaches its new end by sliding
at least three units in the same direction. -/
theorem Goes.forward (h : Goes x y i) :
    ∃ d : ℤ, 3 ≤ d ∧ RectilinearPlanarity.triple y = slide (RectilinearPlanarity.triple x) i d := by
  fin_cases i <;> simp only [Goes, RectilinearPlanarity.triple, slide, Prod.ext_iff] at h ⊢
  · exact ⟨3 * y.1 - 3 * x.1, by omega, by omega, by omega⟩
  · exact ⟨3 * y.2 - 3 * x.2, by omega, by omega, by omega⟩
  · exact ⟨3 * x.1 - 3 * y.1, by omega, by omega, by omega⟩
  · exact ⟨3 * x.2 - 3 * y.2, by omega, by omega, by omega⟩

/-- Sliding in the opposite direction negates the displacement. -/
theorem slide_flip (p : ℤ × ℤ) (i : Fin 4) (t : ℤ) :
    slide p (i + 2) t = slide p i (-t) := by
  fin_cases i <;> simp [slide, Prod.ext_iff] <;> omega

/-- A translated coordinate system with perpendicular compass axes. -/
structure Axes where
  /-- Image of the origin. -/
  o : ℤ × ℤ
  /-- Positive horizontal heading. -/
  i : Fin 4
  /-- Positive vertical heading. -/
  j : Fin 4
  /-- The headings differ. -/
  ne : i ≠ j
  /-- The headings are not opposite. -/
  perp : i ≠ j + 2

namespace Axes

/-- Image of the local integer coordinates. -/
def point (F : Axes) (a b : ℤ) := slide (slide F.o F.i a) F.j b

variable (F : Axes) {a b c d : ℤ} {z : ℤ × ℤ}

/-- A point has at most one pair of local coordinates. -/
theorem inj (h : F.point a b = F.point c d) : a = c ∧ b = d := by
  rcases F with ⟨o, i, j, hi, hj⟩
  fin_cases i <;> fin_cases j <;>
    first | exact (hi rfl).elim | exact (hj rfl).elim |
      simp [point, slide, Prod.ext_iff] at h; omega

/-- Read coordinates using a left inverse of the frame map. -/
def read (F : Axes) (z : ℤ × ℤ) : ℤ × ℤ :=
  Function.invFun (fun u : ℤ × ℤ => F.point u.1 u.2) z

/-- Reading a point of the frame returns both of its coordinates. -/
theorem read_point (a b : ℤ) : F.read (F.point a b) = (a,b) :=
  Function.leftInverse_invFun (f := fun u : ℤ × ℤ => F.point u.1 u.2)
    (fun _ _ h => Prod.ext (F.inj h).1 (F.inj h).2) (a,b)

/-- Increasing the first coordinate travels along the first axis. -/
theorem right (h : a < c) (b : ℤ) : Goes (F.point a b) (F.point c b) F.i := by
  rcases F with ⟨o, i, j, hi, hj⟩
  fin_cases i <;> fin_cases j <;> simp [point, slide, Goes] at * <;> omega

/-- Increasing the second coordinate travels along the second axis. -/
theorem up (h : b < d) (a : ℤ) : Goes (F.point a b) (F.point a d) F.j := by
  unfold point
  generalize slide F.o F.i a = u
  generalize F.j = j
  fin_cases j <;> simp [slide, Goes] <;> omega

private theorem inner (h : Goes x y i) : ∃ t : ℤ, 0 < t ∧ y = slide x i t := by
  fin_cases i <;> simp only [Goes, slide, Prod.ext_iff] at h ⊢
  · exact ⟨y.1 - x.1, by omega, by omega, by omega⟩
  · exact ⟨y.2 - x.2, by omega, by omega, by omega⟩
  · exact ⟨x.1 - y.1, by omega, by omega, by omega⟩
  · exact ⟨x.2 - y.2, by omega, by omega, by omega⟩

private theorem moveX (a b t : ℤ) : slide (F.point a b) F.i t = F.point (a + t) b := by
  rcases F with ⟨o, i, j, hi, hj⟩
  fin_cases i <;> fin_cases j <;> simp [point, slide, Prod.ext_iff] at * <;> omega

private theorem moveY (a b t : ℤ) : slide (F.point a b) F.j t = F.point a (b + t) := by
  unfold point
  generalize slide F.o F.i a = u
  generalize F.j = j
  fin_cases j <;> simp [slide, Prod.ext_iff] <;> omega

/-- A lattice site strictly inside a segment directed along the positive first axis has
a first coordinate strictly between the endpoints and the same second coordinate. -/
theorem across (h : Between (F.point a b) (F.point c b) z F.i) :
    ∃ t, a < t ∧ t < c ∧ z = F.point t b := by
  obtain ⟨u, hu, he⟩ := inner h.1
  obtain ⟨v, hv, hf⟩ := inner h.2
  rw [moveX] at he
  rw [he, moveX] at hf
  have := (F.inj hf).1
  exact ⟨_, by omega, by omega, he⟩

/-- A lattice site strictly inside a segment directed along the positive second axis has
a second coordinate strictly between the endpoints and the same first coordinate. -/
theorem along (h : Between (F.point a b) (F.point a d) z F.j) :
    ∃ t, b < t ∧ t < d ∧ z = F.point a t := by
  obtain ⟨u, hu, he⟩ := inner h.1
  obtain ⟨v, hv, hf⟩ := inner h.2
  rw [moveY] at he
  rw [he, moveY] at hf
  have := (F.inj hf).2
  exact ⟨_, by omega, by omega, he⟩

end Axes

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
