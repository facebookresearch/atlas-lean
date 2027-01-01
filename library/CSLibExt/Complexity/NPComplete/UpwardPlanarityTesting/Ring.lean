/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UpwardPlanarityTesting.Path
public import MathlibExt.Combinatorics.SimpleGraph.UpwardFaces.RotationOrder

/-!
# The common exterior of mesh cells

For each core cell, use the ring one lattice step outside the four corners. The left and
bottom rays from the southwest corner, and the top and right rays at the two opposite
edges, all enter this same connected set.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UpwardPlanarityTesting.Grid.Placed

open SimpleGraph.UpwardFaces

variable {d : Grid} {P : Placed d} {q : Fin P.k → Fin P.k → Prop} {x y : ℕ}

/-- A lattice vertex on the outer rim of the four-by-four block surrounding a cell. -/
def Ring (x y i j : ℕ) : Prop :=
  x ≤ i + 1 ∧ i ≤ x + 2 ∧ y ≤ j + 1 ∧ j ≤ y + 2 ∧ ¬ AtCorner x y i j

/-- Whether the rim just outside the cell belongs to the forward side of its circuit,
measured at the lower left corner of that rim. -/
def outer (P : Placed d) (q : Fin P.k → Fin P.k → Prop) (x y : ℕ) : Prop :=
  P.color q (P.pt (x - 1) (y - 1))

private theorem rim_h (A : Side P.F (P.square x y) q) (h : Core d.1.length x y)
    {i j : ℕ} (u : Ring x y i j) (v : Ring x y (i + 1) j) :
    P.color q (P.pt i j) ↔ P.color q (P.pt (i + 1) j) := by
  unfold Core at h
  unfold Ring at u v
  have l : (i, j, false) ∈ links d.1.length := by rw [mem_links]; simp; omega
  have n : ¬Wall x y (i, j, false) := by
    simp [Wall]
    unfold AtCorner at u
    omega
  exact along A (by omega) (by omega) l n
    (P.outside (by omega) (by omega) (active_ends l).1 u.2.2.2.2)
    (P.outside (by omega) (by omega) (active_ends l).2 v.2.2.2.2)

private theorem rim_v (A : Side P.F (P.square x y) q) (h : Core d.1.length x y)
    {i j : ℕ} (u : Ring x y i j) (v : Ring x y i (j + 1)) :
    P.color q (P.pt i j) ↔ P.color q (P.pt i (j + 1)) := by
  unfold Core at h
  unfold Ring at u v
  have l : (i, j, true) ∈ links d.1.length := by rw [mem_links]; simp; omega
  have n : ¬Wall x y (i, j, true) := by
    simp [Wall]
    unfold AtCorner at u
    omega
  exact along A (by omega) (by omega) l n
    (P.outside (by omega) (by omega) (active_ends l).1 u.2.2.2.2)
    (P.outside (by omega) (by omega) (active_ends l).2 v.2.2.2.2)

/-- For a cell in the grid core, all lattice points on its surrounding rim have the
same side label as the lower left point of the rim. -/
theorem on_ring (A : Side P.F (P.square x y) q) (h : Core d.1.length x y)
    {i j : ℕ} (u : Ring x y i j) : P.color q (P.pt i j) ↔ P.outer q x y := by
  have hx := h.1
  have hy := h.2.1
  have hor (a b : ℕ) (l : x - 1 ≤ a) (r : a ≤ x + 2) (side : b = y - 1 ∨ b = y + 2) :
      P.color q (P.pt a b) ↔ P.color q (P.pt (x - 1) b) := by
    induction a with
    | zero => omega
    | succ a ih =>
      by_cases t : a + 1 = x - 1
      · rw [t]
      exact (rim_h A h (i := a) (j := b) (by unfold Ring AtCorner; omega)
        (by unfold Ring AtCorner; omega)).symm.trans (ih (by omega) (by omega))
  have ver (a b : ℕ) (l : y - 1 ≤ b) (r : b ≤ y + 2) (side : a = x - 1 ∨ a = x + 2) :
      P.color q (P.pt a b) ↔ P.color q (P.pt a (y - 1)) := by
    induction b with
    | zero => omega
    | succ b ih =>
      by_cases t : b + 1 = y - 1
      · rw [t]
      exact (rim_v A h (i := a) (j := b) (by unfold Ring AtCorner; omega)
        (by unfold Ring AtCorner; omega)).symm.trans (ih (by omega) (by omega))
  unfold Ring AtCorner at u
  by_cases b : j = y - 1 ∨ j = y + 2
  · exact (hor i j (by omega) (by omega) b).trans
      (ver (x - 1) j (by omega) (by omega) (.inl rfl))
  · exact (ver i j (by omega) (by omega) (by omega)).trans
      (hor i (y - 1) (by omega) (by omega) (.inl rfl))

/-- For a cell in the grid core and a valid link ending on its rim, the first forward
ray of that link reads the common exterior label. -/
theorem out_forward (A : Side P.F (P.square x y) q) (h : Core d.1.length x y)
    {e : Link} {i j : ℕ} (edge : e ∈ links d.1.length) (eq : tip e = (i, j, 0))
    (rim : Ring x y i j) :
    q (P.rank (tail e)) (P.atLink e 1) ↔ P.outer q x y := by
  have miss := rim.2.2.2.2
  have n : ¬Wall x y e := by
    rintro (rfl | rfl | rfl | rfl) <;> simp [tip] at eq <;> unfold AtCorner at miss <;> omega
  have a : x < d.1.length := by unfold Core at h; omega
  have b : y < d.1.length := by unfold Core at h; omega
  refine (forward_color A a b edge n ?_).trans ?_
  · rw [eq]; exact P.outside a b (eq ▸ (active_ends edge).2) miss
  · rw [eq]; exact on_ring A h rim

/-- For a cell in the grid core and a valid link starting on its rim, the first reverse
ray of that link reads the common exterior label. -/
theorem out_reverse (A : Side P.F (P.square x y) q) (h : Core d.1.length x y)
    {e : Link} {i j : ℕ} (edge : e ∈ links d.1.length) (eq : tail e = (i, j, 0))
    (rim : Ring x y i j) :
    q (P.rank (tip e)) (P.atLink e (span d e)) ↔ P.outer q x y := by
  have miss := rim.2.2.2.2
  have n : ¬Wall x y e := by
    rintro (rfl | rfl | rfl | rfl) <;> simp [tail] at eq <;> unfold AtCorner at miss <;> omega
  have a : x < d.1.length := by unfold Core at h; omega
  have b : y < d.1.length := by unfold Core at h; omega
  refine (backward_color A a b edge n ?_).trans ?_
  · rw [eq]; exact P.outside a b (eq ▸ (active_ends edge).1) miss
  · rw [eq]; exact on_ring A h rim

end MetaMathlibExt.Complexity.NPComplete.UpwardPlanarityTesting.Grid.Placed
