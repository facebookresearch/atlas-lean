/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module


public import CSLibExt.Complexity.NPComplete.RectilinearSteinerTree.Board
public import CSLibExt.Complexity.NPComplete.RectilinearSteinerTree.Ports

/-!
# From unit adjacency to the connections of the array

Every step between terminal sites stays in one cell or crosses a single side.
The boundary conditions checked on a single rectangle therefore describe all
equalities forced on a predicate by adjacency of terminals.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerTree.Board

open Patch Patch.Zone Finset

local notation "Pt" => (ℤ × ℤ)

/-- All identifications imposed on a predicate by the row and column connections. -/
structure Wiring (b : Board) (f : Loc → Zone → Prop) : Prop where
  right : ∀ i c, i < b.rows → c + 1 = b.width → (f (i, c) ne ↔ f (i, c) se)
  bottom : ∀ i c, i + 1 = b.rows → c < b.width →
    (f (i, c) sw ↔ f (i, c) south) ∧ (f (i, c) south ↔ f (i, c) se)
  horiz : ∀ i c, i < b.rows → c + 1 < b.width →
    (f (i, c) ne ↔ f (i, c + 1) nw) ∧ (f (i, c) se ↔ f (i, c + 1) sw) ∧
    (f (i, c) east ↔ f (i, c + 1) prev)
  vert : ∀ i c, i + 1 < b.rows → c < b.width →
    (f (i, c) sw ↔ f (i + 1, c) nw) ∧ (f (i, c) se ↔ f (i + 1, c) ne) ∧
    (f (i, c) south ↔ f (i + 1, c) above)
  pair : ∀ c, 0 < b.rows → c + 1 < b.width → c % 2 = 0 →
    (f (0, c) above ↔ f (0, c + 1) above)

/-- The predicate agrees on any two zones having equal or unit-adjacent sites. -/
def Respects (b : Board) (f : Loc → Zone → Prop) : Prop :=
  ∀ d ∈ b.cells, ∀ e ∈ b.cells, ∀ z t,
    ∀ p ∈ piece (b.mode d) z, ∀ q ∈ piece (b.mode e) t,
      rectilinear (place d p) (place e q) ≤ 1 → (f d z ↔ f e t)

variable {b : Board} {f : Loc → Zone → Prop} {d e p q : Loc} {z t : Zone}

/-- A predicate on zones agreeing across all adjacent terminals respects each
prescribed connection of the board. -/
theorem Respects.wiring (h : b.Respects f) : b.Wiring f := by
  have localEq {d : Loc} (hd : d ∈ b.cells) {z t : Zone} (adj : Touch (b.mode d) z t) :
      f d z ↔ f d t := by
    obtain ⟨p, hp, q, hq, hn⟩ := adj
    exact h d hd d hd _ _ _ hp _ hq (adjacent_iff.mpr hn)
  have acrossEq {i c y : ℕ} (hi : i < b.rows) (hc : c + 1 < b.width) {z t : Zone}
      (hp : (25, y) ∈ piece (b.mode (i, c)) z)
      (hq : (0, y) ∈ piece (b.mode (i, c + 1)) t) :
      f (i, c) z ↔ f (i, c + 1) t :=
    h _ (mem_cells.mpr ⟨hi, Nat.lt_of_succ_lt hc⟩) _ (mem_cells.mpr ⟨hi, hc⟩) _ _ _ hp _ hq
      (by simp only [rectilinear, place, abs_eq_max_neg]; omega)
  constructor
  · intro i c hi hc
    have hd : (i, c) ∈ b.cells := mem_cells.mpr ⟨hi, by dsimp; omega⟩
    exact localEq hd ((ports _).2.2.2.2.2.2.1 (by simp [mode, hc]))
  · intro i c hi hc
    have hd : (i, c) ∈ b.cells := mem_cells.mpr ⟨by dsimp; omega, hc⟩
    have a := (ports (b.mode (i, c))).2.2.2.2.2.2.2 (by simp [mode, hi])
    exact ⟨localEq hd a.1, localEq hd a.2⟩
  · intro i c hi hc
    have l := ports (b.mode (i, c))
    have r := ports (b.mode (i, c + 1))
    exact ⟨acrossEq hi hc l.1.1 r.1.2.2.1, acrossEq hi hc l.1.2.1 r.1.2.2.2.1,
      acrossEq hi hc (l.2.2.2.2.2.1 (by simp [mode, hc.ne])) r.1.2.2.2.2⟩
  · intro i c hi hc
    have along {x : ℕ} {z t : Zone} (hp : (x, 30) ∈ piece (b.mode (i, c)) z)
        (hq : (x, 0) ∈ piece (b.mode (i + 1, c)) t) :
        f (i, c) z ↔ f (i + 1, c) t :=
      h _ (mem_cells.mpr ⟨Nat.lt_of_succ_lt hi, hc⟩) _ (mem_cells.mpr ⟨hi, hc⟩) _ _ _ hp _ hq
        (by simp only [rectilinear, place, abs_eq_max_neg]; omega)
    have a := (ports (b.mode (i, c))).2.1
    have k := (ports (b.mode (i + 1, c))).2.2.1 (by simp [mode])
    exact ⟨along a.1 k.1, along a.2.1 k.2.1, along a.2.2 k.2.2⟩
  · intro c hi hc even
    refine acrossEq hi hc ((ports _).2.2.2.1 ?_) ((ports _).2.2.2.2.1 ?_)
    · simp [mode, even]
    · simp [mode, show (c + 1) % 2 ≠ 0 by omega]

private theorem Wiring.inside (h : b.Wiring f) (hd : d ∈ b.cells)
    (i : Internal (b.mode d) z t) : f d z ↔ f d t := by
  rcases d with ⟨r, c⟩
  obtain ⟨hr, hc⟩ := mem_cells.mp hd
  rcases i with rfl | ⟨e, eq⟩ | ⟨e, eq⟩
  · rfl
  · have a := h.right r c hr (of_decide_eq_true e)
    rcases eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact a
    · exact a.symm
  · have a := h.bottom r c (of_decide_eq_true e) hc
    grind

private theorem Wiring.across (h : b.Wiring f) {i c y : ℕ}
    (hi : i < b.rows) (hc : c + 1 < b.width)
    (hp : (25, y) ∈ piece (b.mode (i, c)) z) (hq : (0, y) ∈ piece (b.mode (i, c + 1)) t) :
    f (i, c) z ↔ f (i, c + 1) t := by
  have a := h.horiz i c hi hc
  rcases Patch.across (by simp [mode, hc.ne]) hp hq with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, cap, -⟩
  · exact a.1
  · exact a.2.1
  · exact a.2.2
  simp only [mode] at cap
  split_ifs at cap with r ev
  · subst i
    exact h.pair _ hi hc ev

private theorem Wiring.down (h : b.Wiring f) {i c x : ℕ}
    (hi : i + 1 < b.rows) (hc : c < b.width)
    (hp : (x, 30) ∈ piece (b.mode (i, c)) z) (hq : (x, 0) ∈ piece (b.mode (i + 1, c)) t) :
    f (i, c) z ↔ f (i + 1, c) t := by
  have a := h.vert i c hi hc
  rcases Patch.down (by simp [mode, hi.ne]) hp hq with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact a.1
  · exact a.2.1
  · exact a.2.2

/-- No other connection is needed to guarantee agreement across any unit step
between two terminals, even on the boundaries of the array. -/
theorem Wiring.respects (h : b.Wiring f) : b.Respects f := by
  rintro ⟨i, c⟩ hd ⟨j, k⟩ he z t ⟨x, y⟩ hp ⟨u, v⟩ hq step
  have hx := (piece_info _ _).2.2 _ hp
  have hu := (piece_info _ _).2.2 _ hq
  obtain ⟨hi, hc⟩ := mem_cells.mp hd
  obtain ⟨hj, hk⟩ := mem_cells.mp he
  have cases :
      (i = j ∧ c = k) ∨
      (i = j ∧ c + 1 = k ∧ x = 25 ∧ u = 0 ∧ y = v) ∨
      (i = j ∧ k + 1 = c ∧ u = 25 ∧ x = 0 ∧ y = v) ∨
      (i + 1 = j ∧ c = k ∧ y = 30 ∧ v = 0 ∧ x = u) ∨
      (j + 1 = i ∧ c = k ∧ v = 30 ∧ y = 0 ∧ x = u) := by
    simp only [rectilinear, place, abs_eq_max_neg] at step
    dsimp only at hx hu
    rcases lt_trichotomy i j with lt | eq | gt
    · right; right; right; left; omega
    · rcases lt_trichotomy c k with l | e | g
      · right; left; omega
      · exact .inl ⟨eq, e⟩
      · right; right; left; omega
    · right; right; right; right; omega
  rcases cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
  · exact h.inside hd (internal ⟨_, hp, _, hq, adjacent_iff.mp step⟩)
  · exact h.across hi hk hp hq
  · exact (h.across hj hc hq hp).symm
  · exact h.down hj hc hp hq
  · exact (h.down hi hk hq hp).symm

/-- Neighbors of a guard lie strictly inside the same rectangle. -/
theorem local_neighbor {x : Pt} {g : Guard} (hp : p ∈ piece (b.mode d) (lock g))
    (hx : rectilinear (place d p) x ≤ 1) :
    ∃ q ∈ neighbors p, x = place d q ∧ 0 < q.1 ∧ q.1 < 25 ∧ 0 < q.2 ∧ q.2 < 30 := by
  have h := lock_interior _ _ _ hp
  let q := ((x.1 - 26 * d.2).toNat, (x.2 - 31 * d.1).toNat)
  simp only [rectilinear, place, abs_eq_max_neg] at hx
  refine ⟨q, near_iff.mp ?_, ?_⟩
  · simp only [q, near, decide_eq_true_eq]
    omega
  · simp only [q, place, Prod.ext_iff]
    omega

theorem close_inside {m : Mode} (hq : q ∈ piece m t)
    (h : rectilinear (place d p) (place e q) ≤ 1)
    (hp : 0 < p.1 ∧ p.1 < 25 ∧ 0 < p.2 ∧ p.2 < 30) : d = e := by
  have := (piece_info _ _).2.2 _ hq
  simp only [rectilinear, place, abs_eq_max_neg] at h
  rw [Prod.ext_iff]
  omega

end MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerTree.Board
