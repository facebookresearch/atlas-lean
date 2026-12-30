/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Assembly
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Matrix

/-!
# Color classes of the fixed patches

The low digit of a region label separates wire types, start, finish, the
two seed labels, and switches. In particular the two seed labels may be
reused in disjoint rectangles whose boundaries do not touch. The emitter
places the start and finish only in the northwest patch.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse

open Block

/-- Local ink apart from the two endpoints. The position in a seed is
numbered in row-major order in its unrotated frame. -/
inductive Paint
  | pre (d : Fin 4)
  | post (d : Fin 4)
  | seed (d : Fin 4) (k : Fin 8)
  | hub (d : Fin 5)
  deriving DecidableEq

/-- Offset from the upper left corner of the canonical two-row seed. -/
def spot (k : Fin 8) : Point := (k.val % 4, k.val / 4)

/-- Direction before rotation in the two rows of the seed. -/
def tip : Fin 8 → Fin 4 := ![2, 0, 0, 0, 2, 3, 2, 2]

/-- Arrow and label data away from the cut. -/
def Paint.encode (p : ℕ × ℕ) : Paint → ℕ × ℕ
  | .pre d => (stripe 0 p (code d), code d)
  | .post d => (stripe 1 p (code d), code d)
  | .seed d k => (if k = 7 then 5 else 4, code (d + tip k))
  | .hub d => (6, d.val)

/-- Finite table of paint, with one start direction and a fixed place to cut. -/
structure Sheet where
  h : ℕ
  w : ℕ
  s : ℕ × ℕ
  z : ℕ × ℕ
  evenH : h % 2 = 0
  evenW : w % 2 = 0
  bounds : s.1 < h ∧ s.2 < w ∧ z.1 < h ∧ z.2 < w ∧ s ≠ z
  startDir : Fin 4
  paint : Location → ℕ × ℕ → Paint

namespace Sheet

variable (S : Sheet)

/-- Override the two endpoint cells only at the northwest crossing. -/
def ink (l : Location) (p : ℕ × ℕ) : ℕ × ℕ :=
  if l.north && l.west then
    if p = S.s then (2, code S.startDir) else if p = S.z then (3, 0)
    else (S.paint l p).encode p
  else (S.paint l p).encode p

/-- A sheet interpreted as the matrix used by the polynomial emitter. -/
def matrix : Matrix := ⟨S.h, S.w, S.s, S.z, S.ink, S.evenH, S.evenW, S.bounds⟩

private theorem regular (p : ℕ × ℕ) (a : Paint) :
    let e := a.encode p
    e.2 ≤ 4 ∧ e.1 ≠ 2 ∧ e.1 ≠ 3 ∧ (e.1 % 8 ≤ 1 →
      1 ≤ e.2 ∧ e.1 = stripe (e.1 % 8) p e.2) := by
  have dir : ∀ d : Fin 4, 1 ≤ code d ∧ code d ≤ 4 := by decide
  cases a with
  | pre d =>
    have m := dir d
    have e : stripe 0 p (code d) % 8 = 0 := by unfold stripe; omega
    simp only [Paint.encode, e]
    exact ⟨m.2, by omega, by omega, fun _ => ⟨m.1, trivial⟩⟩
  | post d =>
    have m := dir d
    have e : stripe 1 p (code d) % 8 = 1 := by unfold stripe; omega
    simp only [Paint.encode, e]
    exact ⟨m.2, by omega, by omega, fun _ => ⟨m.1, trivial⟩⟩
  | seed d k =>
    have m := dir (d + tip k)
    simp only [Paint.encode]
    split <;> omega
  | hub d => simp [Paint.encode]; omega

/-- The endpoint, clue and parity conditions hold for every table of paint. -/
theorem valid : S.matrix.Valid := by
  have dir : code S.startDir ≤ 4 := (by decide : ∀ d : Fin 4, code d ≤ 4) _
  have ne := S.bounds.2.2.2.2
  constructor
  · intro l p _ _
    have h := (regular p (S.paint l p)).1
    simp only [matrix, ink]
    split_ifs <;> first | exact h | exact dir | decide
  · intro l p _ _
    have h := (regular p (S.paint l p)).2.1
    simp only [matrix, ink, Bool.and_eq_true]
    split_ifs <;> grind
  · intro l p _ _
    have h := (regular p (S.paint l p)).2.2.1
    simp only [matrix, ink, Bool.and_eq_true]
    split_ifs <;> grind
  · intro l p _ _
    simp only [matrix, ink]
    split_ifs <;> first | exact (regular p (S.paint l p)).2.2.2 | intro h; contradiction

end Sheet

/-- A rotated eight-cell footprint with its local paint. Equal-label neighbors
of a footprint cell must be in this same copy of the seed. -/
structure Footprint (i : OrientalHouseInstance) where
  origin : Point
  dir : Fin 4
  atCell : Fin 8 → Cell i
  position (k) : pos (atCell k) = place origin dir (spot k)
  marked (k) : entry i (atCell k) = (Paint.seed dir k).encode (coords (atCell k))
  internal (k) : coords (atCell k) ≠ i.1 ∧ coords (atCell k) ≠ i.2.1
  alone (k y d) : MovesInDirection (atCell k) y d → (entry i (atCell k)).1 = (entry i y).1 →
    ∃ j, y = atCell j

namespace Footprint

variable {i : OrientalHouseInstance} (T : Footprint i)

lemma move {j k : Fin 8} {d : Fin 4} (h : spot k = spot j + delta d) :
    MovesInDirection (T.atCell j) (T.atCell k) (code (T.dir + d)) := by
  rw [moves, T.position, T.position, h, Block.step]

lemma rim {k : Fin 8} {d : Fin 4}
    (h : ∀ j : Fin 8, spot j = spot k + delta d → ¬ (k = 7 ↔ j = 7)) :
    Rim (T.atCell k) (code (T.dir + d)) := by
  intro y m he
  obtain ⟨j, rfl⟩ := T.alone k _ _ m he
  rw [moves, T.position, T.position, ← Block.step] at m
  have inject : Function.Injective (place T.origin T.dir) := by
    intro a b e
    generalize T.dir = r at e
    fin_cases r <;> simp [place, Prod.ext_iff] at e ⊢ <;> omega
  apply h j (inject m)
  rw [T.marked, T.marked] at he
  simp only [Paint.encode] at he
  split_ifs at he <;> grind

/-- Each painted footprint supplies the seed of the forcing lemma in the
specified rotation. -/
def seed : Seed i (frame T.dir) where
  a := T.atCell 0
  b := T.atCell 1
  c := T.atCell 2
  d := T.atCell 3
  f := T.atCell 4
  g := T.atCell 5
  h := T.atCell 6
  k := T.atCell 7
  marks := by
    have m (k) : Marked (T.atCell k) (code (T.dir + tip k)) := by
      obtain ⟨a, b⟩ := T.internal k
      exact ⟨a, b, by rw [T.marked]; rfl, (by decide : ∀ d : Fin 4, code d ≠ 0) _⟩
    have n (k) (h : tip k = 0) : Marked (T.atCell k) (frame T.dir).n := by
      have e := m k
      rw [h, add_zero] at e
      exact e
    exact ⟨m 0, n 1 rfl, n 2 rfl, n 3 rfl, m 4, m 5, m 6, m 7⟩
  top := by
    exact ⟨T.move (d := 1) (by decide), T.move (d := 1) (by decide),
      T.move (d := 1) (by decide)⟩
  bottom := by
    exact ⟨T.move (d := 1) (by decide), T.move (d := 1) (by decide),
      T.move (d := 1) (by decide)⟩
  down := by
    exact ⟨T.move (d := 2) (by decide), T.move (d := 2) (by decide),
      T.move (d := 2) (by decide), T.move (d := 2) (by decide)⟩
  labels := by simp [T.marked, Paint.encode]
  outside := by
    have n (k) (h : ∀ j : Fin 8, spot j = spot k + delta 0 → ¬ (k = 7 ↔ j = 7)) :
        Rim (T.atCell k) (frame T.dir).n := by
      have e := T.rim h
      rw [add_zero] at e
      exact e
    refine ⟨n _ (by decide), T.rim (d := 3) (by decide), n _ (by decide), n _ (by decide),
      n _ (by decide), T.rim (d := 1) (by decide), T.rim (d := 2) (by decide),
      T.rim (d := 2) (by decide), T.rim (d := 3) (by decide), T.rim (d := 2) (by decide),
      T.rim (d := 2) (by decide), T.rim (d := 1) (by decide), ?_⟩
    intro d y m he
    obtain ⟨j, rfl⟩ := T.alone _ _ _ m he
    have e : j = 7 := by simpa [T.marked, Paint.encode] using he.symm
    subst j
    unfold MovesInDirection at m
    omega

end Footprint

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse
