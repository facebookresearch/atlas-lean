/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CubicTile.CubicCycle

/-!
# Local matching test from two vertex numbers

The quotient by the block size gives a cell in spine order. Division by
the width and reversal in odd rows recover the physical coordinates. For
two vertices in range it suffices to know their offsets, modes, whether
they share a block, and whether they are horizontal or vertical neighbors
in either direction. All these data have finite range independent of the grid.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CubicTile.Address

noncomputable section

variable {m n r t a b : ℕ} {bits : List Bool} {x y : Coord m n} {p : Bool}

/-- For a valid block number `r` in a grid of width `n`, the physical column after reversing
odd rows. -/
def column (n r : ℕ) :=
  if decide (r / n % 2 = 1) then n - (r % n + 1) else r % n

/-- Row and column recovered from the block number of a physical cell. -/
theorem coordinates (x : Coord m n) : rank x / n = x.1.val ∧ column n (rank x) = x.2.val := by
  have h : rank x / n = x.1.val ∧
      rank x % n = if oddRow x then n - (x.2.val + 1) else x.2.val := by
    apply (Nat.div_mod_unique (Nat.zero_lt_of_lt x.2.isLt)).mpr
    exact ⟨by rw [rank_eq, add_comm], by split <;> omega⟩
  refine ⟨h.1, ?_⟩
  unfold column
  rw [h.1, h.2]
  unfold oddRow
  split <;> omega

/-- Compute the two mask bits and the five boundary and parity flags from
the dimensions, payload, and block number. -/
def layout (m n : ℕ) (bits : List Bool) (r : ℕ) : Mode :=
  let i := r / n
  let j := column n r
  let o := decide (i % 2 = 1)
  let above := decide (1 ≤ i)
  let below := decide (i + 2 ≤ m)
  ⟨o, decide (j = 0), decide (j + 1 = n), flags n bits i j,
    if o then above else below, if o then below else above⟩

/-- At the block number of a cell, the computed layout agrees with its mode. -/
theorem layout_rank (bits : List Bool) (x : Coord m n) :
    layout m n bits (rank x) = mode bits x := by
  simp only [layout, (coordinates x).1, (coordinates x).2, mode, hasVertical, oddRow]
  simp only [decide_eq_true_eq, decide_eq_false_iff_not, ite_not]
  rfl

/-- For two block numbers in a grid of width `n`, the first bit detects a step to the next
block in the same row. The second detects a step south in physical coordinates. -/
def directions (n r t : ℕ) : Bool × Bool :=
  (decide (r / n = t / n) && decide (r + 1 = t),
    decide (r / n + 1 = t / n) && decide (column n r = column n t))

/-- A directed horizontal or vertical slot link, given the starting mode and direction bits. -/
def Facing (z : Mode) (d : Bool × Bool) (p : Bool) (a b : ℕ) : Prop :=
  ∃ i ≤ 1, (d.1 = true ∧ p = true ∧ a = 14 + 3 * i ∧ b = 5 - 3 * i) ∨
    (d.2 = true ∧ z.odd = !p ∧ a = vertical p + 3 * i ∧ b = vertical p + 3 - 3 * i)

private theorem facing_iff :
    Facing (mode bits x) (directions n (rank x) (rank y)) p a b ↔ Link p x a y b := by
  simp only [Facing, directions, Bool.and_eq_true, decide_eq_true_eq, (coordinates x).1,
    (coordinates x).2, (coordinates y).1, (coordinates y).2, ← Fin.ext_iff]
  constructor
  · rintro ⟨i, hi, ⟨⟨hr, hs⟩, rfl, rfl, rfl⟩ | ⟨h, ho, rfl, rfl⟩⟩
    · exact .across hr hs hi
    · exact .down h ho hi
  · intro h
    cases h with
    | across hr hs hi => exact ⟨_, hi, .inl ⟨⟨hr, hs⟩, rfl, rfl, rfl⟩⟩
    | down hs ho hi => exact ⟨_, hi, .inr ⟨hs, ho, rfl, rfl⟩⟩

/-- A slot match on one page given the modes, equality bit and both direction pairs. -/
def Joined (z w : Mode) (same : Bool) (d e : Bool × Bool) (p : Bool) (a b : ℕ) :=
  (same = true ∧ Inside z p a b) ∨ Facing z d p a b ∨ Facing w e p b a

private theorem joined_iff :
    Joined (mode bits x) (mode bits y) (decide (rank x = rank y))
      (directions n (rank x) (rank y)) (directions n (rank y) (rank x)) p a b ↔
    Match bits p x a y b := by
  rw [Joined, Match, decide_eq_true_eq, rank_injective.eq_iff, facing_iff, facing_iff]

/-- The contact of group `i` and index `k` is at offset `a` for mode `z`. -/
def Hit (z : Mode) (a : Fin 26376) (i : Fin 471) (k : Fin 3) :=
  z.offset i + (z.shape i).contact k = a.val

/-- Matching test on finite data. The first alternative tests for an internal
chord of a path group. The second tests the two contact positions and their slots. -/
def Test (z w : Mode) (u v : Fin 26376) (same : Bool) (d e : Bool × Bool) (p : Bool) :=
  (same = true ∧ ∃ (i : Fin 471) (a b : ℕ), (z.shape i).Pair p a b ∧
    z.offset i + a = u.val ∧ z.offset i + b = v.val) ∨
  ∃ (i j : Fin 471) (k l : Fin 3), Hit z u i k ∧ Hit w v j l ∧
    Joined z w same d e p (3 * i.val + k.val) (3 * j.val + l.val)

/-- Offset within a block, obtained by remainder modulo the block size. -/
def offset (a : ℕ) : Fin 26376 := ⟨a % 26376, Nat.mod_lt a (by decide)⟩

private theorem decode {g : Site m n} (ha : a < (groupShape bits g).size) :
    vertex bits g a / 26376 = rank g.1 ∧
    (offset (vertex bits g a)).val = (mode bits g.1).offset g.2 + a := by
  have h := vertex_block ha
  unfold vertex at *
  exact (Nat.div_mod_unique (by decide : 0 < 26376)).mpr ⟨by omega, by omega⟩

private theorem reconstruct (bits : List Bool) {i : Fin 471} {u : ℕ}
    (hr : a / 26376 = rank x) (hu : (mode bits x).offset i + u = (offset a).val) :
    vertex bits (x, i) u = a := by
  change 26376 * rank x + (mode bits x).offset i + u = a
  rw [Nat.add_assoc, hu, ← hr]
  exact Nat.div_add_mod ..

private theorem locate (bits : List Bool) (ha : a < order m n) :
    ∃ x : Coord m n, a / 26376 = rank x := by
  obtain ⟨g, u, hu, rfl⟩ := exists_vertex bits ha
  exact ⟨g.1, (decode hu).1⟩

open Contact

/-- On either page, a chord is detected exactly by two range checks followed by
the fixed matching test on modes, local positions and relative cell directions. -/
theorem chord_iff : Chord m n bits p a b ↔
    a < order m n ∧ b < order m n ∧
    Test (layout m n bits (a / 26376)) (layout m n bits (b / 26376)) (offset a) (offset b)
      (decide (a / 26376 = b / 26376)) (directions n (a / 26376) (b / 26376))
      (directions n (b / 26376) (a / 26376)) p := by
  constructor
  · intro hc
    refine ⟨hc.bounds.1, hc.bounds.2.1, ?_⟩
    cases hc with
    | @inner g p a b h =>
      have hh : a < (groupShape bits g).size ∧ b < (groupShape bits g).size := by
        rcases h with h | h <;> have := Shape.chord_bounds h <;> omega
      obtain ⟨hr, hu⟩ := decode hh.1
      obtain ⟨ht, hv⟩ := decode hh.2
      rw [hr, ht, layout_rank]
      exact .inl ⟨decide_eq_true rfl, g.2, a, b, h, hu.symm, hv.symm⟩
    | @outer x y p h =>
      obtain ⟨hr, hu⟩ := decode (valid bits x)
      obtain ⟨ht, hv⟩ := decode (valid bits y)
      unfold atVertex
      rw [hr, ht, layout_rank, layout_rank]
      exact .inr ⟨x.1.2, y.1.2, x.2, y.2, hu.symm, hv.symm, joined_iff.mpr h⟩
  · rintro ⟨ha, hb, h⟩
    obtain ⟨x, hr⟩ := locate bits ha
    obtain ⟨y, ht⟩ := locate bits hb
    rw [hr, ht, layout_rank, layout_rank] at h
    rcases h with ⟨he, i, u, v, hp, hu, hv⟩ | ⟨i, j, k, l, hu, hv, hj⟩
    · obtain rfl := rank_injective (of_decide_eq_true he)
      rw [← reconstruct bits hr hu, ← reconstruct bits ht hv]
      exact .inner hp
    · have hx : atVertex bits ((x, i), k) = a := reconstruct bits hr hu
      have hy : atVertex bits ((y, j), l) = b := reconstruct bits ht hv
      rw [← hx, ← hy]
      exact .outer (joined_iff.mp hj)

end

end MetaMathlibExt.Complexity.NPComplete.CubicTile.Address
