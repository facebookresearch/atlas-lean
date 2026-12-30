/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RayIntersectionClique.Layout
public import CSLibExt.Complexity.NPComplete.RayIntersectionClique.Incidence

/-!
# Two-page seams between consecutive tiles and rows

The tiles follow alternating directions along rows. Each horizontal seam joins consecutive
blocks. Vertical seams between two rows nest because the order is reversed. The page for
vertical seams alternates, so different row pairs on one page are disjoint.

The extra two sites in each block carry a copy of the phase at terminals six and seven.
Their mutual edge remains present even when they connect to the next row.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RayIntersectionClique.Book

open Grid

/-- Odd rows are traversed from right to left. -/
def backward (i : ℕ) : Bool := decide (i % 2 = 1)

/-- Column of logical tile `j` in spine order, in a row of width `n`. -/
def column (n i j : ℕ) : ℕ := if backward i then n - (j + 1) else j

/-- Zero-based block index of a tile. -/
def block (n i j : ℕ) := i * n + column n i j

/-- Join opposite values of the two Boolean taps whose first positions are `x` and `y`. -/
def tie (p : Bool) (x y : ℕ) : List Edge := [⟨p, x, y + 5⟩, ⟨p, x + 5, y⟩]

/-- Translate a local chord by `b` complete blocks. -/
def shift (b : ℕ) (e : Edge) : Edge := ⟨e.high, 2355 * b + e.x, 2355 * b + e.y⟩

/-- Two edges to the vertical relay and one between its two sites. -/
def relay : List Edge := [⟨true, 34, 2354⟩, ⟨true, 39, 2347⟩, ⟨true, 2349, 2352⟩]

/-- All local edges on the split spine, except for the length-four paths within sites. -/
def tileEdges (o : Bool) (m : Mode) := inside o false m ++ inside o true m ++ relay

/-- A seam between two consecutive blocks in spine order. -/
def across (b : ℕ) := tie true (2355 * b + 24) (2355 * (b + 1) + 4)

/-- The earlier of two horizontally adjacent blocks. -/
def firstBlock (n i j : ℕ) := if backward i then block n i (j + 1) else block n i j

/-- Vertical seams start on the upper page in even rows and the lower page in odd rows. -/
def down (n i j : ℕ) :=
  let a := 2355 * block n i j
  let b := 2355 * block n (i + 1) j
  if backward i then tie false (a + 2345) (b + 2345) else tie true (a + 14) (b + 14)

/-- Local chords, then the seam to the right and the one below, where present. -/
def cell (m n : ℕ) (bits : List Bool) (i j : ℕ) : List Edge :=
  (tileEdges (backward i) (mode n bits i j)).map (shift (block n i j)) ++
    (if j + 1 < n then across (firstBlock n i j) else []) ++
    (if i + 1 < m then down n i j else [])

/-- All external chords of the five-position sites, in emission order. -/
def board (m n : ℕ) (bits : List Bool) : List Edge :=
  (List.range m).flatMap fun i => (List.range n).flatMap (cell m n bits i)

/-- For `j < n`, the spine column stays in range, applying the same row permutation twice
returns `j`, and consecutive rows have complementary columns summing to `n - 1`. -/
theorem column_spec {n j : ℕ} (i : ℕ) (hj : j < n) :
    column n i j < n ∧ column n i (column n i j) = j ∧
    column n i j + column n (i + 1) j + 1 = n := by
  simp only [column, backward, decide_eq_true_eq]
  split_ifs <;> omega

/-- For `j < n`, the block index lies in the half-open interval from `i * n` to `(i + 1) * n`. -/
theorem block_spec {n j : ℕ} (i : ℕ) (hj : j < n) :
    i * n ≤ block n i j ∧ block n i j < (i + 1) * n := by
  have := (column_spec i hj).1
  rw [Nat.add_mul, one_mul, block]
  omega

/-- For `j + 1 < n`, the two horizontal neighbors have consecutive indices starting at
`firstBlock`, with the larger logical column first exactly on backward rows. -/
theorem neighbors {n j : ℕ} (i : ℕ) (hj : j + 1 < n) :
    block n i j = firstBlock n i j + (backward i).toNat ∧
    block n i (j + 1) = firstBlock n i j + (!backward i).toNat := by
  cases h : backward i <;> simp [firstBlock, block, column, h] <;> omega

private theorem block_lt {i k n j : ℕ} (h : i < k) (hj : j < n) : block n i j < k * n :=
  (block_spec i hj).2.trans_le (Nat.mul_le_mul_right _ h)

private theorem tile_shape {e : Edge} {o : Bool} {m : Mode} (he : e ∈ tileEdges o m) :
    Bounded 471 e ∧ (e.high → 34 ≤ e.x) ∧ (¬e.high → e.y < 2345) ∧
    (e.x < 34 → e.x % 5 ≠ 4) ∧ (e.y < 34 → e.y % 5 ≠ 4) ∧
    (e.x ≥ 2345 → e.x % 5 ≠ 0) ∧ (e.y ≥ 2345 → e.y % 5 ≠ 0) := by
  simp only [tileEdges, List.mem_append] at he
  rcases he with (he | he) | he
  · obtain ⟨h, hb, _, hl, _⟩ := inside_bounds he
    have := hl (by decide)
    simp only [Bounded, h] at hb ⊢
    simp only [Bool.false_eq_true, false_implies, not_false_eq_true, true_implies, true_and]
    omega
  · obtain ⟨h, hb, hu, _⟩ := inside_bounds he
    have := hu rfl
    simp [Bounded, h] at hb ⊢
    omega
  · simp only [relay, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> unfold Bounded <;> decide

private theorem relay_apart {e f : Edge} {o p : Bool} {m : Mode}
    (he : e ∈ inside o p m) (hf : f ∈ relay) : Apart e f := by
  obtain ⟨h, hb, hu, hl, _⟩ := inside_bounds he
  unfold Bounded at hb
  simp only [relay, List.mem_cons, List.not_mem_nil, or_false] at hf
  cases p
  · have := hl (by decide)
    rcases hf with rfl | rfl | rfl <;> simp [Apart, h] <;> omega
  · have := hu rfl
    rcases hf with rfl | rfl | rfl <;> simp [Apart, h] <;> omega

private theorem tile_apart {e f : Edge} {o : Bool} {m : Mode}
    (he : e ∈ tileEdges o m) (hf : f ∈ tileEdges o m) : Apart e f := by
  simp only [tileEdges, List.mem_append] at he hf
  rcases he with (he | he) | he <;> rcases hf with (hf | hf) | hf
  all_goals try first | exact inside_apart he hf | exact relay_apart he hf |
    exact (relay_apart hf he).symm
  simp only [relay, List.mem_cons, List.not_mem_nil, or_false] at he hf
  rcases he with rfl | rfl | rfl <;> rcases hf with rfl | rfl | rfl <;>
    simp [Apart]

private theorem same_sum {e f : Edge} (hp : e.high = f.high)
    (hs : e.x + e.y = f.x + f.y) : Apart e f := by
  rcases e with ⟨p, x, y⟩
  rcases f with ⟨q, z, t⟩
  simp only [Apart, Edge.mk.injEq] at *
  rw [hp]
  simp only [true_and]
  omega

private theorem shift_apart {e f : Edge} {i j k l n : ℕ} {bits : List Bool}
    (hj : j < n) (hl : l < n) (he : e ∈ tileEdges (backward i) (mode n bits i j))
    (hf : f ∈ tileEdges (backward k) (mode n bits k l)) :
    Apart (shift (block n i j) e) (shift (block n k l) f) := by
  obtain ⟨⟨_, _, _⟩, _⟩ := tile_shape he
  obtain ⟨⟨_, _, _⟩, _⟩ := tile_shape hf
  by_cases hb : block n i j = block n k l
  · have hi : i = k := by
      rcases lt_trichotomy i k with h | h | h
      · have := block_lt h hj
        have := block_spec k hl
        omega
      · exact h
      · have := block_lt h hl
        have := block_spec i hj
        omega
    subst k
    have h : j = l := by
      have hc := Nat.add_left_cancel hb
      exact (column_spec i hj).2.1.symm.trans
        ((congrArg (column n i) hc).trans (column_spec i hl).2.1)
    subst l
    have ha := tile_apart he hf
    rcases ha with rfl | h
    · exact Or.inl rfl
    · simp only [Apart, shift, Nat.add_lt_add_iff_left, ne_eq, Nat.add_right_inj]
      exact Or.inr h
  · unfold Apart shift
    dsimp only
    omega

private theorem shift_across {e f : Edge} {o : Bool} {m : Mode} {b : ℕ} (a : ℕ)
    (he : e ∈ tileEdges o m) (hf : f ∈ across b) : Apart (shift a e) f := by
  have hs := tile_shape he
  simp only [Bounded] at hs
  simp only [across, tie, List.mem_cons, List.not_mem_nil, or_false] at hf
  cases h : e.high <;> simp [h] at hs <;> rcases hf with rfl | rfl <;>
    simp [Apart, shift, h] <;> omega

private theorem across_apart {e f : Edge} {a b : ℕ} (he : e ∈ across a) (hf : f ∈ across b) :
    Apart e f := by
  simp only [across, tie, List.mem_cons, List.not_mem_nil, or_false] at he hf
  by_cases h : a = b
  · rcases he with rfl | rfl <;> rcases hf with rfl | rfl <;>
      refine same_sum rfl ?_ <;> dsimp only <;> omega
  rcases he with rfl | rfl <;> rcases hf with rfl | rfl <;> simp [Apart] <;> omega

private theorem down_shape {e : Edge} {n i j : ℕ} (h : e ∈ down n i j) :
    let a := 2355 * block n i j
    let b := 2355 * block n (i + 1) j
    (e.high = true ∧ i % 2 = 0 ∧ (e.x = a + 14 ∨ e.x = a + 19) ∧
      (e.y = b + 14 ∨ e.y = b + 19) ∧ e.x + e.y = a + b + 33) ∨
    (e.high = false ∧ i % 2 = 1 ∧ (e.x = a + 2345 ∨ e.x = a + 2350) ∧
      (e.y = b + 2345 ∨ e.y = b + 2350) ∧ e.x + e.y = a + b + 4695) := by
  simp only [down, backward, decide_eq_true_eq] at h
  split at h <;> simp only [tie, List.mem_cons, List.not_mem_nil, or_false] at h <;>
    rcases h with rfl | rfl <;> simp <;> omega

private theorem down_lt {n j : ℕ} (i : ℕ) (hj : j < n) :
    block n i j < block n (i + 1) j :=
  (block_spec i hj).2.trans_le (block_spec (i + 1) hj).1

private theorem avoid {a b x y : ℕ} (hx : x < 2355) (h₁ : x < 34 → x % 5 ≠ 4)
    (h₂ : x ≥ 2345 → x % 5 ≠ 0) (hy : y = 14 ∨ y = 19 ∨ y = 2345 ∨ y = 2350) :
    2355 * a + x ≠ 2355 * b + y := by
  intro h
  have he : x = y := by omega
  subst x
  rcases hy with rfl | rfl | rfl | rfl <;> simp at h₁ h₂

private theorem shift_down {e f : Edge} {o : Bool} {m : Mode} {i j n : ℕ} (a : ℕ)
    (hj : j < n) (he : e ∈ tileEdges o m) (hf : f ∈ down n i j) : Apart (shift a e) f := by
  obtain ⟨⟨hxy, hy, _⟩, hh, hl, h₁, h₂, h₃, h₄⟩ := tile_shape he
  have := down_lt i hj
  by_cases hp : e.high = f.high
  · rcases down_shape hf with ⟨p, _, hx, hz, _⟩ | ⟨p, _, hx, hz, _⟩
    · have := hh (hp.trans p)
      unfold Apart
      simp only [shift]
      omega
    · have := hl (by simp [hp, p])
      unfold Apart
      simp only [shift]
      omega
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hp, ?_, ?_, ?_, ?_⟩))))
  all_goals
    rcases down_shape hf with ⟨_, _, hx, hz, _⟩ | ⟨_, _, hx, hz, _⟩
    all_goals
      first | rcases hx with h | h <;> rw [h] | rcases hz with h | h <;> rw [h]
    all_goals
      first | exact avoid (hxy.trans hy) h₁ h₃ (by decide) | exact avoid hy h₂ h₄ (by decide)

private theorem across_down {e f : Edge} {a i j n : ℕ} (hj : j < n)
    (he : e ∈ across a) (hf : f ∈ down n i j) : Apart e f := by
  have := down_lt i hj
  simp only [across, tie, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases down_shape hf with ⟨hp, _, hx, hy, _⟩ | ⟨hp, _, hx, hy, _⟩ <;>
    rcases he with rfl | rfl <;> simp [Apart, hp] <;> omega

private theorem across_rows {i j k l n : ℕ} {e f : Edge} (hj : j < n) (hl : l < n)
    (h : i + 1 < k) (he : e ∈ down n i j) (hf : f ∈ down n k l) : e.y < f.x := by
  have := (block_lt h hj).trans_le (block_spec k hl).1
  rcases down_shape he with h | h <;> rcases down_shape hf with h' | h' <;> omega

private theorem down_apart {e f : Edge} {i j k l n : ℕ} (hj : j < n) (hl : l < n)
    (he : e ∈ down n i j) (hf : f ∈ down n k l) : Apart e f := by
  by_cases h : e.high = f.high
  · have hp : i % 2 = k % 2 := by
      rcases down_shape he with ⟨p, a, _⟩ | ⟨p, a, _⟩ <;>
        rcases down_shape hf with ⟨q, b, _⟩ | ⟨q, b, _⟩ <;> grind
    rcases lt_trichotomy i k with h' | h' | h'
    · exact Or.inr (Or.inl (across_rows hj hl (by omega) he hf))
    · subst k
      apply same_sum h
      have hsum : block n i j + block n (i + 1) j = block n i l + block n (i + 1) l := by
        have := (column_spec i hj).2.2
        have := (column_spec i hl).2.2
        unfold block
        omega
      rcases down_shape he with ⟨p, _, _, _, a⟩ | ⟨p, _, _, _, a⟩ <;>
        rcases down_shape hf with ⟨q, _, _, _, b⟩ | ⟨q, _, _, _, b⟩ <;>
          omega
    · exact Or.inr (Or.inr (Or.inl (across_rows hl hj (by omega) hf he)))
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h, ?_⟩))))
  rcases down_shape he with ⟨p, _, a, b, _⟩ | ⟨p, _, a, b, _⟩ <;>
    rcases down_shape hf with ⟨q, _, c, d, _⟩ | ⟨q, _, c, d, _⟩ <;>
      first | solve_by_elim | omega | grind

/-- Membership in the array is equivalent to occurrence in a tile or in its right or lower
seam, with the neighboring tile in bounds. -/
theorem mem_board {e : Edge} {m n : ℕ} {bits : List Bool} :
    e ∈ board m n bits ↔ ∃ i < m, ∃ j < n,
      (∃ d ∈ tileEdges (backward i) (mode n bits i j), shift (block n i j) d = e) ∨
      (j + 1 < n ∧ e ∈ across (firstBlock n i j)) ∨ (i + 1 < m ∧ e ∈ down n i j) := by
  simp [board, cell, List.mem_flatMap, List.mem_map, apply_ite (fun l => e ∈ l)]

/-- Any two external chords of the array satisfy `Apart`: distinct chords have separate
endpoints and do not interleave on a common page. -/
theorem board_apart {e f : Edge} {m n : ℕ} {bits : List Bool}
    (he : e ∈ board m n bits) (hf : f ∈ board m n bits) : Apart e f := by
  obtain ⟨i, _, j, hj, he⟩ := mem_board.mp he
  obtain ⟨k, _, l, hl, hf⟩ := mem_board.mp hf
  rcases he with ⟨a, ha, rfl⟩ | ⟨_, ha⟩ | ⟨_, ha⟩ <;>
    rcases hf with ⟨b, hb, rfl⟩ | ⟨_, hb⟩ | ⟨_, hb⟩
  · exact shift_apart hj hl ha hb
  · exact shift_across _ ha hb
  · exact shift_down _ hl ha hb
  · exact (shift_across _ hb ha).symm
  · exact across_apart ha hb
  · exact across_down hl ha hb
  · exact (shift_down _ hj hb ha).symm
  · exact (across_down hj hb ha).symm
  · exact down_apart hj hl ha hb

/-- Every external chord of the array has increasing endpoints at even offsets among `471 * (m
* n)` sites. -/
theorem board_bound {e : Edge} {m n : ℕ} {bits : List Bool} (he : e ∈ board m n bits) :
    Bounded (471 * (m * n)) e := by
  obtain ⟨i, hi, j, hj, he⟩ := mem_board.mp he
  have := block_lt hi hj
  unfold Bounded
  rcases he with ⟨a, ha, rfl⟩ | ⟨h, he⟩ | ⟨h, he⟩
  · have hb := (tile_shape ha).1
    unfold Bounded at hb
    simp only [shift]
    omega
  · have := block_lt hi h
    have := neighbors i h
    simp only [across, tie, List.mem_cons, List.not_mem_nil, or_false] at he
    cases h' : backward i <;> simp [h'] at this <;> rcases he with rfl | rfl <;>
      dsimp only <;> omega
  · have := down_lt i hj
    have := block_lt h hj
    rcases down_shape he with h | h <;> omega

end MetaMathlibExt.Complexity.NPComplete.RayIntersectionClique.Book
