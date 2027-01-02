/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsPlanarCubicHardness.Cubic
import Mathlib.Tactic.IntervalCases

/-!
# Connecting the terminal pairs in a rectangular array

For a pair of columns `c < d`, run a horizontal track in row `c` and vertical tracks up to
that row from both endpoints. Thus each column has just one bend and each row at most two.
All blocks, including the clauses below the array, have twelve vertices.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsPlanarCubic

/-- The six possible cells of the routing array. A turn joins the south side to the named side. -/
inductive Cell
  | vertical | horizontal | turnE | turnW | cross | idle
  deriving DecidableEq

namespace Cell

/-- Underlying internal graph of the cell. -/
def shape : Cell → Shape
  | .idle => .idle
  | .cross => .cross
  | _ => .wire

/-- Southern terminal number, or 12 when absent. -/
def south : Cell → ℕ
  | .horizontal | .idle => 12
  | _ => 3

/-- Northern terminal number, or 12 when absent. -/
def north : Cell → ℕ
  | .vertical => 4
  | .cross => 10
  | _ => 12

/-- Western terminal number, or 12 when absent. -/
def west : Cell → ℕ
  | .horizontal => 3
  | .turnW => 4
  | .cross => 11
  | _ => 12

/-- Eastern terminal number, or 12 when absent. -/
def east : Cell → ℕ
  | .horizontal | .turnE => 4
  | .cross => 9
  | _ => 12

/-- For local indices `i < 12`, the terminals are exactly the present side numbers. -/
theorem sides (a : Cell) {i : ℕ} (hi : i < 12) :
    a.shape.terminal i ↔ i = a.south ∨ i = a.north ∨ i = a.west ∨ i = a.east := by
  have h : ∀ i : Fin 12, a.shape.terminal i ↔
      i.val = a.south ∨ i.val = a.north ∨ i.val = a.west ∨ i.val = a.east := by
    unfold Shape.terminal
    cases a <;> decide
  exact h ⟨i, hi⟩

end Cell

/-- Horizontal offset of a terminal of the clause block. Nonterminals default to zero. -/
def offset (i : ℕ) : ℕ := [0, 0, 3, 4, 0, 2, 0, 1, 0, 0, 0, 5].getD i 0

/-- For `j < 6`, the listed vertex lies in the clause block and is a terminal
with horizontal offset `j`. -/
theorem tip_spec {j : ℕ} (hj : j < 6) :
    tip j < 12 ∧ Shape.clause.terminal (tip j) ∧ offset (tip j) = j := by
  interval_cases j <;> unfold Shape.terminal <;> decide

/-- Every clause terminal `i < 12` is listed at its offset, which is below six. -/
theorem offset_spec {i : ℕ} (hi : i < 12) (ht : Shape.clause.terminal i) :
    offset i < 6 ∧ tip (offset i) = i := by
  interval_cases i <;> first | decide | exact absurd ht (by unfold Shape.terminal; decide)

namespace Triples

/-- The array has one row and one column per physical terminal. -/
def width (t : Triples) : ℕ := 6 * t.count

/-- Turn in row `r` at columns `r` and `mate r` if that pair is increasing.
Other cells carry the active vertical and horizontal tracks, if any. -/
noncomputable def cell (t : Triples) (r c : ℕ) : Cell :=
  if r = c ∧ c < t.mate c then .turnE
  else if r < c ∧ c = t.mate r then .turnW
  else if r < c ∧ r < t.mate c then
    if r < c ∧ c < t.mate r then .cross else .vertical
  else if r < c ∧ c < t.mate r then .horizontal else .idle

variable {t : Triples} {b r c i : ℕ}

/-- For row and column below the array width, the four side tests characterize
active vertical and horizontal tracks, including their turns. -/
theorem active (hr : r < t.width) (hc : c < t.width) :
    ((t.cell r c).south < 12 ↔ r ≤ c ∧ r ≤ t.mate c) ∧
    ((t.cell r c).north < 12 ↔ r < c ∧ r < t.mate c) ∧
    ((t.cell r c).west < 12 ↔ r < c ∧ c ≤ t.mate r) ∧
    ((t.cell r c).east < 12 ↔ r ≤ c ∧ c < t.mate r) := by
  have hc' := mate_spec (t := t) hc
  have hr' := mate_spec (t := t) hr
  have e1 : r = c → t.mate r = t.mate c := congrArg _
  have e2 : c = t.mate r → t.mate c = r := fun h => (congrArg _ h).trans hr'.2.2
  have e3 : r = t.mate c → t.mate r = c := fun h => (congrArg _ h).trans hc'.2.2
  unfold cell
  split_ifs <;> simp only [Cell.south, Cell.north, Cell.west, Cell.east] <;> omega

/-- Sequential block number of an array cell, after the clause blocks. -/
def block (t : Triples) (r c : ℕ) : ℕ := t.count + (r * t.width + c)

/-- Row number of an array block. -/
def row (t : Triples) (b : ℕ) : ℕ := (b - t.count) / t.width

/-- Column number of an array block. -/
def col (t : Triples) (b : ℕ) : ℕ := (b - t.count) % t.width

/-- Destination of the terminal numbered `i` of an array cell. -/
noncomputable def route (t : Triples) (r c i : ℕ) : ℕ × ℕ :=
  let a := t.cell r c
  if i = a.south then
    if r = 0 then (c / 6, tip (c % 6)) else (t.block (r - 1) c, (t.cell (r - 1) c).north)
  else if i = a.north then (t.block (r + 1) c, 3)
  else if i = a.west then (t.block r (c - 1), (t.cell r (c - 1)).east)
  else (t.block r (c + 1), (t.cell r (c + 1)).west)

/-- The clause blocks followed by the square array in row-major order. -/
noncomputable def layout (t : Triples) : Layout where
  size := t.count + t.width * t.width
  shape b := if b < t.count then .clause else (t.cell (t.row b) (t.col b)).shape
  dest b i := if b < t.count then (t.block 0 (6 * b + offset i), 3)
    else t.route (t.row b) (t.col b) i

/-- For row and column below the width, the block is in the array and division
recovers both indices. -/
theorem block_spec (hr : r < t.width) (hc : c < t.width) :
    t.count ≤ t.block r c ∧ t.block r c < t.layout.size ∧
      t.row (t.block r c) = r ∧ t.col (t.block r c) = c := by
  have hm := Nat.mul_le_mul_right t.width hr
  rw [Nat.succ_mul] at hm
  have hd : (r * t.width + c) / t.width = r := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hc, Nat.zero_add]
  change _ ∧ t.block r c < t.count + t.width * t.width ∧ _
  rw [block, row, col, Nat.add_sub_cancel_left, hd, Nat.mul_add_mod_of_lt hc]
  omega

/-- A block below the layout size is a clause or is the block of its recovered
in-range row and column. -/
theorem locate (hb : b < t.layout.size) :
    b < t.count ∨ (t.row b < t.width ∧ t.col b < t.width ∧ t.block (t.row b) (t.col b) = b) := by
  change b < t.count + t.width * t.width at hb
  by_cases he : b < t.count
  · exact .inl he
  have hw : 0 < t.width := by
    by_contra! hh
    rw [Nat.eq_zero_of_le_zero hh, Nat.zero_mul] at hb
    omega
  refine .inr ⟨(Nat.div_lt_iff_lt_mul hw).mpr (by omega), Nat.mod_lt _ hw, ?_⟩
  rw [block, row, col, Nat.mul_comm _ t.width, Nat.div_add_mod, Nat.add_sub_of_le (by omega)]

/-- Every block below the triple count has clause shape. -/
theorem shape_clause (hb : b < t.count) : t.layout.shape b = .clause := by simp [layout, hb]

/-- For row and column below the width, the block has the corresponding cell shape. -/
theorem shape_block (hr : r < t.width) (hc : c < t.width) :
    t.layout.shape (t.block r c) = (t.cell r c).shape := by
  obtain ⟨hl, _, e, g⟩ := block_spec hr hc
  simp [layout, not_lt_of_ge hl, e, g]

private theorem destination (hr : r < t.width) (hc : c < t.width) (i : ℕ) :
    t.layout.dest (t.block r c) i = t.route r c i := by
  obtain ⟨hl, _, e, g⟩ := block_spec hr hc
  simp [layout, not_lt_of_ge hl, e, g]

/-- The three classes of external edges, directed up or right. The two vertices are
given as block and local index, in that order. -/
inductive Seam (t : Triples) : ℕ → ℕ → ℕ → ℕ → Prop
  | base (c : ℕ) (hc : c < t.width) :
      Seam t (c / 6) (tip (c % 6)) (t.block 0 c) 3
  | up (r c : ℕ) (hc : c < t.width) (h : r < c ∧ r < t.mate c) :
      Seam t (t.block r c) (t.cell r c).north (t.block (r + 1) c) 3
  | across (r c : ℕ) (hr : r < t.width) (h : r ≤ c ∧ c < t.mate r) :
      Seam t (t.block r c) (t.cell r c).east (t.block r (c + 1)) (t.cell r (c + 1)).west

/-- For row and column below the width with the row at most the column and its
partner, the south side is local vertex three. -/
theorem south_eq (hr : r < t.width) (hc : c < t.width) (hs : r ≤ c ∧ r ≤ t.mate c) :
    (t.cell r c).south = 3 := by
  have h := (active hr hc).1.mpr hs
  cases he : t.cell r c <;> simp [he, Cell.south] at h ⊢

/-- For any block below the layout size, each terminal `i < 12` is incident to a
directed seam in one orientation or the other. -/
theorem covered (hb : b < t.layout.size) (hi : i < 12) (ht : (t.layout.shape b).terminal i) :
    ∃ d j, t.Seam b i d j ∨ t.Seam d j b i := by
  rcases locate hb with h | ⟨hr, hc, he⟩
  · rw [shape_clause h] at ht
    obtain ⟨hl, he⟩ := offset_spec hi ht
    have hc : 6 * b + offset i < t.width := by unfold width; omega
    have e := Seam.base (t := t) _ hc
    rw [show (6 * b + offset i) / 6 = b by omega,
      show (6 * b + offset i) % 6 = offset i by omega, he] at e
    exact ⟨_, _, .inl e⟩
  · generalize t.row b = r at hr he
    generalize t.col b = c at hc he
    subst b
    rw [shape_block hr hc, Cell.sides _ hi] at ht
    obtain ⟨s, n, w, e⟩ := active hr hc
    rcases ht with rfl | rfl | rfl | rfl
    · have g := s.mp hi
      rw [south_eq hr hc g]
      cases r with
      | zero => exact ⟨_, _, .inr (.base c hc)⟩
      | succ r => exact ⟨_, _, .inr (.up r c hc g)⟩
    · exact ⟨_, _, .inl (.up r c hc (n.mp hi))⟩
    · obtain ⟨hl, hh⟩ := w.mp hi
      cases c with
      | zero => omega
      | succ c => exact ⟨_, _, .inr (.across r c hr ⟨by omega, hh⟩)⟩
    · exact ⟨_, _, .inl (.across r c hr (e.mp hi))⟩

/-- Each seam connects different in-range blocks at reciprocal terminals. -/
theorem Seam.spec {d j : ℕ} (h : t.Seam b i d j) :
    b < t.layout.size ∧ d < t.layout.size ∧ b ≠ d ∧
    i < 12 ∧ j < 12 ∧ (t.layout.shape b).terminal i ∧ (t.layout.shape d).terminal j ∧
    t.layout.dest b i = (d, j) ∧ t.layout.dest d j = (b, i) := by
  cases h with
  | base c hc =>
    have hb : c / 6 < t.count := by unfold width at hc; omega
    have h0 : 0 < t.width := by omega
    obtain ⟨lo, hi, _⟩ := block_spec h0 hc
    obtain ⟨ht, he, hoff⟩ := tip_spec (show c % 6 < 6 by omega)
    have e := south_eq h0 hc ⟨by omega, by omega⟩
    rw [shape_clause hb, shape_block h0 hc, destination h0 hc]
    refine ⟨by omega, hi, by omega, ht, by decide, he, (Cell.sides _ (by decide)).mpr
      (.inl e.symm), ?_, ?_⟩
    · simp [layout, hb, hoff, Nat.div_add_mod]
    simp [route, e]
  | up r c hc h =>
    have hr : r < t.width := by omega
    have hr' : r + 1 < t.width := by omega
    have hn := (active hr hc).2.1.mpr h
    have hs := south_eq hr' hc h
    have hn' : (t.cell r c).north ≠ (t.cell r c).south := by
      cases he : t.cell r c <;> simp [he, Cell.north, Cell.south] at hn ⊢
    have hd : t.block r c ≠ t.block (r + 1) c := by
      intro eq
      have e := congrArg t.row eq
      rw [(block_spec hr hc).2.2.1, (block_spec hr' hc).2.2.1] at e
      omega
    rw [shape_block hr hc, shape_block hr' hc, destination hr hc, destination hr' hc]
    exact ⟨(block_spec hr hc).2.1, (block_spec hr' hc).2.1, hd, hn, by decide,
      (Cell.sides _ hn).mpr (.inr (.inl rfl)),
      (Cell.sides _ (by decide)).mpr (.inl hs.symm), by simp [route, hn'], by simp [route, hs]⟩
  | across r c hr h =>
    have hd : t.mate r < t.width := (mate_spec (t := t) hr).1
    have hc : c < t.width := by omega
    have hc' : c + 1 < t.width := by omega
    have he := (active hr hc).2.2.2.mpr h
    have hw := (active hr hc').2.2.1.mpr ⟨by omega, h.2⟩
    have e : (t.cell r c).east ≠ (t.cell r c).south ∧
        (t.cell r c).east ≠ (t.cell r c).north ∧ (t.cell r c).east ≠ (t.cell r c).west := by
      cases hd : t.cell r c <;> simp [hd, Cell.east, Cell.west, Cell.south, Cell.north] at he ⊢
    have w : (t.cell r (c + 1)).west ≠ (t.cell r (c + 1)).south ∧
        (t.cell r (c + 1)).west ≠ (t.cell r (c + 1)).north := by
      cases hd : t.cell r (c + 1) <;> simp [hd, Cell.west, Cell.south, Cell.north] at hw ⊢
    have ne : t.block r c ≠ t.block r (c + 1) := by unfold block; omega
    rw [shape_block hr hc, shape_block hr hc', destination hr hc, destination hr hc']
    exact ⟨(block_spec hr hc).2.1, (block_spec hr hc').2.1, ne, he, hw,
      (Cell.sides _ he).mpr (.inr (.inr (.inr rfl))),
      (Cell.sides _ hw).mpr (.inr (.inr (.inl rfl))),
      by simp [route, e.1, e.2.1, e.2.2], by simp [route, w.1, w.2]⟩

/-- For any nonempty table, the layout pairs every terminal with a terminal in another block. -/
theorem wired (hp : 0 < t.count) : t.layout.Wired := by
  refine ⟨by change 0 < t.count + t.width * t.width; omega, ?_⟩
  intro b hb i hi ht
  obtain ⟨d, j, he | he⟩ := covered hb hi ht
  · obtain ⟨_, hd, ne, _, hj, _, ht', e, e'⟩ := he.spec
    rw [e]
    exact ⟨hd, hj, ne.symm, ht', e'⟩
  obtain ⟨hd, _, ne, hj, _, ht', _, e', e⟩ := he.spec
  rw [e]
  exact ⟨hd, hj, ne, ht', e'⟩

end Triples
end MetaMathlibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsPlanarCubic
