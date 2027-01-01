/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RightTrominoTilingDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.ExactCoverBy3SetsSatDecPolyManyOneRedExactCoverBy3Sets
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Data.Nat.Count
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# SAT reduces to TILING A REGION WITH RIGHT TROMINOES

This module proves `satDec_polyManyOneRed_rightTrominoTiling`: SAT reduces to TILING A REGION WITH
RIGHT TROMINOES.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RightTrominoTiling

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding
open ExactCoverBy3Sets (ExactCoverBy3SetsInstance ExactCoverBy3SetsFeasible exactCoverBy3SetsDec)

-- The reduction starts from EXACT COVER BY 3-SETS, to which SAT reduces by
-- `ExactCoverBy3Sets.satDec_polyManyOneRed_exactCoverBy3Sets`. Its instances are a number `q` and a
-- list of three-element subsets of `{0, …, 3 q - 1}`.
--
-- The lines `x = 6 c` and `y = 6 r` cut the region into squares of `7 × 7` cells that overlap in
-- their sides. A right tromino lies in a `2 × 2` block, so in exactly one square. On the lines the
-- region has only *ports*, cells in the middle of a side of a square, and the tiles of a square
-- cover its inner cells and some of its ports. The *signal* of a port is true when a tile of the
-- square to its west or to its south covers it.
--
-- In these squares `o` is a port and `#` an inner cell:
--
--    cross      wire       merge      turnE      tee        turnW
--   ...o...    .......    .......    ...o...    ...o...    ...o...
--   ...##..    .......    .......    ...##..    ..##...    ..##...
--   .#.#...    .......    .......    ....##.    ..#....    .##....
--   o#####o    o#####o    o#.#.#o    .....#o    o#####o    o#.....
--   ...#.#.    .#.#.#.    .#####.    .......    .#.###.    .......
--   ..##...    .......    ..##...    .......    .......    .......
--   ...o...    .......    ...o...    .......    .......    .......
--
-- * In `cross` the signals from the west and from the south go on to the east and to the north.
-- * In `wire` the signal from the west goes on to the east.
-- * In `merge` at most one of the signals from the west and from the south is true, and the signal
--   to the east is true when one of them is.
-- * In `turnE`, `tee` and `turnW`, side by side, the three signals to the north are equal.
-- * A `stop` square has only a port to the west, whose signal has to be true, and no other cell.
--
-- The set at position `j` of the list has the columns `3 j`, `3 j + 1` and `3 j + 2`, one for each
-- element. They start in row `0`, in the squares `turnE`, `tee` and `turnW`, and their signal says
-- whether the set is chosen. The element `i` has the row `i + 1`. A column runs north through
-- `cross` squares and ends in a `merge` square in the row of its element; the squares north of that
-- one are `wire`. The signal of a row is false at its west end, where no tile can come from the
-- outside, and has to be true at its east end, in a `stop` square. So exactly one chosen set
-- contains the element of the row.

/-! ### Tilings as sets of tiles -/

private abbrev Cell := ℕ × ℕ

-- The number of the missing corner and the lower left cell of the `2 × 2` block.
private abbrev Tile := Fin 4 × Cell

private def cells (t : Tile) : List Cell :=
  [(t.2.1, t.2.2), (t.2.1 + 1, t.2.2), (t.2.1, t.2.2 + 1), (t.2.1 + 1, t.2.2 + 1)].eraseIdx t.1

private theorem mem_cells {z : Cell} {t : Tile} :
    z ∈ cells t ↔ t.2.1 ≤ z.1 ∧ z.1 ≤ t.2.1 + 1 ∧ t.2.2 ≤ z.2 ∧ z.2 ≤ t.2.2 + 1 ∧
      z.1 - t.2.1 + 2 * (z.2 - t.2.2) ≠ t.1 := by
  obtain ⟨o, x, y⟩ := t
  obtain ⟨a, b⟩ := z
  fin_cases o <;> simp [cells] <;> omega

private theorem mem_cells_add {a b x y : ℕ} {t : Tile} :
    (a + x, b + y) ∈ cells (t.1, (a + t.2.1, b + t.2.2)) ↔ (x, y) ∈ cells t := by
  simp only [mem_cells]
  omega

private theorem nodup_cells (t : Tile) : (cells t).Nodup := by
  obtain ⟨o, x, y⟩ := t
  fin_cases o <;> simp [cells]

-- The tiles in `S` cover every cell of `R` exactly once, and no other cell.
private def Tiling (S : Tile → Prop) (R : Cell → Prop) : Prop :=
  (∀ t, S t → ∀ z ∈ cells t, R z) ∧ ∀ z, R z → ∃! t, S t ∧ z ∈ cells t

private theorem Tiling.eq {S : Tile → Prop} {R : Cell → Prop} (h : Tiling S R) {t u : Tile}
    (ht : S t) (hu : S u) {z : Cell} (hzt : z ∈ cells t) (hzu : z ∈ cells u) : t = u :=
  (h.2 z (h.1 t ht z hzt)).unique ⟨ht, hzt⟩ ⟨hu, hzu⟩

private theorem feasible_iff {l : List Cell} (hl : l.Nodup) :
    RightTrominoTilingFeasible l ↔ ∃ S, Tiling S (· ∈ l) := by
  classical
  simp only [rightTrominoTilingFeasible_iff, trominoCells_eq, blockCells_eq]
  change (∃ ts : List Tile, (ts.flatMap cells).Perm l) ↔ _
  constructor
  · rintro ⟨ts, h⟩
    have hd := (List.nodup_flatMap.mp (h.nodup_iff.mpr hl)).2
    refine ⟨(· ∈ ts), fun t ht z hz => h.subset (List.mem_flatMap.mpr ⟨t, ht, hz⟩), fun z hz => ?_⟩
    obtain ⟨t, ht, hzt⟩ := List.mem_flatMap.mp (h.symm.subset hz)
    refine ⟨t, ⟨ht, hzt⟩, fun u ⟨hu, hzu⟩ => ?_⟩
    have : Std.Symm (Function.onFun List.Disjoint cells) := ⟨fun _ _ h => h.symm⟩
    by_contra hne
    exact hd.forall hu ht hne hzu hzt
  · rintro ⟨S, hS⟩
    choose! f hf using fun z hz => (hS.2 z hz).exists
    have hmem : ∀ t ∈ (l.map f).dedup, S t := by
      intro t ht
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp (List.mem_dedup.mp ht)
      exact (hf z hz).1
    refine ⟨(l.map f).dedup, (List.perm_ext_iff_of_nodup (List.nodup_flatMap.mpr
      ⟨fun t _ => nodup_cells t, (List.nodup_dedup _).imp_of_mem fun ht hu hne z hzt hzu =>
        hne (hS.eq (hmem _ ht) (hmem _ hu) hzt hzu)⟩) hl).mpr fun z => ?_⟩
    rw [List.mem_flatMap]
    exact ⟨fun ⟨t, ht, hz⟩ => hS.1 t (hmem t ht) z hz, fun hz =>
      ⟨f z, List.mem_dedup.mpr (List.mem_map_of_mem hz), (hf z hz).2⟩⟩

/-! ### Searching for a tiling of a small region -/

-- Can the listed cells be tiled? Try each tile that covers the first cell, in at most `n` rounds.
private def solve : ℕ → List Cell → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | n + 1, z :: l =>
    [(z.1, z.2), (z.1 - 1, z.2), (z.1, z.2 - 1), (z.1 - 1, z.2 - 1)].any fun p =>
      [(0 : Fin 4), 1, 2, 3].any fun o =>
        decide (z ∈ cells (o, p) ∧ ∀ u ∈ cells (o, p), u ∈ z :: l) &&
          solve n ((z :: l).filter (· ∉ cells (o, p)))

private theorem solve_iff : ∀ (n : ℕ) (l : List Cell), l.length ≤ n →
    (solve n l = true ↔ ∃ S, Tiling S (· ∈ l))
  | n, [], _ => by
    cases n <;> simp only [solve, true_iff] <;> exact ⟨fun _ => False, by simp [Tiling]⟩
  | n + 1, z :: l, hn => by
    have ih (t : Tile) (hz : z ∈ cells t) :=
      solve_iff n ((z :: l).filter (· ∉ cells t)) (by
        have h := (List.length_filter_lt_length_iff_exists (p := (· ∉ cells t))
          (l := z :: l)).mpr ⟨z, List.mem_cons_self, by simpa using hz⟩
        rw [List.length_cons] at hn h
        omega)
    simp only [List.mem_filter, decide_eq_true_eq] at ih
    simp only [solve, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨p, -, o, -, ⟨hz, hs⟩, h⟩
      obtain ⟨S, hS⟩ := (ih _ hz).mp h
      refine ⟨fun t => t = (o, p) ∨ S t, ?_, fun u hu => ?_⟩
      · rintro t (rfl | ht) u hu
        · exact hs u hu
        · exact (hS.1 t ht u hu).1
      · by_cases hup : u ∈ cells (o, p)
        · refine ⟨(o, p), ⟨.inl rfl, hup⟩, ?_⟩
          rintro t ⟨rfl | ht, htu⟩
          · rfl
          · exact absurd hup (hS.1 t ht u htu).2
        · obtain ⟨t, ht, htu⟩ := hS.2 u ⟨hu, hup⟩
          refine ⟨t, ⟨.inr ht.1, ht.2⟩, ?_⟩
          rintro t' ⟨rfl | ht', htu'⟩
          · exact absurd htu' hup
          · exact htu _ ⟨ht', htu'⟩
    · rintro ⟨S, hS⟩
      obtain ⟨⟨o, p⟩, ⟨ht, hz⟩, -⟩ := hS.2 z List.mem_cons_self
      refine ⟨p, ?_, o, by fin_cases o <;> simp, ⟨hz, hS.1 _ ht⟩, (ih _ hz).mpr
        ⟨fun t => S t ∧ t ≠ (o, p), fun t ht' u hu => ?_, fun u hu => ?_⟩⟩
      · have := mem_cells.mp hz
        simp only [List.mem_cons, Prod.ext_iff, List.not_mem_nil, or_false]
        dsimp only at this
        omega
      · exact ⟨hS.1 t ht'.1 u hu, fun hu' => ht'.2 (hS.eq ht'.1 ht hu hu')⟩
      · obtain ⟨t, ht', htu⟩ := hS.2 u hu.1
        exact ⟨t, ⟨⟨ht'.1, fun he => hu.2 (he ▸ ht'.2)⟩, ht'.2⟩, fun t' h => htu t' ⟨h.1.1, h.2⟩⟩

/-! ### The squares -/

-- The kinds of squares. A `blank` square has no cell.
private inductive Kind
  | cross | wire | merge | turnE | tee | turnW | stop | blank

private def inner : Kind → List Cell
  | .cross => [(3, 5), (4, 5), (1, 4), (3, 4), (1, 3), (2, 3), (3, 3), (4, 3), (5, 3), (3, 2),
      (5, 2), (2, 1), (3, 1)]
  | .wire => [(1, 3), (2, 3), (3, 3), (4, 3), (5, 3), (1, 2), (3, 2), (5, 2)]
  | .merge => [(1, 3), (3, 3), (5, 3), (1, 2), (2, 2), (3, 2), (4, 2), (5, 2), (2, 1), (3, 1)]
  | .turnE => [(3, 5), (4, 5), (4, 4), (5, 4), (5, 3)]
  | .tee => [(2, 5), (3, 5), (2, 4), (1, 3), (2, 3), (3, 3), (4, 3), (5, 3), (1, 2), (3, 2),
      (4, 2), (5, 2)]
  | .turnW => [(2, 5), (3, 5), (1, 4), (2, 4), (1, 3)]
  | .stop | .blank => []

-- Does the square have a port in its west side?
private def hasWest (k : Kind) : Bool := !k matches .turnE | .blank

-- Does the square have a port in its south side?
private def hasSouth (k : Kind) : Bool := k matches .cross | .merge

-- The cells `l` with the ports to the west, east, south and north that the flags select.
private def withPorts (l : List Cell) (w e s n : Bool) : List Cell :=
  l ++ (if w then [(0, 3)] else []) ++ (if e then [(6, 3)] else []) ++
    (if s then [(3, 0)] else []) ++ if n then [(3, 6)] else []

-- The cells that a square adds to the region: the ports to the east and to the north belong to the
-- next squares.
private def own (k : Kind) : List Cell := withPorts (inner k) (hasWest k) false (hasSouth k) false

-- The cells that the tiles of a square cover when the signals at its ports are `h` to the west,
-- `h'` to the east, `v` to the south and `v'` to the north.
private def covered (k : Kind) (h h' v v' : Bool) : List Cell :=
  withPorts (inner k) (hasWest k && !h) h' (hasSouth k && !v) v'

-- The signals that a square allows.
private def Rule (h h' v v' : Bool) : Kind → Prop
  | .cross => h' = h ∧ v' = v
  | .wire => h' = h ∧ v = false ∧ v' = false
  | .merge => h' = (h || v) ∧ (h && v) = false ∧ v' = false
  | .turnE => h = false ∧ v = false ∧ v' = !h'
  | .tee => h' = (!h) ∧ v = false ∧ v' = h'
  | .turnW => h' = false ∧ v = false ∧ v' = h
  | .stop => h = true ∧ h' = false ∧ v = false ∧ v' = false
  | .blank => h = false ∧ h' = false ∧ v = false ∧ v' = false

-- Checked for each kind of square and all signals.
private theorem solve_covered (k : Kind) : ∀ h h' v v', Rule h h' v v' k ↔
    (h = true → hasWest k = true) ∧ (v = true → hasSouth k = true) ∧
      solve 17 (covered k h h' v v') = true := by
  cases k <;> simp only [Rule] <;> decide +kernel

private theorem rule_iff {k : Kind} {h h' v v' : Bool} : Rule h h' v v' k ↔
    (h = true → hasWest k = true) ∧ (v = true → hasSouth k = true) ∧
      ∃ S, Tiling S (· ∈ covered k h h' v v') := by
  rw [solve_covered, solve_iff]
  revert h h' v v'
  cases k <;> decide

private theorem inner_bounds {k : Kind} :
    ∀ u ∈ inner k, 1 ≤ u.1 ∧ u.1 ≤ 5 ∧ 1 ≤ u.2 ∧ u.2 ≤ 5 := by
  cases k <;> decide

private theorem mem_withPorts {l : List Cell} {w e s n : Bool} {u : Cell} :
    u ∈ withPorts l w e s n ↔ u ∈ l ∨ (w = true ∧ u = (0, 3)) ∨ (e = true ∧ u = (6, 3)) ∨
      (s = true ∧ u = (3, 0)) ∨ (n = true ∧ u = (3, 6)) := by
  cases w <;> cases e <;> cases s <;> cases n <;> simp [withPorts]

private theorem mem_own {k : Kind} {u : Cell} : u ∈ own k ↔ u ∈ inner k ∨
    (hasWest k = true ∧ u = (0, 3)) ∨ (hasSouth k = true ∧ u = (3, 0)) := by
  simp [own, mem_withPorts]

/-! ### Boards -/

-- The region of a board, which has a square in each column `c` and each row `r`.
private def Region (b : ℕ → ℕ → Kind) (z : Cell) : Prop :=
  ∃ c r, ∃ u ∈ own (b c r), z = (6 * c + u.1, 6 * r + u.2)

-- Signals `h c r` at the west side and `v c r` at the south side of each square, false at the
-- border of the board and allowed in each square.
private def Signals (b : ℕ → ℕ → Kind) (h v : ℕ → ℕ → Bool) : Prop :=
  (∀ r, h 0 r = false) ∧ (∀ c, v c 0 = false) ∧
    ∀ c r, Rule (h c r) (h (c + 1) r) (v c r) (v c (r + 1)) (b c r)

-- The cells of the region in the square in column `c` and row `r`, its four sides included.
private theorem region_iff {b : ℕ → ℕ → Kind} {c r x y : ℕ} (hx : x ≤ 6) (hy : y ≤ 6) :
    Region b (6 * c + x, 6 * r + y) ↔ (x, y) ∈ withPorts (inner (b c r)) (hasWest (b c r))
      (hasWest (b (c + 1) r)) (hasSouth (b c r)) (hasSouth (b c (r + 1))) := by
  rw [mem_withPorts]
  constructor
  · rintro ⟨c', r', ⟨x', y'⟩, hu, he⟩
    simp only [Prod.mk.injEq] at he ⊢
    rcases mem_own.mp hu with hu | ⟨hp, hu⟩ | ⟨hp, hu⟩
    · have := inner_bounds _ hu
      dsimp only at this
      obtain rfl : c' = c := by omega
      obtain rfl : r' = r := by omega
      obtain rfl : x' = x := by omega
      obtain rfl : y' = y := by omega
      exact .inl hu
    · rw [Prod.mk.injEq] at hu
      obtain rfl : r' = r := by omega
      obtain rfl | rfl : c' = c ∨ c' = c + 1 := by omega
      · exact .inr (.inl ⟨hp, by omega⟩)
      · exact .inr (.inr (.inl ⟨hp, by omega⟩))
    · rw [Prod.mk.injEq] at hu
      obtain rfl : c' = c := by omega
      obtain rfl | rfl : r' = r ∨ r' = r + 1 := by omega
      · exact .inr (.inr (.inr (.inl ⟨hp, by omega⟩)))
      · exact .inr (.inr (.inr (.inr ⟨hp, by omega⟩)))
  · rintro (hu | ⟨hp, he⟩ | ⟨hp, he⟩ | ⟨hp, he⟩ | ⟨hp, he⟩)
    · exact ⟨c, r, _, mem_own.mpr (.inl hu), rfl⟩
    · exact ⟨c, r, _, mem_own.mpr (.inr (.inl ⟨hp, he⟩)), rfl⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact ⟨c + 1, r, _, mem_own.mpr (.inr (.inl ⟨hp, rfl⟩)), rfl⟩
    · exact ⟨c, r, _, mem_own.mpr (.inr (.inr ⟨hp, he⟩)), rfl⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact ⟨c, r + 1, _, mem_own.mpr (.inr (.inr ⟨hp, rfl⟩)), rfl⟩

-- The cells that the tiles of the square in column `c` and row `r` cover.
private def share (b : ℕ → ℕ → Kind) (h v : ℕ → ℕ → Bool) (c r : ℕ) : List Cell :=
  covered (b c r) (h c r) (h (c + 1) r) (v c r) (v c (r + 1))

private theorem mem_share {b : ℕ → ℕ → Kind} {h v : ℕ → ℕ → Bool} {c r : ℕ} {u : Cell} :
    u ∈ share b h v c r ↔ u ∈ inner (b c r) ∨
      ((hasWest (b c r) = true ∧ h c r = false) ∧ u = (0, 3)) ∨ (h (c + 1) r = true ∧ u = (6, 3)) ∨
      ((hasSouth (b c r) = true ∧ v c r = false) ∧ u = (3, 0)) ∨
      (v c (r + 1) = true ∧ u = (3, 6)) := by
  simp only [share, covered, mem_withPorts, Bool.and_eq_true, Bool.not_eq_true']

-- The shares of the squares, moved to their places, partition the region.
section Share

variable {b : ℕ → ℕ → Kind} {h v : ℕ → ℕ → Bool}

private theorem region_of_mem_share (hh : ∀ c r, h c r = true → hasWest (b c r) = true)
    (hv : ∀ c r, v c r = true → hasSouth (b c r) = true) {c r : ℕ} {u : Cell}
    (hu : u ∈ share b h v c r) : Region b (6 * c + u.1, 6 * r + u.2) := by
  rw [mem_share] at hu
  have hb : u.1 ≤ 6 ∧ u.2 ≤ 6 := by
    rcases hu with hu | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
    · have := inner_bounds _ hu
      omega
    all_goals decide
  rw [region_iff hb.1 hb.2, mem_withPorts]
  exact hu.imp id (Or.imp (And.imp_left And.left) (Or.imp (And.imp_left (hh _ _))
    (Or.imp (And.imp_left And.left) (And.imp_left (hv _ _)))))

private theorem mem_share_of_region (hh : ∀ r, h 0 r = false) (hv : ∀ c, v c 0 = false) {z : Cell}
    (hz : Region b z) : ∃ c r, ∃ u ∈ share b h v c r, z = (6 * c + u.1, 6 * r + u.2) := by
  obtain ⟨c, r, u, hu, rfl⟩ := hz
  simp only [mem_share]
  rcases mem_own.mp hu with hu | ⟨hp, rfl⟩ | ⟨hp, rfl⟩
  · exact ⟨c, r, u, .inl hu, rfl⟩
  · cases hs : h c r with
    | false => exact ⟨c, r, _, .inr (.inl ⟨⟨hp, hs⟩, rfl⟩), rfl⟩
    | true =>
      cases c with
      | zero => simp [hh] at hs
      | succ c => exact ⟨c, r, _, .inr (.inr (.inl ⟨hs, rfl⟩)), rfl⟩
  · cases hs : v c r with
    | false => exact ⟨c, r, _, .inr (.inr (.inr (.inl ⟨⟨hp, hs⟩, rfl⟩))), rfl⟩
    | true =>
      cases r with
      | zero => simp [hv] at hs
      | succ r => exact ⟨c, r, _, .inr (.inr (.inr (.inr ⟨hs, rfl⟩))), rfl⟩

private theorem share_unique {c r c' r' : ℕ} {u u' : Cell} (hu : u ∈ share b h v c r)
    (hu' : u' ∈ share b h v c' r') (h₁ : 6 * c + u.1 = 6 * c' + u'.1)
    (h₂ : 6 * r + u.2 = 6 * r' + u'.2) : c = c' ∧ r = r' ∧ u = u' := by
  obtain ⟨x, y⟩ := u
  obtain ⟨x', y'⟩ := u'
  have e₁ := inner_bounds (k := b c r) (x, y)
  have e₂ := inner_bounds (k := b c' r') (x', y')
  rw [mem_share] at hu hu'
  simp only [Prod.mk.injEq] at *
  by_cases hc : c = c' ∧ r = r'
  · omega
  exfalso
  rcases hu with hu | hu | hu | hu | hu <;> rcases hu' with hu' | hu' | hu' | hu' | hu' <;>
    first
    | (have := e₁ hu; have := e₂ hu'; omega)
    | (have := e₁ hu; omega)
    | (have := e₂ hu'; omega)
    | omega
    | (obtain rfl : c = c' + 1 := by omega
       obtain rfl : r = r' := by omega
       simp [hu.1.2] at hu')
    | (obtain rfl : c' = c + 1 := by omega
       obtain rfl : r = r' := by omega
       simp [hu'.1.2] at hu)
    | (obtain rfl : c = c' := by omega
       obtain rfl : r = r' + 1 := by omega
       simp [hu.1.2] at hu')
    | (obtain rfl : c = c' := by omega
       obtain rfl : r' = r + 1 := by omega
       simp [hu'.1.2] at hu)

end Share

private theorem tiling_of_signals {b : ℕ → ℕ → Kind} {h v : ℕ → ℕ → Bool} (hs : Signals b h v) :
    ∃ S, Tiling S (Region b) := by
  choose hh hv L hL using fun c r => rule_iff.mp (hs.2.2 c r)
  refine ⟨fun t => ∃ c r u, L c r u ∧ t = (u.1, (6 * c + u.2.1, 6 * r + u.2.2)), ?_, fun z hz => ?_⟩
  · rintro _ ⟨c, r, u, hu, rfl⟩ ⟨x, y⟩ hz
    have hb := mem_cells.mp hz
    dsimp only at hb
    obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le (show 6 * c ≤ x by omega)
    obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le (show 6 * r ≤ y by omega)
    exact region_of_mem_share hh hv ((hL c r).1 u hu _ (mem_cells_add.mp hz))
  · obtain ⟨c, r, u, hu, rfl⟩ := mem_share_of_region hs.1 hs.2.1 hz
    obtain ⟨t, ⟨ht, hut⟩, htu⟩ := (hL c r).2 u hu
    refine ⟨_, ⟨⟨c, r, t, ht, rfl⟩, mem_cells_add.mpr hut⟩, ?_⟩
    rintro _ ⟨⟨c', r', t', ht', rfl⟩, hz'⟩
    have hb := mem_cells.mp hz'
    dsimp only at hb
    obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le (show 6 * c' ≤ 6 * c + u.1 by omega)
    obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_le (show 6 * r' ≤ 6 * r + u.2 by omega)
    rw [hx, hy, mem_cells_add] at hz'
    obtain ⟨rfl, rfl, rfl⟩ := share_unique hu ((hL c' r').1 t' ht' _ hz') hx hy
    rw [htu t' ⟨ht', hz'⟩]

private theorem signals_of_tiling {b : ℕ → ℕ → Kind} {S : Tile → Prop} (hS : Tiling S (Region b)) :
    ∃ h v, Signals b h v := by
  classical
  -- Is the port covered by a tile from the west, or from the south?
  let h (c r : ℕ) : Bool := decide (∃ t, S t ∧ (6 * c, 6 * r + 3) ∈ cells t ∧ t.2.1 < 6 * c)
  let v (c r : ℕ) : Bool := decide (∃ t, S t ∧ (6 * c + 3, 6 * r) ∈ cells t ∧ t.2.2 < 6 * r)
  have hh (c r : ℕ) (hc : h c r = true) : hasWest (b c r) = true := by
    obtain ⟨t, ht, hz, -⟩ := of_decide_eq_true hc
    have := (region_iff (x := 0) (y := 3) (by omega) (by omega)).mp (hS.1 t ht _ hz)
    simpa [mem_withPorts, mt (inner_bounds (k := b c r) (0, 3))] using this
  have hv (c r : ℕ) (hc : v c r = true) : hasSouth (b c r) = true := by
    obtain ⟨t, ht, hz, -⟩ := of_decide_eq_true hc
    have := (region_iff (x := 3) (y := 0) (by omega) (by omega)).mp (hS.1 t ht _ hz)
    simpa [mem_withPorts, mt (inner_bounds (k := b c r) (3, 0))] using this
  -- The tiles in a square cover cells of its share.
  have key {c r : ℕ} {t : Tile} (hx : t.2.1 < 6) (hy : t.2.2 < 6)
      (ht : S (t.1, (6 * c + t.2.1, 6 * r + t.2.2))) {u : Cell} (hu : u ∈ cells t) :
      u ∈ share b h v c r := by
    obtain ⟨x, y⟩ := u
    have hz := mem_cells_add (a := 6 * c) (b := 6 * r) |>.mpr hu
    have hb := mem_cells.mp hu
    dsimp only at hb
    have inside {t' : Tile} (ht' : S t') (hz' : (6 * c + x, 6 * r + y) ∈ cells t') :
        ¬ t'.2.1 < 6 * c ∧ ¬ t'.2.2 < 6 * r := by
      rw [hS.eq ht' ht hz' hz]
      exact ⟨by simp, by simp⟩
    rw [mem_share]
    rcases mem_withPorts.mp ((region_iff (by omega) (by omega)).mp (hS.1 _ ht _ hz)) with
      hp | ⟨hp, he⟩ | ⟨-, he⟩ | ⟨hp, he⟩ | ⟨-, he⟩
    · exact .inl hp
    all_goals obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    · exact .inr (.inl
        ⟨⟨hp, decide_eq_false fun ⟨t', ht', hz', hlt⟩ => (inside ht' hz').1 hlt⟩, rfl⟩)
    · exact .inr (.inr (.inl ⟨decide_eq_true ⟨_, ht, hz, by dsimp only; omega⟩, rfl⟩))
    · exact .inr (.inr (.inr (.inl
        ⟨⟨hp, decide_eq_false fun ⟨t', ht', hz', hlt⟩ => (inside ht' hz').2 hlt⟩, rfl⟩)))
    · exact .inr (.inr (.inr (.inr ⟨decide_eq_true ⟨_, ht, hz, by dsimp only; omega⟩, rfl⟩)))
  refine ⟨h, v, fun r => by simp [h], fun c => by simp [v], fun c r => rule_iff.mpr ⟨hh c r, hv c r,
    fun t => t.2.1 < 6 ∧ t.2.2 < 6 ∧ S (t.1, (6 * c + t.2.1, 6 * r + t.2.2)),
    fun t ht u hu => key ht.1 ht.2.1 ht.2.2 hu, fun u hu => ?_⟩⟩
  obtain ⟨⟨o, x', y'⟩, ⟨ht, hz⟩, hun⟩ := hS.2 _ (region_of_mem_share hh hv hu)
  obtain ⟨c', p, hp, rfl⟩ : ∃ c' p, p < 6 ∧ x' = 6 * c' + p :=
    ⟨x' / 6, x' % 6, Nat.mod_lt _ (by omega), (Nat.div_add_mod _ _).symm⟩
  obtain ⟨r', q, hq, rfl⟩ : ∃ r' q, q < 6 ∧ y' = 6 * r' + q :=
    ⟨y' / 6, y' % 6, Nat.mod_lt _ (by omega), (Nat.div_add_mod _ _).symm⟩
  have hb := mem_cells.mp hz
  dsimp only at hb
  obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le (show 6 * c' ≤ 6 * c + u.1 by omega)
  obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_le (show 6 * r' ≤ 6 * r + u.2 by omega)
  rw [hx, hy] at hz
  have hz' := mem_cells_add (t := (o, p, q)) |>.mp hz
  obtain ⟨rfl, rfl, rfl⟩ := share_unique hu (key (t := (o, p, q)) hp hq ht hz') hx hy
  refine ⟨(o, p, q), ⟨⟨hp, hq, ht⟩, hz'⟩, ?_⟩
  rintro ⟨o', p', q'⟩ ⟨⟨-, -, ht'⟩, hz''⟩
  have := hun _ ⟨ht', mem_cells_add.mpr hz''⟩
  simp only [Prod.mk.injEq] at this ⊢
  omega

/-! ### The layout -/

-- The square in column `c` and row `r` when the element of the column is `a`.
private def column (a c r : ℕ) : Kind :=
  if r = 0 then if c % 3 = 0 then .turnE else if c % 3 = 1 then .tee else .turnW
  else if r < a + 1 then .cross else if r = a + 1 then .merge else .wire

-- The board of `n` elements and `m` columns, with the element `a c` in column `c`.
private def board (n m : ℕ) (a : ℕ → ℕ) (c r : ℕ) : Kind :=
  if n < r then .blank else if c < m then column (a c) c r
  else if c = m ∧ r ≠ 0 then .stop else .blank

section Layout

variable {n m : ℕ} {a : ℕ → ℕ}

private theorem board_cross {c r : ℕ} (hc : c < m) (ha : a c < n) (h₀ : r ≠ 0) (hr : r ≤ a c) :
    board n m a c r = .cross := by
  simp [board, column, hc, h₀, show r < a c + 1 by omega, show ¬ n < r by omega]

private theorem board_merge {c : ℕ} (hc : c < m) (ha : a c < n) :
    board n m a c (a c + 1) = .merge := by
  simp [board, column, hc, show ¬ n < a c + 1 by omega]

private theorem board_wire {c r : ℕ} (hc : c < m) (ha : a c + 1 < r) (hr : r ≤ n) :
    board n m a c r = .wire := by
  simp [board, column, hc, show ¬ n < r by omega, show r ≠ 0 by omega,
    show ¬ r < a c + 1 by omega, show r ≠ a c + 1 by omega]

private theorem board_stop {r : ℕ} (h₀ : r ≠ 0) (hr : r ≤ n) : board n m a m r = .stop := by
  simp [board, h₀, show ¬ n < r by omega]

private theorem count_eq_one_iff (p : ℕ → Prop) [DecidablePred p] :
    Nat.count p m = 1 ↔ ∃! c, c < m ∧ p c := by
  rw [Nat.count_eq_card_filter_range, Finset.card_eq_one_iff_existsUnique]
  simp only [Finset.mem_filter, Finset.mem_range]

private theorem exists_of_signals (hm : 3 ∣ m) (ha : ∀ c < m, a c < n) {h v : ℕ → ℕ → Bool}
    (hs : Signals (board n m a) h v) :
    ∃ s : ℕ → Bool, ∀ i < n, ∃! c, c < m ∧ a c = i ∧ s (c / 3) = true := by
  obtain ⟨h₀, -, hs⟩ := hs
  -- The three columns of a set carry the same signal, unchanged up to their merge squares.
  have hv : ∀ c < m, ∀ r ≤ a c, v c (r + 1) = v (3 * (c / 3)) 1 := by
    intro c hc r
    induction r with
    | zero =>
      intro _
      obtain ⟨j, p, hp, rfl⟩ : ∃ j p, p < 3 ∧ c = 3 * j + p :=
        ⟨c / 3, c % 3, Nat.mod_lt _ (by omega), (Nat.div_add_mod c 3).symm⟩
      have h₁ := hs (3 * j) 0
      have h₂ := hs (3 * j + 1) 0
      have h₃ := hs (3 * j + 2) 0
      simp only [board, column, Nat.not_lt_zero, ite_false, ite_true, show 3 * j < m by omega,
        show 3 * j + 1 < m by omega, show 3 * j + 2 < m by omega, Nat.mul_mod_right,
        show (3 * j + 1) % 3 = 1 by omega, show (3 * j + 2) % 3 = 2 by omega, one_ne_zero,
        OfNat.ofNat_ne_zero, Rule, Nat.zero_add] at h₁ h₂ h₃
      rw [show (3 * j + p) / 3 = j by omega]
      interval_cases p
      · rfl
      · rw [h₂.2.2, h₂.1, h₁.2.2]
      · rw [h₃.2.2, h₂.1, h₁.2.2]
    | succ r ih =>
      intro hr
      have := hs c (r + 1)
      rw [board_cross hc (ha c hc) (by omega) hr] at this
      rw [this.2, ih (by omega)]
  refine ⟨fun j => v (3 * j) 1, fun i hi => (count_eq_one_iff _).mp ?_⟩
  -- The signal of a row counts the merge squares passed so far.
  have hcount : ∀ c ≤ m, (h c (i + 1)).toNat =
      Nat.count (fun c => a c = i ∧ v (3 * (c / 3)) 1 = true) c := by
    intro c
    induction c with
    | zero => simp [h₀]
    | succ c ih =>
      intro hc
      have := hs c (i + 1)
      rw [Nat.count_succ, ← ih (by omega)]
      rcases lt_trichotomy (a c) i with hlt | rfl | hlt
      · rw [board_wire hc (by omega) (by omega)] at this
        simp [this.1, hlt.ne]
      · rw [board_merge hc hi, Rule, hv c hc _ le_rfl] at this
        rw [this.1]
        revert this
        cases h c (a c + 1) <;> cases v (3 * (c / 3)) 1 <;> simp
      · rw [board_cross hc (ha c hc) (by omega) (by omega)] at this
        simp [this.1, hlt.ne']
  have := hs m (i + 1)
  rw [board_stop (by omega) (by omega)] at this
  rw [← hcount m le_rfl, this.1]
  rfl

private theorem signals_of_exists (hm : 3 ∣ m) (ha : ∀ c < m, a c < n) {s : ℕ → Bool}
    (hs : ∀ i < n, ∃! c, c < m ∧ a c = i ∧ s (c / 3) = true) :
    ∃ h v, Signals (board n m a) h v := by
  let count (i c : ℕ) : ℕ := Nat.count (fun c => a c = i ∧ s (c / 3) = true) c
  let v (c r : ℕ) : Bool := decide (c < m ∧ r ≠ 0 ∧ r ≤ a c + 1) && s (c / 3)
  let h (c : ℕ) : ℕ → Bool
    | 0 => decide (c < m) && (decide (c % 3 = 1) && !s (c / 3) || decide (c % 3 = 2) && s (c / 3))
    | i + 1 => decide (i < n ∧ c ≤ m ∧ count i c = 1)
  refine ⟨h, v, fun r => by cases r <;> simp [h, count], fun c => by simp [v], fun c r => ?_⟩
  obtain hc | rfl | hc := lt_trichotomy c m
  · have hac := ha c hc
    cases r with
    | zero =>
      have hv : v c 0 = false := by simp [v]
      have hv' : v c (0 + 1) = s (c / 3) := by simp [v, hc]
      rw [hv, hv']
      obtain hp | hp | hp : c % 3 = 0 ∨ c % 3 = 1 ∨ c % 3 = 2 := by omega
      · simp [board, column, Rule, h, hc, hp, show c + 1 < m by omega,
          show (c + 1) % 3 = 1 by omega, show (c + 1) / 3 = c / 3 by omega]
      · simp [board, column, Rule, h, hc, hp, show c + 1 < m by omega,
          show (c + 1) % 3 = 2 by omega, show (c + 1) / 3 = c / 3 by omega]
      · simp [board, column, Rule, h, hc, hp, show (c + 1) % 3 = 0 by omega]
    | succ i =>
      by_cases hi : i < n
      · have hle : count i (c + 1) ≤ 1 :=
          (Nat.count_monotone _ hc).trans_eq ((count_eq_one_iff _).mpr (hs i hi))
        have hsucc : count i (c + 1) = count i c + if a c = i ∧ s (c / 3) = true then 1 else 0 :=
          Nat.count_succ _ _
        have hh : h c (i + 1) = decide (count i c = 1) := by simp [h, hi, hc.le]
        have hh' : h (c + 1) (i + 1) = decide (count i (c + 1) = 1) := by
          simp [h, hi, Nat.succ_le_of_lt hc]
        rw [hh, hh']
        rcases lt_trichotomy (a c) i with hlt | rfl | hlt
        · rw [board_wire hc (by omega) (by omega)]
          simp [Rule, v, hsucc, hlt.ne, show ¬ i ≤ a c by omega, show ¬ i + 1 ≤ a c by omega]
        · rw [board_merge hc hi]
          simp only [Rule, v]
          cases hsc : s (c / 3) <;> simp only [hsc, and_false, and_true, Bool.false_eq_true,
            ite_true, ite_false] at hsucc <;> simp [hsucc, hc]
          omega
        · rw [board_cross hc hac (by omega) (by omega)]
          simp [Rule, v, hsucc, hlt.ne', hc, show i ≤ a c by omega, show i + 1 ≤ a c by omega]
      · simp [board, Rule, h, v, hi, show n < i + 1 by omega, show ¬ i ≤ a c by omega,
          show ¬ i + 1 ≤ a c by omega]
  · cases r with
    | zero => simp [board, Rule, h, v]
    | succ i =>
      by_cases hi : i < n
      · rw [board_stop (by omega) (by omega)]
        simp [Rule, h, v, hi, count, (count_eq_one_iff _).mpr (hs i hi)]
      · simp [board, Rule, h, v, hi, show n < i + 1 by omega]
  · cases r <;> simp [board, Rule, h, v, show ¬ c < m by omega, show ¬ c + 1 < m by omega,
      show ¬ c ≤ m by omega, show ¬ c + 1 ≤ m by omega, show c ≠ m by omega]

end Layout

/-! ### Exact covers as sets of positions -/

private theorem flatten_triples {C : List (List ℕ)} (hC : ∀ A ∈ C, A.length = 3) :
    C.flatten.length = 3 * C.length ∧
      ∀ j p, p < 3 → C.flatten.getD (3 * j + p) 0 = (C.getD j []).getD p 0 := by
  induction C with
  | nil => simp
  | cons A C ih =>
    obtain ⟨h₁, h₂⟩ := ih fun B hB => hC B (List.mem_cons_of_mem _ hB)
    have hA := hC A List.mem_cons_self
    refine ⟨by simp [h₁, hA]; omega, fun j p hp => ?_⟩
    rw [List.flatten_cons]
    cases j with
    | zero => rw [List.getD_append _ _ _ _ (by omega)]; simp
    | succ j =>
      rw [List.getD_append_right _ _ _ _ (by omega), List.getD_cons_succ, ← h₂ j p hp, hA]
      congr 1
      omega

private theorem cover_iff {q : ℕ} {C : List (List ℕ)} (hC : ∀ A ∈ C, A.length = 3 ∧ A.Nodup) :
    ExactCoverBy3SetsFeasible (q, C) ↔ ∃ s : ℕ → Bool, ∀ i < 3 * q,
      ∃! c, c < C.flatten.length ∧ C.flatten.getD c 0 = i ∧ s (c / 3) = true := by
  classical
  obtain ⟨hlen, hget⟩ := flatten_triples fun A hA => (hC A hA).1
  -- The set at position `j` contains `x` when one of its three columns has the target `x`.
  have hmem {j x : ℕ} (hj : j < C.length) :
      x ∈ C.getD j [] ↔ ∃ p < 3, C.flatten.getD (3 * j + p) 0 = x := by
    have hA := (hC _ (List.getElem_mem hj)).1
    rw [List.getD_eq_getElem _ _ hj, List.mem_iff_getElem]
    constructor <;> rintro ⟨p, hp, rfl⟩ <;> refine ⟨p, by omega, ?_⟩ <;>
      rw [hget _ _ (by omega), List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ (by omega)]
  -- Only one of the three columns does.
  have hinj {j p p' : ℕ} (hj : j < C.length) (hp : p < 3) (hp' : p' < 3)
      (h : C.flatten.getD (3 * j + p) 0 = C.flatten.getD (3 * j + p') 0) : p = p' := by
    obtain ⟨hA, hn⟩ := hC _ (List.getElem_mem hj)
    rwa [hget _ _ hp, hget _ _ hp', List.getD_eq_getElem _ _ hj,
      List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega),
      hn.getElem_inj_iff] at h
  simp only [ExactCoverBy3SetsFeasible, hlen]
  constructor
  · rintro ⟨sub, hsub, hs⟩
    -- Of the equal entries of the list, only the first can be chosen.
    refine ⟨fun j => decide (C.getD j [] ∈ sub ∧ C.idxOf (C.getD j []) = j), fun i hi => ?_⟩
    obtain ⟨A, ⟨hA, hiA⟩, hu⟩ := hs i hi
    have hj := List.idxOf_lt_length_iff.mpr (hsub.subset hA)
    have hjA : C.getD (C.idxOf A) [] = A := by
      rw [List.getD_eq_getElem _ _ hj, List.getElem_idxOf]
    obtain ⟨p, hp, hpi⟩ := (hmem hj).mp (hjA.symm ▸ hiA)
    refine ⟨3 * C.idxOf A + p, ⟨by omega, hpi, ?_⟩, ?_⟩
    · rw [show (3 * C.idxOf A + p) / 3 = C.idxOf A by omega, decide_eq_true_eq, hjA]
      exact ⟨hA, rfl⟩
    · rintro c ⟨hc, hci, hsc⟩
      rw [decide_eq_true_eq] at hsc
      rw [← Nat.div_add_mod c 3] at hci
      have hcA := hu _ ⟨hsc.1, (hmem (by omega)).mpr ⟨c % 3, Nat.mod_lt _ (by omega), hci⟩⟩
      have hcj := hsc.2
      rw [hcA] at hcj
      rw [← hcj] at hci
      have := hinj hj (Nat.mod_lt _ (by omega)) hp (hci.trans hpi.symm)
      omega
  · rintro ⟨s, hs⟩
    have hsub (A : List ℕ) : A ∈ ((C.zipIdx).filter fun x => s x.2).map Prod.fst ↔
        ∃ j < C.length, C.getD j [] = A ∧ s j = true := by
      simp only [List.mem_map, List.mem_filter, Prod.exists, exists_and_right, exists_eq_right,
        List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff]
      constructor
      · rintro ⟨j, ⟨hj, h⟩, hsj⟩
        exact ⟨j, hj, by rw [List.getD_eq_getElem _ _ hj, h], hsj⟩
      · rintro ⟨j, hj, h, hsj⟩
        exact ⟨j, ⟨hj, by rw [← h, List.getD_eq_getElem _ _ hj]⟩, hsj⟩
    refine ⟨((C.zipIdx).filter fun x => s x.2).map Prod.fst, ?_, fun i hi => ?_⟩
    · have := (List.filter_sublist (l := C.zipIdx) (p := fun x => s x.2)).map Prod.fst
      rwa [List.zipIdx_map_fst] at this
    · obtain ⟨c, ⟨hc, hci, hsc⟩, hu⟩ := hs i hi
      rw [← Nat.div_add_mod c 3] at hci
      refine ⟨C.getD (c / 3) [], ⟨(hsub _).mpr ⟨_, by omega, rfl, hsc⟩,
        (hmem (by omega)).mpr ⟨c % 3, Nat.mod_lt _ (by omega), hci⟩⟩, ?_⟩
      rintro A ⟨hA, hiA⟩
      obtain ⟨j, hj, rfl, hsj⟩ := (hsub A).mp hA
      obtain ⟨p, hp, hpi⟩ := (hmem hj).mp hiA
      have := hu (3 * j + p) ⟨by omega, hpi, by rwa [show (3 * j + p) / 3 = j by omega]⟩
      rw [show c / 3 = j by omega]

/-! ### The list of cells of the region -/

-- The cells `l` of the square in column `c` and row `r`, moved to their place in the region.
private def place (l : List Cell) (c r : ℕ) : List Cell :=
  l.map fun u => (6 * c + u.1, 6 * r + u.2)

-- The cells of `Region (board n m a)`.
private def region (n m : ℕ) (a : ℕ → ℕ) : List Cell :=
  (List.range (m + 1)).flatMap fun c => (List.range (n + 1)).flatMap fun r =>
    place (own (board n m a c r)) c r

private theorem mem_region {n m : ℕ} {a : ℕ → ℕ} (z : Cell) :
    z ∈ region n m a ↔ Region (board n m a) z := by
  simp only [region, place, List.mem_flatMap, List.mem_map, List.mem_range, Region]
  constructor
  · rintro ⟨c, -, r, -, u, hu, rfl⟩
    exact ⟨c, r, u, hu, rfl⟩
  · rintro ⟨c, r, u, hu, rfl⟩
    by_cases h : c < m + 1 ∧ r < n + 1
    · exact ⟨c, h.1, r, h.2, u, hu, rfl⟩
    · have : board n m a c r = .blank := by
        unfold board
        split_ifs <;> first | rfl | omega
      rw [this] at hu
      cases hu

private theorem nodup_region (n m : ℕ) (a : ℕ → ℕ) : (region n m a).Nodup := by
  have hown (k : Kind) : (own k).Nodup ∧ ∀ u ∈ own k, u.1 < 6 ∧ u.2 < 6 := by cases k <;> decide
  refine List.nodup_flatMap.mpr ⟨fun c _ => List.nodup_flatMap.mpr ⟨fun r _ => ?_, ?_⟩, ?_⟩
  · refine (hown _).1.map fun u u' h => ?_
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (by omega) (by omega)
  · refine List.nodup_range.imp fun {r r'} hr z hz hz' => hr ?_
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz
    obtain ⟨u', hu', h⟩ := List.mem_map.mp hz'
    have := (hown _).2 u hu
    have := (hown _).2 u' hu'
    simp only [Prod.mk.injEq] at h
    omega
  · refine List.nodup_range.imp fun {c c'} hc z hz hz' => hc ?_
    simp only [place, List.mem_flatMap, List.mem_map] at hz hz'
    obtain ⟨r, -, u, hu, rfl⟩ := hz
    obtain ⟨r', -, u', hu', h⟩ := hz'
    have := (hown _).2 u hu
    have := (hown _).2 u' hu'
    simp only [Prod.mk.injEq] at h
    omega

private theorem region_feasible_iff {q : ℕ} {C : List (List ℕ)}
    (hC : ExactCoverBy3Sets.WellFormed (q, C)) :
    RightTrominoTilingFeasible (region (3 * q) C.flatten.length fun c => C.flatten.getD c 0) ↔
      ExactCoverBy3SetsFeasible (q, C) := by
  have hm : 3 ∣ C.flatten.length := ⟨_, (flatten_triples fun A hA => (hC A hA).1).1⟩
  have ha : ∀ c < C.flatten.length, C.flatten.getD c 0 < 3 * q := fun c hc => by
    rw [List.getD_eq_getElem _ _ hc]
    obtain ⟨A, hA, h⟩ := List.mem_flatten.mp (List.getElem_mem hc)
    exact (hC A hA).2.2 _ h
  rw [cover_iff fun A hA => ⟨(hC A hA).1, (hC A hA).2.1⟩, feasible_iff (nodup_region _ _ _)]
  simp only [mem_region]
  constructor
  · rintro ⟨S, hS⟩
    obtain ⟨h, v, hs⟩ := signals_of_tiling hS
    exact exists_of_signals hm ha hs
  · rintro ⟨s, hs⟩
    obtain ⟨h, v, hs⟩ := signals_of_exists hm ha hs
    exact tiling_of_signals hs

/-! ### The reduction -/

-- Empty when the instance is well formed and has at least `q` sets.
private def flaws (i : ExactCoverBy3SetsInstance) : List ℕ :=
  (if i.1 < i.2.length + 1 then [] else [0]) ++
    i.2.flatMap fun A => (if A.length = 3 then [] else [0]) ++
      ((A.zipIdx.flatMap fun x => A.zipIdx.flatMap fun y =>
          if x.1 = y.1 then if x.2 = y.2 then [] else [0] else []) ++
        A.flatMap fun x => if x < 3 * i.1 then [] else [0])

private theorem flaws_eq_nil_iff (i : ExactCoverBy3SetsInstance) :
    flaws i = [] ↔ i.1 ≤ i.2.length ∧ ExactCoverBy3Sets.WellFormed i := by
  have flag (p : Prop) [Decidable p] : (if p then [] else [0]) = ([] : List ℕ) ↔ p := by simp
  have flag' (p r : Prop) [Decidable p] [Decidable r] :
      (if p then if r then [] else [0] else []) = ([] : List ℕ) ↔ (p → r) := by
    split_ifs <;> simp_all
  have hnodup (A : List ℕ) :
      A.Nodup ↔ ∀ x ∈ A.zipIdx, ∀ y ∈ A.zipIdx, x.1 = y.1 → x.2 = y.2 := by
    simp only [Prod.forall, List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff]
    constructor
    · rintro h a j ⟨hj, ha⟩ b k ⟨hk, hb⟩ he
      exact h.getElem_inj_iff.mp (by rw [ha, hb, he])
    · intro h
      exact List.nodup_iff_injective_get.mpr fun j k he =>
        Fin.ext (h _ _ ⟨j.2, rfl⟩ _ _ ⟨k.2, rfl⟩ he)
  simp only [flaws, List.append_eq_nil_iff, List.flatMap_eq_nil_iff, flag, flag', Nat.lt_succ_iff,
    ExactCoverBy3Sets.WellFormed, hnodup]

private theorem le_length_of_feasible {q : ℕ} {C : List (List ℕ)}
    (hC : ExactCoverBy3Sets.WellFormed (q, C)) (h : ExactCoverBy3SetsFeasible (q, C)) :
    q ≤ C.length := by
  obtain ⟨sub, hsub, hs⟩ := h
  have hr : List.range (3 * q) ⊆ C.flatten := fun x hx => by
    obtain ⟨A, ⟨hA, hx⟩, -⟩ := hs x (List.mem_range.mp hx)
    exact List.mem_flatten.mpr ⟨A, hsub.subset hA, hx⟩
  have := (List.nodup_range.subperm hr).length_le
  rw [List.length_range, (flatten_triples fun A hA => (hC A hA).1).1] at this
  dsimp only at this
  omega

-- A single cell has no tiling, so it is the image of the instances with a flaw.
private def reduce (i : ExactCoverBy3SetsInstance) : List Cell :=
  if (flaws i).length = 0 then
    region (min (3 * i.1) (3 * i.2.length)) i.2.flatten.length fun c => i.2.flatten.getD c 0
  else [(0, 0)]

private theorem not_feasible_cell : ¬ RightTrominoTilingFeasible [(0, 0)] := by
  rw [feasible_iff (by simp), ← solve_iff 1 _ le_rfl]
  decide

private theorem reduce_correct (i : ExactCoverBy3SetsInstance) :
    WellFormed (reduce i) ∧ RightTrominoTilingFeasible (reduce i) ↔
      ExactCoverBy3Sets.WellFormed i ∧ ExactCoverBy3SetsFeasible i := by
  obtain ⟨q, C⟩ := i
  unfold reduce
  split_ifs with h
  · obtain ⟨hq, hC⟩ := (flaws_eq_nil_iff _).mp (List.length_eq_zero_iff.mp h)
    rw [min_eq_left (Nat.mul_le_mul_left 3 hq), region_feasible_iff hC, wellFormed_iff]
    exact and_congr_left fun _ => ⟨fun _ => hC, fun _ => nodup_region _ _ _⟩
  · refine iff_of_false (fun h' => not_feasible_cell h'.2) fun ⟨hC, hf⟩ => h ?_
    rw [(flaws_eq_nil_iff _).mpr ⟨le_length_of_feasible hC hf, hC⟩, List.length_nil]

/-! ### The reduction is polynomial-time -/

private theorem poly_if {α β : Type} [BitstringEncoding α] [BitstringEncoding β] {p : α → Prop}
    [DecidablePred p] {x y : α → β} : PolyRaw (fun a => decide (p a)) → PolyRaw x → PolyRaw y →
      PolyRaw fun a => if p a then x a else y a :=
  fun hp hx hy => (hp.ite hx hy).congr fun _ => by simp only [decide_eq_true_eq]

private theorem poly_flaws : PolyRaw flaws := by
  have hz : PolyRaw fun p : ExactCoverBy3SetsInstance × List ℕ => p.2.zipIdx :=
    PolyRaw.snd.comp PolyRaw.zipIdx
  have hx := PolyRaw.comp (PolyRaw.fst (α := (ExactCoverBy3SetsInstance × List ℕ) × (ℕ × ℕ))
    (β := ℕ × ℕ)) PolyRaw.snd
  refine PolyRaw.append ?_ (PolyRaw.listFlatMap PolyRaw.snd (PolyRaw.append ?_ (PolyRaw.append
    (PolyRaw.listFlatMap hz (PolyRaw.listFlatMap (PolyRaw.fst.comp hz) ?_))
    (PolyRaw.listFlatMap PolyRaw.snd ?_))))
  · exact poly_if ((PolyRaw.fst.pair ((PolyRaw.snd.comp PolyRaw.length).natAdd
      (PolyRaw.const 1))).comp PolyRaw.natLt) PolyRaw.nil (PolyRaw.const [0])
  · exact poly_if (((PolyRaw.snd.comp PolyRaw.length).pair (PolyRaw.const 3)).comp PolyRaw.natEq)
      PolyRaw.nil (PolyRaw.const [0])
  · exact poly_if (((hx.comp PolyRaw.fst).pair PolyRaw.snd_fst).comp PolyRaw.natEq)
      (poly_if (((hx.comp PolyRaw.snd).pair PolyRaw.snd_snd).comp PolyRaw.natEq) PolyRaw.nil
        (PolyRaw.const [0])) PolyRaw.nil
  · exact poly_if ((PolyRaw.snd.pair ((PolyRaw.const 3).natMul
      (PolyRaw.fst.comp (PolyRaw.fst.comp PolyRaw.fst)))).comp PolyRaw.natLt) PolyRaw.nil
      (PolyRaw.const [0])

private theorem poly_place {α : Type} [BitstringEncoding α] {l : α → List Cell} {c r : α → ℕ}
    (hl : PolyRaw l) (hc : PolyRaw c) (hr : PolyRaw r) :
    PolyRaw fun x => place (l x) (c x) (r x) := by
  have six {β : Type} [BitstringEncoding β] : PolyRaw fun _ : β => 6 := PolyRaw.const 6
  exact PolyRaw.listMap hl (((six.natMul (PolyRaw.fst.comp hc)).natAdd PolyRaw.snd_fst).pair
    ((six.natMul (PolyRaw.fst.comp hr)).natAdd PolyRaw.snd_snd))

-- The region column by column, with the targets read off the list `e` along the way.
private theorem region_eq (n : ℕ) (e : List ℕ) :
    region n e.length (fun c => e.getD c 0) =
      (e.zipIdx.flatMap fun x => (List.range (n + 1)).flatMap fun r =>
        place (own (column x.1 x.2 r)) x.2 r) ++
      (List.range (n + 1)).flatMap fun r =>
        place (own (if r = 0 then .blank else .stop)) e.length r := by
  have he : e.zipIdx = (List.range e.length).map fun c => (e.getD c 0, c) :=
    List.ext_getElem (by simp) fun c h _ => by
      rw [List.length_zipIdx] at h
      simp [h]
  rw [region, List.range_succ (n := e.length), List.flatMap_append, List.flatMap_singleton, he,
    List.flatMap_map]
  congr 1
  · refine List.flatMap_congr fun c hc => List.flatMap_congr fun r hr => ?_
    rw [List.mem_range] at hc hr
    rw [board, ite_eq_right (by omega), ite_eq_left hc]
  · refine List.flatMap_congr fun r hr => ?_
    rw [List.mem_range] at hr
    rw [board, ite_eq_right (by omega), ite_eq_right (by omega)]
    split_ifs <;> first | rfl | omega

private theorem poly_reduce : PolyRaw reduce := by
  have hq : PolyRaw fun i : ExactCoverBy3SetsInstance => 3 * i.1 :=
    (PolyRaw.const 3).natMul PolyRaw.fst
  have hl : PolyRaw fun i : ExactCoverBy3SetsInstance => 3 * i.2.length :=
    (PolyRaw.const 3).natMul (PolyRaw.snd.comp PolyRaw.length)
  have hrows : PolyRaw fun i : ExactCoverBy3SetsInstance =>
      List.range (min (3 * i.1) (3 * i.2.length) + 1) := by
    refine PolyRaw.range (((hq.natSub (hq.natSub hl)).natAdd (PolyRaw.const 1)).congr
      fun i => by omega) (3 * Polynomial.X + 1) fun i => ?_
    have := PolyRaw.length_le_encode_list i.2
    rw [PolyRaw.encode_prod, List.length_append]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
      Polynomial.eval_one]
    omega
  have hflat : PolyRaw fun i : ExactCoverBy3SetsInstance => i.2.flatten :=
    PolyRaw.snd.comp PolyRaw.flatten
  refine poly_if (((poly_flaws.comp PolyRaw.length).pair (PolyRaw.const 0)).comp PolyRaw.natEq)
    (PolyRaw.congr ?_ fun i => (region_eq _ _).symm) (PolyRaw.const _)
  refine (PolyRaw.listFlatMap (hflat.comp PolyRaw.zipIdx) (PolyRaw.listFlatMap
    (PolyRaw.fst.comp hrows) ?_)).append (PolyRaw.listFlatMap hrows ?_)
  · have hx := PolyRaw.comp (PolyRaw.fst (α := ExactCoverBy3SetsInstance × (ℕ × ℕ)) (β := ℕ))
      PolyRaw.snd
    have ha := (hx.comp PolyRaw.fst).natAdd (PolyRaw.const 1)
    have hc := hx.comp PolyRaw.snd
    have hr := PolyRaw.snd (α := ExactCoverBy3SetsInstance × (ℕ × ℕ)) (β := ℕ)
    have hmod := (hc.pair (PolyRaw.const 3)).comp BinaryNatArith.natMod_raw
    have h₀ := poly_if ((hmod.pair (PolyRaw.const 0)).comp PolyRaw.natEq)
      (PolyRaw.const (own .turnE)) (poly_if ((hmod.pair (PolyRaw.const 1)).comp PolyRaw.natEq)
        (PolyRaw.const (own .tee)) (PolyRaw.const (own .turnW)))
    have h₁ := poly_if ((hr.pair ha).comp PolyRaw.natLt) (PolyRaw.const (own .cross))
      (poly_if ((hr.pair ha).comp PolyRaw.natEq) (PolyRaw.const (own .merge))
        (PolyRaw.const (own .wire)))
    exact poly_place ((poly_if ((hr.pair (PolyRaw.const 0)).comp PolyRaw.natEq) h₀ h₁).congr
      fun p => by simp only [column, apply_ite own]) hc hr
  · exact poly_place ((poly_if ((PolyRaw.snd.pair (PolyRaw.const 0)).comp PolyRaw.natEq)
      (PolyRaw.const (own .blank)) (PolyRaw.const (own .stop))).congr fun p => by
        simp only [apply_ite own]) (PolyRaw.fst.comp (hflat.comp PolyRaw.length)) PolyRaw.snd

private theorem exactCoverBy3SetsDec_polyManyOneRed :
    Cslib.Complexity.PolyManyOneRed exactCoverBy3SetsDec rightTrominoTilingDec := by
  refine ⟨fun x => bitEncode ((bitDecode (α := ExactCoverBy3SetsInstance) x).elim [(0, 0)] reduce),
    (PolyRaw.decodeElim (polyCanonical_prod polyCanonical_nat
      (polyCanonical_list (polyCanonical_list polyCanonical_nat)))
      (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat
        (FrameLoop.polyDecodable_list (FrameLoop.polyDecodable_list FrameLoop.polyDecodable_nat)))
      poly_reduce _).comp MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  rw [Bool.eq_iff_iff, rightTrominoTilingDec_eq_true_iff]
  simp only [bitDecode_bitEncode, Option.some.injEq, exists_eq_left', exactCoverBy3SetsDec]
  cases bitDecode (α := ExactCoverBy3SetsInstance) x with
  | none => simp [not_feasible_cell]
  | some i => simpa using (reduce_correct i).symm

/-- **SAT reduces to TILING A REGION WITH RIGHT TROMINOES.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Moore and Robson (2001), Section 3. -/
public theorem satDec_polyManyOneRed_rightTrominoTiling :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec rightTrominoTilingDec :=
  ExactCoverBy3Sets.satDec_polyManyOneRed_exactCoverBy3Sets.trans
    exactCoverBy3SetsDec_polyManyOneRed

end MetaMathlibExt.Complexity.NPComplete.RightTrominoTiling
