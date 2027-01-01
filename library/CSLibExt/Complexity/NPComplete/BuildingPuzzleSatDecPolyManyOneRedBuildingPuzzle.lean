/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Data.Fintype.Card
public import CSLibExt.Complexity.NPComplete.BuildingPuzzle
public import CSLibExt.Complexity.NPComplete.LatinSquareCompletionDefs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# SAT reduces to the Building puzzle

`MetaMathlibExt.Complexity.NPComplete.BuildingPuzzle.satDec_polyManyOneRed_buildingPuzzle`
uses the existing SAT-to-3-coloring map. Each block in the first band of
the puzzle allows a uniform exchange of two adjacent heights. Row clues count the
selected blocks among the three choices in a coloring constraint.

The puzzle model follows Iwamoto and Matsui (2016), as stated in Haraguchi and Tanaka
(2017, Section 1).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BuildingPuzzle

open LatinSquareCompletion

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding

private abbrev Constraints := List (List ℕ)

private def valid (t : ℕ) (rows : Constraints) : Prop :=
  ∀ l ∈ rows, l.Nodup ∧ l.length = 3 ∧ ∀ v ∈ l, v < t

private def choices (rows : Constraints) (b : ℕ → Bool) : Prop :=
  ∀ l ∈ rows, (l.filter b).length = 1

private def half (rows : Constraints) : ℕ := rows.length + 1

private def width (rows : Constraints) : ℕ := 2 * half rows + 1

private def active (rows : Constraints) (r v : ℕ) : Bool := (rows.getD r []).contains v

-- In the first band, put the active blocks in a low rotation and the others in a high
-- rotation. Pairing rotation indices makes this choice a permutation in each column block.
private def start (rows : Constraints) (v r : ℕ) : ℕ :=
  let q := half rows
  if r < 2 * q ∧ !active rows (r % q) v then
    if r < q then r + q else r - q
  else r

private def cyc (m a b : ℕ) : ℕ :=
  if a + b < m then a + b else a + b - m

private theorem cyc_lt {m a b : ℕ} (ha : a < m) (hb : b < m) : cyc m a b < m := by
  unfold cyc
  split <;> omega

private theorem cyc_left {m a b c : ℕ} (ha : a < m) (hb : b < m) (_hc : c < m)
    (h : cyc m a c = cyc m b c) : a = b := by
  unfold cyc at h
  split at h <;> split at h <;> omega

private theorem cyc_right {m a b c : ℕ} (_ha : a < m) (hb : b < m) (hc : c < m)
    (h : cyc m a b = cyc m a c) : b = c := by
  unfold cyc at h
  split at h <;> split at h <;> omega

private theorem cyc_exists {m a z : ℕ} (ha : a < m) (hz : z < m) :
    ∃ b < m, cyc m a b = z := by
  by_cases h : a ≤ z
  · refine ⟨z - a, by omega, ?_⟩
    unfold cyc
    split <;> omega
  · refine ⟨m + z - a, by omega, ?_⟩
    unfold cyc
    split <;> omega

private theorem start_involution (rows : Constraints) (v r : ℕ) :
    start rows v (start rows v r) = r := by
  let q := half rows
  have hq : 0 < q := by simp [q, half]
  by_cases hr : r < 2 * q ∧ !active rows (r % q) v
  · by_cases h : r < q
    · have hm : (r + q) % q = r % q := by simp
      have hr' : r + q < 2 * q ∧ !active rows ((r + q) % q) v :=
        ⟨by omega, hm ▸ hr.2⟩
      have hn : ¬r + q < q := by omega
      simp [start, ← show q = half rows from rfl, hr, hr', h, hn]
    · have hm : (r - q) % q = r % q := by
        have he : r - q + q = r := by omega
        conv_rhs => rw [← he]
        simp
      have hr' : r - q < 2 * q ∧ !active rows ((r - q) % q) v :=
        ⟨by omega, hm ▸ hr.2⟩
      have hn : r - q < q := by omega
      simp [start, ← show q = half rows from rfl, hr, hr', h, hn]
      omega
  · simp only [start, ← show q = half rows from rfl, ite_eq_right hr]

private theorem start_lt (rows : Constraints) (v r : ℕ) (hr : r < width rows) :
    start rows v r < width rows := by
  unfold start
  dsimp only
  unfold width at *
  split
  · rename_i h
    have := h.1
    split <;> omega
  · exact hr

private theorem row_start {rows : Constraints} {r : ℕ} (hr : r < rows.length) (v : ℕ) :
    start rows v r = if active rows r v then r else r + half rows := by
  have h : r < half rows := by simp [half]; omega
  have h₂ : r < 2 * half rows := by omega
  cases ha : active rows r v <;> simp [start, h, h₂, Nat.mod_eq_of_lt h, ha]

private def trade (q : ℕ) (b : Bool) (z : ℕ) : ℕ :=
  if b then z else if z = q - 1 then q else if z = q then q - 1 else z

private theorem trade_involution {q : ℕ} (hq : 0 < q) (b : Bool) (z : ℕ) :
    trade q b (trade q b z) = z := by
  have hne : q - 1 ≠ q := by omega
  cases b
  · by_cases hl : z = q - 1
    · subst z; simp [trade, Ne.symm hne]
    · by_cases hh : z = q
      · subst z; simp [trade, Ne.symm hne]
      · simp [trade, hl, hh]
  · rfl

private theorem trade_lt {q z : ℕ} (hz : z < 2 * q + 1) (b : Bool) :
    trade q b z < 2 * q + 1 := by
  unfold trade
  split
  · exact hz
  · split
    · omega
    · split <;> omega

private def phase (rows : Constraints) (u v r : ℕ) : ℕ :=
  if u = 0 then start rows v r else r

-- The outside coordinates give a cyclic Latin square of height bands. Within a height
-- band, the phase and the column index give another cyclic Latin square.
private def symbol (t : ℕ) (rows : Constraints) (b : ℕ → Bool) (u r v c : ℕ) : ℕ :=
  let z := cyc (width rows) (phase rows u v r) c
  width rows * cyc t u v + (if u = 0 then trade (half rows) (b v) z else z) + 1

private def given (t : ℕ) (rows : Constraints) (r c : ℕ) : ℕ :=
  let m := width rows
  let z := cyc m (start rows (c / m) (r % m)) (c % m)
  if r / m = 0 ∧ (z = half rows - 1 ∨ z = half rows) then 0
  else symbol t rows (fun _ => true) (r / m) (r % m) (c / m) (c % m)

private def clue (t : ℕ) (rows : Constraints) (r : ℕ) : ℕ :=
  if r < rows.length then
    t * (width rows - (r + half rows)) + 3 * (half rows - 1) + 1
  else 0

private def puzzle (t : ℕ) (rows : Constraints) : BuildingPuzzleInstance :=
  let n := t * width rows
  ((n, (List.range n).map fun r => (List.range n).map (given t rows r)),
    (List.range n).map (fun _ => 0), (List.range n).map (fun _ => 0),
    (List.range n).map (clue t rows), (List.range n).map (fun _ => 0))

private theorem split_bound {t m x : ℕ} (hm : 0 < m) (hx : x < t * m) :
    x / m < t ∧ x % m < m :=
  ⟨(Nat.div_lt_iff_lt_mul hm).2 hx, Nat.mod_lt _ hm⟩

private theorem join_bound {t m u r : ℕ} (hu : u < t) (hr : r < m) : m * u + r < t * m := by
  have h := Nat.mul_le_mul_left m (Nat.succ_le_of_lt hu)
  rw [Nat.mul_succ, Nat.mul_comm m t] at h
  omega

private theorem join_div {m u r : ℕ} (hr : r < m) : (m * u + r) / m = u := by
  rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hr, Nat.zero_add]

private theorem join_mod {m u r : ℕ} (hr : r < m) : (m * u + r) % m = r := by
  simp [Nat.add_mod, Nat.mod_eq_of_lt hr]

private theorem join_split (m x : ℕ) : m * (x / m) + x % m = x := by
  rw [Nat.add_comm, Nat.mod_add_div]

private theorem join_lt_join {m u v r s : ℕ} (hr : r < m) (hs : s < m) :
    m * u + r < m * v + s ↔ u < v ∨ u = v ∧ r < s := by
  rcases lt_trichotomy u v with h | rfl | h
  · have h' := Nat.mul_le_mul_left m (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at h'
    omega
  · omega
  · have h' := Nat.mul_le_mul_left m (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at h'
    omega

private theorem phase_lt (rows : Constraints) (u v r : ℕ) (hr : r < width rows) :
    phase rows u v r < width rows := by
  by_cases h : u = 0
  · simpa [phase, h] using start_lt rows v r hr
  · simpa [phase, h] using hr

private theorem phase_inj (rows : Constraints) (u v : ℕ) :
    Function.Injective (phase rows u v) := by
  intro r s h
  by_cases hu : u = 0
  · simp only [phase, hu, ite_true] at h
    simpa only [start_involution] using congrArg (start rows v) h
  · simpa [phase, hu] using h

private theorem symbol_remainder_lt {rows : Constraints} {b : ℕ → Bool} {u r v c : ℕ}
    (hr : r < width rows) (hc : c < width rows) :
    (if u = 0 then trade (half rows) (b v) (cyc (width rows) (phase rows u v r) c)
     else cyc (width rows) (phase rows u v r) c) < width rows := by
  have h := cyc_lt (phase_lt rows u v r hr) hc
  split
  · exact trade_lt h _
  · exact h

private theorem symbol_pos (t : ℕ) (rows : Constraints) (b : ℕ → Bool) (u r v c : ℕ) :
    1 ≤ symbol t rows b u r v c := by simp [symbol]

private theorem symbol_le {t : ℕ} {rows : Constraints} {b : ℕ → Bool} {u r v c : ℕ}
    (hu : u < t) (hr : r < width rows) (hv : v < t) (hc : c < width rows) :
    symbol t rows b u r v c ≤ t * width rows := by
  have h := join_bound (cyc_lt hu hv) (symbol_remainder_lt (b := b) (u := u) (v := v) hr hc)
  dsimp [symbol]
  exact Nat.succ_le_of_lt h

private theorem symbol_key {t : ℕ} {rows : Constraints} {b : ℕ → Bool} {u r v c : ℕ}
    (hr : r < width rows) (hc : c < width rows) :
    (symbol t rows b u r v c - 1) / width rows = cyc t u v := by
  simp only [symbol, Nat.add_sub_cancel]
  exact join_div (symbol_remainder_lt (b := b) (u := u) (v := v) hr hc)

private theorem symbol_untrade {t : ℕ} {rows : Constraints} {b : ℕ → Bool} {u r v c r' c' : ℕ}
    (h : symbol t rows b u r v c = symbol t rows b u r' v c') :
    cyc (width rows) (phase rows u v r) c = cyc (width rows) (phase rows u v r') c' := by
  simp only [symbol, Nat.add_left_cancel_iff, Nat.add_right_cancel_iff] at h
  by_cases hu : u = 0
  · subst u
    simp only [ite_true] at h
    have hq : 0 < half rows := by simp [half]
    simpa only [trade_involution hq] using congrArg (trade (half rows) (b v)) h
  · simpa only [hu, ite_false] using h

private def grid (t : ℕ) (rows : Constraints) (b : ℕ → Bool) (r c : ℕ) : ℕ :=
  let m := width rows
  symbol t rows b (r / m) (r % m) (c / m) (c % m)

private theorem grid_bounds {t : ℕ} {rows : Constraints} (b : ℕ → Bool) {r c : ℕ}
    (hr : r < t * width rows) (hc : c < t * width rows) :
    1 ≤ grid t rows b r c ∧ grid t rows b r c ≤ t * width rows := by
  have hm : 0 < width rows := by simp [width]
  exact ⟨symbol_pos .., symbol_le (split_bound hm hr).1 (split_bound hm hr).2
    (split_bound hm hc).1 (split_bound hm hc).2⟩

private theorem grid_row {t : ℕ} {rows : Constraints} (b : ℕ → Bool) {r c d : ℕ}
    (hr : r < t * width rows) (hc : c < t * width rows) (hd : d < t * width rows)
    (h : grid t rows b r c = grid t rows b r d) : c = d := by
  let m := width rows
  have hm : 0 < m := by simp [m, width]
  obtain ⟨ru, ri⟩ := split_bound hm hr
  obtain ⟨cu, ci⟩ := split_bound hm hc
  obtain ⟨du, di⟩ := split_bound hm hd
  have hu : c / m = d / m :=
    cyc_right ru cu du ((symbol_key ri ci).symm.trans
      ((congrArg (fun n => (n - 1) / m) h).trans (symbol_key ri di)))
  change symbol t rows b (r / m) (r % m) (c / m) (c % m) =
    symbol t rows b (r / m) (r % m) (d / m) (d % m) at h
  rw [← hu] at h
  have hi : c % m = d % m := cyc_right (phase_lt rows _ _ _ ri) ci di (symbol_untrade h)
  rw [← join_split m c, ← join_split m d, hu, hi]

private theorem grid_col {t : ℕ} {rows : Constraints} (b : ℕ → Bool) {c r s : ℕ}
    (hc : c < t * width rows) (hr : r < t * width rows) (hs : s < t * width rows)
    (h : grid t rows b r c = grid t rows b s c) : r = s := by
  let m := width rows
  have hm : 0 < m := by simp [m, width]
  obtain ⟨cu, ci⟩ := split_bound hm hc
  obtain ⟨ru, ri⟩ := split_bound hm hr
  obtain ⟨su, si⟩ := split_bound hm hs
  have hu : r / m = s / m :=
    cyc_left ru su cu ((symbol_key ri ci).symm.trans
      ((congrArg (fun n => (n - 1) / m) h).trans (symbol_key si ci)))
  change symbol t rows b (r / m) (r % m) (c / m) (c % m) =
    symbol t rows b (s / m) (s % m) (c / m) (c % m) at h
  rw [← hu] at h
  have hi : r % m = s % m := phase_inj rows _ _ <|
    cyc_left (phase_lt rows _ _ _ ri) (phase_lt rows _ _ _ si) ci (symbol_untrade h)
  rw [← join_split m r, ← join_split m s, hu, hi]

private theorem given_eq (t : ℕ) (rows : Constraints) (b : ℕ → Bool) (r c : ℕ) :
    given t rows r c = 0 ∨ given t rows r c = grid t rows b r c := by
  unfold given
  dsimp only
  split
  · exact Or.inl rfl
  · rename_i h
    right
    by_cases hu : r / width rows = 0
    · simp only [hu, true_and, not_or] at h
      simp [grid, symbol, phase, hu, trade]
      cases b (c / width rows) <;> simp [h.1, h.2]
    · simp [grid, symbol, hu]

private theorem puzzle_entry {t : ℕ} {rows : Constraints} {r c : ℕ}
    (hr : r < t * width rows) (hc : c < t * width rows) :
    entry (puzzle t rows) r c = given t rows r c := by
  simp [entry, puzzle, hr, hc]

private theorem puzzle_clue {t : ℕ} {rows : Constraints} {r : ℕ}
    (hr : r < t * width rows) : (puzzle t rows).2.2.2.1.getD r 0 = clue t rows r := by
  simp [puzzle, hr]

private theorem clue_pos {t : ℕ} {rows : Constraints} {r : ℕ} (hr : r < rows.length) :
    0 < clue t rows r := by simp [clue, hr]

private theorem clue_le {t : ℕ} {rows : Constraints} {r : ℕ} (ht : 3 ≤ t) :
    clue t rows r ≤ t * width rows := by
  by_cases hr : r < rows.length
  · have hq : half rows ≤ r + half rows := by omega
    have h₁ := Nat.mul_le_mul_right (half rows) ht
    have h₂ := Nat.mul_le_mul_left t hq
    have h₃ : r + half rows ≤ width rows := by simp [half, width]; omega
    have h₄ : t * (width rows - (r + half rows)) + t * (r + half rows) =
        t * width rows := by rw [← Nat.mul_add, Nat.sub_add_cancel h₃]
    have hp : 0 < half rows := by simp [half]
    simp only [clue, ite_eq_left hr]
    omega
  · simp [clue, hr]

private theorem puzzle_wellFormed {t : ℕ} {rows : Constraints} (ht : 3 ≤ t) :
    WellFormed (puzzle t rows) := by
  have h (r c : ℕ) := given_eq t rows (fun _ => true) r c
  refine ⟨⟨?_, by simp [puzzle], ?_, ?_⟩, ?_, ?_, by simp [puzzle, size], by simp [puzzle, size],
    by simp [puzzle, size], by simp [puzzle, size], ?_⟩
  · change 0 < t * width rows
    exact Nat.mul_pos (by omega) (by simp [width])
  · simp [puzzle]
  · simp only [puzzle, List.mem_map, List.mem_range]
    rintro _ ⟨r, hr, rfl⟩ v hv
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hv
    rw [List.mem_range] at hc
    rcases h r c with hz | he
    · simp [hz]
    · rw [he]
      exact (grid_bounds _ hr hc).2
  · intro r hr c hc d hd hn hz e
    rw [puzzle_entry hr hc, puzzle_entry hr hd] at e
    rw [puzzle_entry hr hc] at hz
    exact hn (grid_row _ hr hc hd ((h r c).resolve_left hz |>.symm.trans
      (e.trans ((h r d).resolve_left (e ▸ hz)))))
  · intro c hc r hr s hs hn hz e
    rw [puzzle_entry hr hc, puzzle_entry hs hc] at e
    rw [puzzle_entry hr hc] at hz
    exact hn (grid_col _ hc hr hs ((h r c).resolve_left hz |>.symm.trans
      (e.trans ((h s c).resolve_left (e ▸ hz)))))
  · intro v
    simp only [puzzle, size, List.mem_append, List.mem_map, List.mem_range, or_assoc]
    rintro (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨r, _, rfl⟩ | ⟨_, _, rfl⟩)
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact clue_le ht
    · exact Nat.zero_le _

private def vertexChoices (v : ℕ) : List ℕ := [3 * v, 3 * v + 1, 3 * v + 2]

-- The third block is private to this edge and color. It can be selected exactly when
-- neither endpoint uses that color, so exactly one selection rules out a repeated color.
private def edgeChoices (n : ℕ) (e : ℕ × ℕ) (j k : ℕ) : List ℕ :=
  [3 * e.1 + k, 3 * e.2 + k, 3 * n + 3 * j + k]

private def coloringRows (n : ℕ) (es : List (ℕ × ℕ)) : Constraints :=
  ((List.range n).map vertexChoices) ++
    (es.zipIdx.flatMap fun (e, j) => (List.range 3).map (edgeChoices n e j))

private def blocks (n : ℕ) (es : List (ℕ × ℕ)) : ℕ := 3 * n + 3 * es.length + 3

private theorem edge_index {es : List (ℕ × ℕ)} {e : ℕ × ℕ} {j : ℕ}
    (h : (e, j) ∈ es.zipIdx) : j < es.length ∧ es.getD j (0, 0) = e ∧ e ∈ es := by
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp h
  simp only [List.length_zipIdx] at hi
  rw [List.getElem_zipIdx] at he
  obtain ⟨rfl, hj⟩ := Prod.mk.inj he
  simp only [Nat.zero_add] at hj
  subst j
  exact ⟨hi, List.getD_eq_getElem _ _ hi, List.getElem_mem hi⟩

private theorem coloring_valid {n : ℕ} {es : List (ℕ × ℕ)}
    (h : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    valid (blocks n es) (coloringRows n es) := by
  intro l hl
  simp only [coloringRows, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap] at hl
  rcases hl with ⟨v, hv, rfl⟩ | ⟨⟨e, j⟩, hj, k, hk, rfl⟩
  · simp [vertexChoices, blocks, List.nodup_cons]
    omega
  · obtain ⟨hj, _, he⟩ := edge_index hj
    obtain ⟨h₁, h₂, hne⟩ := h e he
    simp [edgeChoices, blocks, List.nodup_cons]
    omega

private theorem filter_three (x y z : Bool) :
    ([x, y, z].filter id).length = 1 ↔
      (x = true ∧ y = false ∧ z = false) ∨
      (x = false ∧ y = true ∧ z = false) ∨
      (x = false ∧ y = false ∧ z = true) := by
  cases x <;> cases y <;> cases z <;> decide

private theorem choices_three (b : ℕ → Bool) (x y z : ℕ) :
    ([x, y, z].filter b).length = 1 ↔
      (b x = true ∧ b y = false ∧ b z = false) ∨
      (b x = false ∧ b y = true ∧ b z = false) ∨
      (b x = false ∧ b y = false ∧ b z = true) := by
  rw [← filter_three]
  simp only [List.filter_cons, id_eq, List.filter_nil]
  split <;> split <;> split <;> rfl

open Cslib.Complexity.Karp in
private theorem coloring_choices {n : ℕ} {es : List (ℕ × ℕ)}
    (h : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    (∃ b, choices (coloringRows n es) b) ↔ ∃ f, ColProper f es := by
  constructor
  · rintro ⟨b, hb⟩
    let f (v : ℕ) : Fin 3 := if b (3 * v) then 0 else if b (3 * v + 1) then 1 else 2
    have hf (v k : ℕ) (hv : v < n) (hk : k < 3) : b (3 * v + k) = true ↔ (f v).val = k := by
      have hrow : vertexChoices v ∈ coloringRows n es :=
        List.mem_append_left _ (List.mem_map.mpr ⟨v, List.mem_range.mpr hv, rfl⟩)
      have hh := (choices_three b _ _ _).mp (hb _ hrow)
      have hor : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases hh with hh | hh | hh <;> rcases hor with rfl | rfl | rfl <;>
        simp [f, hh.1, hh.2.1, hh.2.2]
    refine ⟨f, fun e he hc => ?_⟩
    obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp he
    have hj' : (e, j) ∈ es.zipIdx := by
      apply List.mem_iff_getElem.mpr
      exact ⟨j, by simpa, by simp [List.getElem_zipIdx, heq]⟩
    let k := (f e.1).val
    have hk : k < 3 := (f e.1).isLt
    have hrow : edgeChoices n e j k ∈ coloringRows n es :=
      List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨(e, j), hj', List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩⟩)
    have h₁ := (hf e.1 k (h e he).1 hk).2 rfl
    have h₂ := (hf e.2 k (h e he).2.1 hk).2 (congrArg Fin.val hc.symm)
    rcases (choices_three b _ _ _).mp (hb _ hrow) with hp | hp | hp <;> simp_all
  · rintro ⟨f, hf⟩
    let b (v : ℕ) : Bool :=
      if v < 3 * n then decide ((f (v / 3)).val = v % 3)
      else
        let w := v - 3 * n
        let e := es.getD (w / 3) (0, 0)
        decide ((f e.1).val ≠ w % 3 ∧ (f e.2).val ≠ w % 3)
    have bv (v k : ℕ) (hv : v < n) (hk : k < 3) :
        b (3 * v + k) = decide ((f v).val = k) := by
      have hlt : 3 * v + k < 3 * n := by omega
      have hd : (3 * v + k) / 3 = v := by omega
      have hm : (3 * v + k) % 3 = k := by omega
      simp [b, hlt, hd, hm]
    refine ⟨b, fun l hl => ?_⟩
    simp only [coloringRows, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap] at hl
    rcases hl with ⟨v, hv, rfl⟩ | ⟨⟨e, j⟩, hj, k, hk, rfl⟩
    · rw [vertexChoices, choices_three]
      have h₀ : b (3 * v) = decide ((f v).val = 0) := by
        simpa only [Nat.add_zero] using bv v 0 hv (by decide)
      rw [h₀, bv v 1 hv (by decide), bv v 2 hv (by decide)]
      simp only [decide_eq_true_eq, decide_eq_false_iff_not]
      have ht := (f v).isLt
      omega
    · obtain ⟨hj, hget, he⟩ := edge_index hj
      obtain ⟨hu, hv, _⟩ := h e he
      have h₀ : ¬3 * n + 3 * j + k < 3 * n := by omega
      have hs : 3 * n + 3 * j + k - 3 * n = 3 * j + k := by omega
      have hd : (3 * j + k) / 3 = j := by omega
      have hm : (3 * j + k) % 3 = k := by omega
      have bs : b (3 * n + 3 * j + k) =
          decide ((f e.1).val ≠ k ∧ (f e.2).val ≠ k) := by
        simp only [b, ite_eq_right h₀, hs, hd, hm, hget]
      rw [edgeChoices, choices_three, bv _ _ hu hk, bv _ _ hv hk, bs]
      have hne : (f e.1).val ≠ (f e.2).val := fun hh => hf e he (Fin.ext hh)
      by_cases h₁ : (f e.1).val = k <;> by_cases h₂ : (f e.2).val = k <;>
        simp_all

-- The maximum terminates the record sequence. A swap deletes one record precisely when
-- both exchanged symbols lie in the increasing prefix of the cyclic row.
open scoped Classical in
private theorem record_iff {q s j : ℕ} (hq : 0 < q) (hs : s < 2 * q + 1)
    (hj : j < 2 * q + 1) (b : Bool) :
    (∀ i < j, trade q b (cyc (2 * q + 1) s i) < trade q b (cyc (2 * q + 1) s j)) ↔
      s + j < 2 * q + 1 ∧ ¬(b = false ∧ s < q ∧ s + j = q) := by
  have hmax : trade q b (2 * q) = 2 * q := by
    have h₁ : 2 * q ≠ q - 1 := by omega
    have h₂ : 2 * q ≠ q := by omega
    simp [trade, h₁, h₂]
  constructor
  · intro h
    have hn : s + j < 2 * q + 1 := by
      by_contra! hh
      have hi : 2 * q - s < j := by omega
      have he : s + (2 * q - s) = 2 * q := by omega
      have hi' : cyc (2 * q + 1) s (2 * q - s) = 2 * q := by simp [cyc, he]
      specialize h _ hi
      rw [hi', hmax] at h
      exact (Nat.not_lt_of_ge (Nat.le_of_lt_succ (trade_lt (cyc_lt hs hj) b))) h
    refine ⟨hn, ?_⟩
    rintro ⟨rfl, hsq, hsj⟩
    have hj' : j - 1 < j := by omega
    have he : s + (j - 1) = q - 1 := by omega
    have hne : q ≠ q - 1 := by omega
    have hlt : q - 1 < 2 * q + 1 := by omega
    specialize h _ hj'
    simp [cyc, he, hsj, hlt, trade, hne, show q < 2 * q + 1 by omega] at h
    omega
  · rintro ⟨hn, hbad⟩ i hi
    have hni : s + i < 2 * q + 1 := by omega
    simp only [cyc, ite_eq_left hni, ite_eq_left hn, trade]
    cases b <;> simp_all only [Bool.true_eq_false, false_and, not_false_eq_true,
      Bool.false_eq_true, ite_false, ite_true, true_and, not_and] <;>
      (try split_ifs) <;> omega

open scoped Classical in
private theorem local_count {q s : ℕ} (hq : 0 < q) (hs : s < 2 * q + 1) (b : Bool) :
    (Finset.univ.filter fun j : Fin (2 * q + 1) =>
      ∀ i : Fin (2 * q + 1), i < j →
        trade q b (cyc (2 * q + 1) s i) < trade q b (cyc (2 * q + 1) s j)).card =
      2 * q + 1 - s - (if b = false ∧ s < q then 1 else 0) := by
  let a := Finset.range (2 * q + 1 - s)
  let d := if b = false ∧ s < q then a.erase (q - s) else a
  have h1 (j : Fin (2 * q + 1)) :
      (∀ i : Fin (2 * q + 1), i < j →
        trade q b (cyc (2 * q + 1) s i) < trade q b (cyc (2 * q + 1) s j)) ↔
        j.val ∈ d := by
    have he :
        (∀ i : Fin (2 * q + 1), i < j →
          trade q b (cyc (2 * q + 1) s i) < trade q b (cyc (2 * q + 1) s j)) ↔
        (∀ i < j.val, trade q b (cyc (2 * q + 1) s i) <
          trade q b (cyc (2 * q + 1) s j)) :=
      ⟨fun h i hi => h ⟨i, hi.trans j.isLt⟩ hi, fun h i hi => h i hi⟩
    rw [he, record_iff hq hs j.isLt]
    rw [← and_assoc]
    dsimp only [d]
    by_cases h : b = false ∧ s < q
    · rw [ite_eq_left h, Finset.mem_erase]
      simp only [a, Finset.mem_range, h, true_and]
      omega
    · rw [ite_eq_right h]
      simp only [a, Finset.mem_range, h, false_and, not_false_eq_true, and_true]
      omega
  have hcard :
      (Finset.univ.filter fun j : Fin (2 * q + 1) =>
        ∀ i : Fin (2 * q + 1), i < j →
          trade q b (cyc (2 * q + 1) s i) < trade q b (cyc (2 * q + 1) s j)).card =
        d.card := by
    refine Finset.card_bij (fun j _ => j.val)
      (fun j hj => (h1 j).1 (Finset.mem_filter.mp hj).2)
      (fun i _ j _ h => Fin.ext h) ?_
    intro j hj
    have hj' : j < 2 * q + 1 := by
      have hd : j ∈ a := by
        by_cases hh : b = false ∧ s < q
        · exact Finset.mem_of_mem_erase (by simpa [d, hh] using hj)
        · simpa [d, hh] using hj
      have := Finset.mem_range.mp hd
      omega
    exact ⟨⟨j, hj'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h1 _).2 hj⟩, rfl⟩
  rw [hcard]
  by_cases hh : b = false ∧ s < q
  · have hj : q - s ∈ a := Finset.mem_range.mpr (by omega)
    simp [d, hh, a, Finset.card_erase_of_mem hj]
  · simp [d, hh, a]

private def address (t m : ℕ) (hm : 0 < m) : Fin t × Fin m ≃ Fin (t * m) where
  toFun p := ⟨m * p.1.val + p.2.val, join_bound p.1.isLt p.2.isLt⟩
  invFun i := (⟨i.val / m, (split_bound hm i.isLt).1⟩, ⟨i.val % m, Nat.mod_lt _ hm⟩)
  left_inv p := Prod.ext (Fin.ext (join_div p.2.isLt)) (Fin.ext (join_mod p.2.isLt))
  right_inv i := Fin.ext (join_split m i.val)

private theorem grid_join {t : ℕ} {rows : Constraints} (b : ℕ → Bool) {r v c : ℕ}
    (hr : r < width rows) (hv : v < t) (hc : c < width rows) :
    grid t rows b r (width rows * v + c) =
      width rows * v + trade (half rows) (b v) (cyc (width rows) (start rows v r) c) + 1 := by
  simp [grid, symbol, Nat.div_eq_of_lt hr, Nat.mod_eq_of_lt hr, join_div hc, join_mod hc,
    phase, cyc, hv]

private theorem record_join {t : ℕ} {rows : Constraints} (b : ℕ → Bool) {r v c : ℕ}
    (hr : r < width rows) (hv : v < t) (hc : c < width rows) :
    (∀ j < width rows * v + c, j < t * width rows →
      grid t rows b r j < grid t rows b r (width rows * v + c)) ↔
      ∀ i < c, trade (half rows) (b v) (cyc (width rows) (start rows v r) i) <
        trade (half rows) (b v) (cyc (width rows) (start rows v r) c) := by
  let m := width rows
  have hm : 0 < m := by simp [m, width]
  constructor
  · intro h i hi
    have hi' : i < m := hi.trans hc
    specialize h (width rows * v + i) (Nat.add_lt_add_left hi _) (join_bound hv hi')
    rw [grid_join b hr hv hi', grid_join b hr hv hc] at h
    omega
  · intro h j hj hjn
    obtain ⟨hjun, hjim⟩ := split_bound hm hjn
    have hs : j = m * (j / m) + j % m := (join_split _ _).symm
    rw [hs, grid_join b hr hjun hjim, grid_join b hr hv hc]
    have hlt := (join_lt_join hjim hc).mp (hs ▸ hj)
    rcases hlt with hl | ⟨he, hi⟩
    · have hrem := trade_lt (cyc_lt (start_lt rows (j / m) r hr) hjim) (b (j / m))
      have hh := (join_lt_join hrem (trade_lt (cyc_lt (start_lt rows v r hr) hc) (b v))).2
        (Or.inl hl)
      exact Nat.add_lt_add_right hh 1
    · rw [he]
      exact Nat.add_lt_add_right (Nat.add_lt_add_left (h (j % m) hi) _) 1

open scoped Classical in
private theorem count_members {t : ℕ} {l : List ℕ} (hn : l.Nodup) (hb : ∀ v ∈ l, v < t)
    (p : ℕ → Bool) :
    (Finset.univ.filter fun v : Fin t => v.val ∈ l ∧ p v.val).card =
      (l.filter p).length := by
  rw [← List.toFinset_card_of_nodup (hn.filter p)]
  refine Finset.card_bij (fun v _ => v.val) ?_ (fun v _ w _ h => Fin.ext h) ?_
  · intro v hv
    simpa using (Finset.mem_filter.mp hv).2
  · intro v hv
    have he : v ∈ l ∧ p v := by simpa using hv
    exact ⟨⟨v, hb v he.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩

open scoped Classical in
private theorem count_grid {t : ℕ} {rows : Constraints} {r : ℕ} (hr : r < rows.length)
    (h : valid t rows) (b : ℕ → Bool) :
    (Finset.univ.filter fun j : Fin (t * width rows) =>
      ∀ i : Fin (t * width rows), i < j → grid t rows b r i < grid t rows b r j).card =
      t * (width rows - (r + half rows)) + 3 * (half rows - 1) +
        ((rows.getD r []).filter b).length := by
  let m := width rows
  let q := half rows
  let l := rows.getD r []
  have hm : 0 < m := by simp [m, width]
  have hq : 0 < q := by simp [q, half]
  have hr' : r < q := by simp [q, half]; omega
  have hrm : r < m := by simp [m, width, ← show q = half rows from rfl]; omega
  have hl : l ∈ rows := by
    rw [show l = rows[r] from List.getD_eq_getElem _ _ hr]
    exact List.getElem_mem hr
  obtain ⟨hn, hlen, hb⟩ := h l hl
  rw [Finset.card_filter, ← Equiv.sum_comp (address t m hm), Fintype.sum_prod_type]
  have he (v : Fin t) :
      (∑ c : Fin m, if ∀ i : Fin (t * m), i < address t m hm (v, c) →
        grid t rows b r i < grid t rows b r (address t m hm (v, c)) then 1 else 0) =
      (m - (r + q)) + (if v.val ∈ l then q - 1 else 0) +
        (if v.val ∈ l ∧ b v.val then 1 else 0) := by
    have hs := start_lt rows v.val r hrm
    have hh (c : Fin m) :
        (∀ i : Fin (t * m), i < address t m hm (v, c) →
          grid t rows b r i < grid t rows b r (address t m hm (v, c))) ↔
        (∀ i : Fin m, i < c →
          trade q (b v.val) (cyc m (start rows v.val r) i) <
            trade q (b v.val) (cyc m (start rows v.val r) c)) := by
      have he' := record_join b hrm v.isLt c.isLt
      constructor
      · intro h₀ i hi
        exact he'.1 (fun j hj hjn => h₀ ⟨j, hjn⟩ hj) i hi
      · intro h₀ i hi
        exact he'.2 (fun j hj => h₀ ⟨j, hj.trans c.isLt⟩ hj) i hi i.isLt
    simp_rw [hh]
    rw [← Finset.card_filter]
    have hcount := local_count hq hs (b v.val)
    change (Finset.univ.filter fun j : Fin m => ∀ i : Fin m, i < j →
      trade q (b v.val) (cyc m (start rows v.val r) i) <
        trade q (b v.val) (cyc m (start rows v.val r) j)).card =
      m - start rows v.val r - (if b v.val = false ∧ start rows v.val r < q then 1 else 0)
      at hcount
    rw [hcount, row_start hr]
    by_cases hmem : v.val ∈ l
    · have ha : active rows r v.val = true := List.contains_iff_mem.2 hmem
      cases hval : b v.val <;>
        simp [hmem, ha, hr', m, width, ← show q = half rows from rfl] <;> omega
    · have ha : active rows r v.val = false := Bool.eq_false_iff.mpr
        (fun hh => hmem (List.contains_iff_mem.1 hh))
      have hlt : ¬r + q < q := by omega
      simp [hmem, ha, hlt, q, ← show q = half rows from rfl]
  change (∑ v : Fin t, ∑ c : Fin m, if ∀ i : Fin (t * m), i < address t m hm (v, c) →
      grid t rows b r i < grid t rows b r (address t m hm (v, c)) then 1 else 0) = _
  simp_rw [he]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    ← Finset.card_filter]
  have hmem : (Finset.univ.filter fun v : Fin t => v.val ∈ l).card = 3 := by
    simpa [hlen] using count_members hn hb (fun _ => true)
  rw [hmem, count_members hn hb b]
  rfl

private theorem phase_hits {rows : Constraints} {v c z : ℕ}
    (hc : c < width rows) (hz : z < width rows) :
    ∃ r < width rows, cyc (width rows) (start rows v r) c = z := by
  obtain ⟨s, hs, he⟩ := cyc_exists hc hz
  refine ⟨start rows v s, start_lt rows v s hs, ?_⟩
  simpa only [start_involution, cyc, Nat.add_comm] using he

private theorem hole {t : ℕ} {rows : Constraints} {r c : ℕ} :
    given t rows r c = 0 ↔
      r / width rows = 0 ∧
        (cyc (width rows) (start rows (c / width rows) (r % width rows)) (c % width rows) =
          half rows - 1 ∨
        cyc (width rows) (start rows (c / width rows) (r % width rows)) (c % width rows) =
          half rows) := by
  unfold given
  dsimp only
  split
  · simp_all
  · rename_i hh
    exact iff_of_false (Nat.ne_of_gt (symbol_pos ..)) hh

-- Each column has only two blanks in the first band. Its fixed entries occupy every
-- height except the exchanged pair.
open scoped Classical in
private theorem column_choice {t : ℕ} {rows : Constraints} {c : ℕ} (hc : c < t * width rows)
    (ht : 0 < t) (f : ℕ → ℕ)
    (hf : ∀ r < t * width rows, 1 ≤ f r ∧ f r ≤ t * width rows)
    (hinj : ∀ r < t * width rows, ∀ s < t * width rows, f r = f s → r = s)
    (hfills : ∀ r < t * width rows, given t rows r c = 0 ∨ given t rows r c = f r) :
    ∃ b : Bool, ∀ r < t * width rows, f r = grid t rows (fun _ => b) r c := by
  let m := width rows
  let q := half rows
  let v := c / m
  let j := c % m
  have hm : 0 < m := by simp [m, width]
  have hq : 0 < q := by simp [q, half]
  have hqm : q < m := by simp [m, width, q]; omega
  have hq' : q - 1 < m := by omega
  have hv : v < t := (split_bound hm hc).1
  have hj : j < m := (split_bound hm hc).2
  obtain ⟨lo, hl, hlo⟩ := phase_hits (v := v) hj hq'
  obtain ⟨hi, hh, hhi⟩ := phase_hits (v := v) hj hqm
  have hcn : c = m * v + j := (join_split _ _).symm
  have hn (r : ℕ) (hr : r < m) : r < t * m := by simpa using join_bound ht hr
  have hlhi : lo ≠ hi := by
    intro e
    rw [e, hhi] at hlo
    omega
  let a := m * v + (q - 1) + 1
  let d := m * v + q + 1
  have ha : a ≠ d := by dsimp [a, d]; omega
  have hbase (b : Bool) (r : ℕ) (hr : r < m) :
      grid t rows (fun _ => b) r c =
        m * v + trade q b (cyc m (start rows v r) j) + 1 := by
    rw [hcn]
    exact grid_join _ hr hv hj
  have h₁ (r : ℕ) (hr : r < t * m) (hz : given t rows r c = 0) :
      f r = a ∨ f r = d := by
    let base : Fin (t * m) → Fin (t * m) := fun x =>
      ⟨grid t rows (fun _ => true) x.val c - 1, by
        have hh := (grid_bounds (fun _ => true) x.isLt hc).2
        change grid t rows (fun _ => true) x.val c ≤ t * m at hh
        have hn' := Nat.mul_pos ht hm
        omega⟩
    have hiBase : Function.Injective base := by
      intro x y he
      have hx := (grid_bounds (fun _ => true) x.isLt hc).1
      have hy := (grid_bounds (fun _ => true) y.isLt hc).1
      have he' := congrArg Fin.val he
      change grid t rows (fun _ => true) x.val c - 1 =
        grid t rows (fun _ => true) y.val c - 1 at he'
      exact Fin.ext (grid_col (fun _ => true) hc x.isLt y.isLt (by omega))
    obtain ⟨x, hx⟩ := (Finite.injective_iff_surjective.1 hiBase)
      ⟨f r - 1, by
        obtain ⟨hpos, hle⟩ := hf r hr
        change f r ≤ t * m at hle
        omega⟩
    have hfbase : grid t rows (fun _ => true) x.val c = f r := by
      have hpos := (grid_bounds (fun _ => true) x.isLt hc).1
      have hrpos := (hf r hr).1
      have he := congrArg Fin.val hx
      change grid t rows (fun _ => true) x.val c - 1 = f r - 1 at he
      omega
    have hxhole : given t rows x.val c = 0 := by
      by_contra hx'
      have hg := (given_eq t rows (fun _ => true) x.val c).resolve_left hx'
      have hfg := (hfills x.val x.isLt).resolve_left hx'
      have he := hinj r hr x.val x.isLt (hfbase.symm.trans (hg.symm.trans hfg))
      exact hx' (he ▸ hz)
    obtain ⟨hzero, hpair⟩ := hole.mp hxhole
    have hxlt : x.val < m := (Nat.div_eq_zero_iff.1 hzero).resolve_left hm.ne'
    rw [Nat.mod_eq_of_lt hxlt] at hpair
    rw [← hfbase, hbase true x.val hxlt]
    rcases hpair with he | he
    · exact Or.inl (by simp [m, q, v, j, a, trade, he])
    · exact Or.inr (by simp [m, q, v, j, d, trade, he])
  have hlo' : given t rows lo c = 0 := hole.mpr
    ⟨Nat.div_eq_of_lt hl, Or.inl (by simpa [m, v, j, Nat.mod_eq_of_lt hl] using hlo)⟩
  have hhi' : given t rows hi c = 0 := hole.mpr
    ⟨Nat.div_eq_of_lt hh, Or.inr (by simpa [m, v, j, Nat.mod_eq_of_lt hh] using hhi)⟩
  have hne : f lo ≠ f hi := fun he => hlhi (hinj lo (hn lo hl) hi (hn hi hh) he)
  have htwo : ∃ b : Bool, f lo = trade q b (q - 1) + (m * v + 1) ∧
      f hi = trade q b q + (m * v + 1) := by
    have he : q - 1 ≠ q := by omega
    rcases h₁ lo (hn lo hl) hlo' with h₀ | h₀ <;> rcases h₁ hi (hn hi hh) hhi' with h' | h'
    · exact (hne (h₀.trans h'.symm)).elim
    · exact ⟨true, by simp [h₀, h', trade, a, d, Nat.add_comm,
        Nat.add_left_comm]⟩
    · exact ⟨false, by simp [h₀, h', trade, Ne.symm he, a, d,
        Nat.add_comm, Nat.add_left_comm]⟩
    · exact (hne (h₀.trans h'.symm)).elim
  obtain ⟨b, hb₁, hb₂⟩ := htwo
  refine ⟨b, fun r hr => ?_⟩
  by_cases hzero : given t rows r c = 0
  · obtain ⟨hdiv, hz⟩ := hole.mp hzero
    have hrm : r < m := (Nat.div_eq_zero_iff.1 hdiv).resolve_left hm.ne'
    rw [Nat.mod_eq_of_lt hrm] at hz
    rw [hbase b r hrm]
    rcases hz with hz | hz
    · have her := cyc_left (start_lt rows v r hrm) (start_lt rows v lo hl) hj (hz.trans hlo.symm)
      have hrl := phase_inj rows 0 v (by simpa [phase] using her)
      subst r
      rw [hlo, hb₁]
      omega
    · have her := cyc_left (start_lt rows v r hrm) (start_lt rows v hi hh) hj (hz.trans hhi.symm)
      have hrh := phase_inj rows 0 v (by simpa [phase] using her)
      subst r
      rw [hhi, hb₂]
      omega
  · exact ((hfills r hr).resolve_left hzero).symm.trans
      ((given_eq t rows (fun _ => b) r c).resolve_left hzero)

-- The adjacent exchanged heights occur in consecutive columns on a common row.
-- Row injectivity therefore forces neighboring columns to agree.
open scoped Classical in
private theorem all_choices {t : ℕ} {rows : Constraints} (ht : 0 < t) (f : ℕ → ℕ → ℕ)
    (hf : ∀ r < t * width rows, ∀ c < t * width rows, 1 ≤ f r c ∧ f r c ≤ t * width rows)
    (hrow : ∀ r < t * width rows, ∀ c < t * width rows, ∀ d < t * width rows,
      f r c = f r d → c = d)
    (hcol : ∀ c < t * width rows, ∀ r < t * width rows, ∀ s < t * width rows,
      f r c = f s c → r = s)
    (hfill : ∀ r < t * width rows, ∀ c < t * width rows,
      given t rows r c = 0 ∨ given t rows r c = f r c) :
    ∃ b, ∀ r < t * width rows, ∀ c < t * width rows, f r c = grid t rows b r c := by
  let m := width rows
  let q := half rows
  have hm : 0 < m := by simp [m, width]
  have hq : 0 < q := by simp [q, half]
  have hmq : m = 2 * q + 1 := rfl
  have he (v j : ℕ) (hv : v < t) (hj : j < m) :
      ∃ b : Bool, ∀ r < t * m,
        f r (m * v + j) = grid t rows (fun _ => b) r (m * v + j) := by
    have hc := join_bound hv hj
    exact column_choice hc ht (fun r => f r (m * v + j)) (fun r hr => hf r hr _ hc)
      (hcol _ hc) (fun r hr => hfill r hr _ hc)
  let select (v j : ℕ) : Bool :=
    if hv : v < t then if hj : j < m then (he v j hv hj).choose else false else false
  have hselect (v j : ℕ) (hv : v < t) (hj : j < m) (r : ℕ) (hr : r < t * m) :
      f r (m * v + j) = grid t rows (fun _ => select v j) r (m * v + j) := by
    simpa only [select, dite_eq_left hv, dite_eq_left hj] using (he v j hv hj).choose_spec r hr
  have hstep (v j : ℕ) (hv : v < t) (hj : j + 1 < m) :
      select v j = select v (j + 1) := by
    have hj' : j < m := by omega
    obtain ⟨r, hr, hhit⟩ := phase_hits (v := v) hj' (z := q - 1) (by omega)
    have hrn : r < t * m := by simpa using join_bound ht hr
    have hnext : cyc m (start rows v r) (j + 1) = q := by
      unfold cyc at hhit ⊢
      split at hhit <;> split <;> omega
    have hh₁ := hselect v j hv hj' r hrn
    have hh₂ := hselect v (j + 1) hv hj r hrn
    rw [grid_join _ hr hv hj', hhit] at hh₁
    rw [grid_join _ hr hv hj, hnext] at hh₂
    have hneq : f r (m * v + j) ≠ f r (m * v + (j + 1)) := by
      intro heq
      have := hrow r hrn _ (join_bound hv hj') _ (join_bound hv hj) heq
      omega
    change f r (m * v + j) = m * v + trade q (select v j) (q - 1) + 1 at hh₁
    change f r (m * v + (j + 1)) = m * v + trade q (select v (j + 1)) q + 1 at hh₂
    cases hb₁ : select v j <;> cases hb₂ : select v (j + 1)
    · rfl
    · exact (hneq ((by simpa [hb₁, trade] using hh₁ : _ = m * v + q + 1).trans
        (by simpa [hb₂, trade] using hh₂.symm))).elim
    · have hn : q ≠ q - 1 := by omega
      have h₀ : f r (m * v + j) = m * v + (q - 1) + 1 := by
        simpa [hb₁, trade] using hh₁
      exact (hneq (h₀.trans (by simpa [hb₂, trade, hn] using hh₂.symm))).elim
    · rfl
  have hsame (v j : ℕ) (hv : v < t) (hj : j < m) : select v j = select v 0 := by
    induction j with
    | zero => rfl
    | succ j ih => exact (hstep v j hv hj).symm.trans (ih (by omega))
  refine ⟨fun v => select v 0, fun r hr c hc => ?_⟩
  obtain ⟨hv, hj⟩ := split_bound hm hc
  conv_lhs => rw [← join_split m c]
  rw [hselect _ _ hv hj _ hr, join_split, grid, grid, symbol, symbol,
    hsame _ _ hv hj]

open scoped Classical in
private theorem clue_condition {t : ℕ} {rows : Constraints} (ht : 0 < t) (hv : valid t rows)
    (b : ℕ → Bool) :
    BuildingCondition (puzzle t rows) (fun r c => grid t rows b r.val c.val) ↔
      choices rows b := by
  have hz (r : Fin (size (puzzle t rows))) :
      ((List.range (t * width rows)).map (fun _ => (0 : ℕ))).getD r.val 0 = 0 := by
    have h := r.isLt
    change r.val < t * width rows at h
    simp [h]
  have hn (r : ℕ) (hr : r < rows.length) : r < t * width rows := by
    have h : r < width rows := by simp [width, half]; omega
    simpa using join_bound ht h
  constructor
  · intro h l hl
    obtain ⟨r, hr, hget⟩ := List.mem_iff_getElem.mp hl
    have hgetClue := puzzle_clue (hn r hr)
    have he := h.2.2.1 ⟨r, hn r hr⟩ (hgetClue ▸ Nat.ne_of_gt (clue_pos hr))
    have hc := count_grid hr hv b
    rw [hgetClue] at he
    change (Finset.univ.filter fun j : Fin (t * width rows) =>
      ∀ i : Fin (t * width rows), i < j → grid t rows b r i < grid t rows b r j).card =
      clue t rows r at he
    rw [hc, clue, ite_eq_left hr] at he
    have hf : ((rows.getD r []).filter b).length = 1 := by omega
    rwa [List.getD_eq_getElem rows [] hr, hget] at hf
  · intro h
    refine ⟨fun c hc => (hc (hz c)).elim, fun c hc => (hc (hz c)).elim,
      ?_, fun r hr => (hr (hz r)).elim⟩
    intro r hr
    rw [puzzle_clue r.isLt] at hr ⊢
    have hrl : r.val < rows.length := by
      by_contra hh
      simp [clue, hh] at hr
    have he : ((rows.getD r.val []).filter b).length = 1 := h _ (by
      rw [List.getD_eq_getElem _ _ hrl]
      exact List.getElem_mem hrl)
    change (Finset.univ.filter fun j : Fin (t * width rows) =>
      ∀ i : Fin (t * width rows), i < j → grid t rows b r.val i < grid t rows b r.val j).card =
      clue t rows r.val
    rw [count_grid hrl hv b, he, clue, ite_eq_left hrl]

open scoped Classical in
private theorem puzzle_dec {t : ℕ} {rows : Constraints} (ht : 3 ≤ t) (hv : valid t rows) :
    buildingPuzzleDec (bitEncode (puzzle t rows)) = true ↔ ∃ b, choices rows b := by
  simp only [buildingPuzzleDec, bitDecode_bitEncode, decide_eq_true_eq, puzzle_wellFormed ht,
    true_and, BuildingPuzzleFeasible]
  have hp : 0 < t := by omega
  constructor
  · rintro ⟨h, hb, hr, hc, he, hcond⟩
    let f (r c : ℕ) := if hh : r < t * width rows ∧ c < t * width rows then
      h ⟨r, hh.1⟩ ⟨c, hh.2⟩ else 0
    have fe (r c : ℕ) (h₁ : r < t * width rows) (h₂ : c < t * width rows) :
        f r c = h ⟨r, h₁⟩ ⟨c, h₂⟩ := by simp [f, h₁, h₂]
    obtain ⟨b, hgrid⟩ := all_choices hp f
      (fun r h₁ c h₂ => by rw [fe _ _ h₁ h₂]; exact hb ⟨r, h₁⟩ ⟨c, h₂⟩)
      (fun r h₁ c h₂ d h₃ hh => by
        rw [fe _ _ h₁ h₂, fe _ _ h₁ h₃] at hh
        exact congrArg Fin.val (hr ⟨r, h₁⟩ hh))
      (fun c h₁ r h₂ s h₃ hh => by
        rw [fe _ _ h₂ h₁, fe _ _ h₃ h₁] at hh
        exact congrArg Fin.val (hc ⟨c, h₁⟩ hh))
      (fun r h₁ c h₂ => by
        rw [fe _ _ h₁ h₂, ← puzzle_entry h₁ h₂]
        exact he ⟨r, h₁⟩ ⟨c, h₂⟩)
    have hfun : h = fun r c => grid t rows b r.val c.val := by
      funext r c
      exact (fe r.val c.val r.isLt c.isLt).symm.trans (hgrid r.val r.isLt c.val c.isLt)
    exact ⟨b, (clue_condition hp hv b).mp (hfun ▸ hcond)⟩
  · rintro ⟨b, hb⟩
    refine ⟨fun r c => grid t rows b r.val c.val,
      fun r c => grid_bounds b r.isLt c.isLt, ?_, ?_, ?_, (clue_condition hp hv b).mpr hb⟩
    · intro r c d hh
      exact Fin.ext (grid_row b r.isLt c.isLt d.isLt hh)
    · intro c r s hh
      exact Fin.ext (grid_col b c.isLt r.isLt s.isLt hh)
    · intro r c
      rw [puzzle_entry r.isLt c.isLt]
      exact given_eq _ _ _ _ _

section Raw

variable {α : Type} [BitstringEncoding α]

open Cslib.Complexity.PolynomialEncoding.BinaryNatArith

private theorem rawAdd {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun x => f x + g x) :=
  (hf.pair hg).comp natAdd_raw

private theorem rawSub {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun x => f x - g x) :=
  (hf.pair hg).comp natSub_raw

private theorem rawMul {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun x => f x * g x) :=
  (hf.pair hg).comp natMul_raw

private theorem rawDiv {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun x => f x / g x) :=
  (hf.pair hg).comp natDiv_raw

private theorem rawMod {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun x => f x % g x) :=
  (hf.pair hg).comp natMod_raw

private theorem rawLt {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun x => decide (f x < g x)) :=
  (hf.pair hg).comp PolyRaw.natLt

private theorem rawEq {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun x => decide (f x = g x)) :=
  (hf.pair hg).comp PolyRaw.natEq

open FrameLoop in
private theorem rawRow : PolyRaw (fun x : Constraints × ℕ => x.1.getD x.2 []) := by
  have h : PolyRaw (fun l : Constraints => l.headD []) := by
    refine ⟨firstFrame, polyFirstFrame, ?_⟩
    intro l
    cases l with
    | nil => rfl
    | cons row rest => rw [PolyRaw.encode_cons, firstFrame_delimit]; rfl
  refine (PolyRaw.dropTakeOne.comp h).congr fun x => ?_
  simp [List.headD_eq_head?_getD, List.head?_eq_getElem?, List.getD_eq_getElem?_getD,
    List.getElem?_drop]

private theorem rawContains : PolyRaw (fun x : List ℕ × ℕ => x.1.contains x.2) := by
  let f (p : (List ℕ × ℕ) × ℕ) := if p.2 = p.1.2 then [true] else []
  have hf : PolyRaw f := (PolyRaw.ite (rawEq PolyRaw.snd (PolyRaw.fst.comp PolyRaw.snd))
    (PolyRaw.const [true]) (PolyRaw.const [])).congr fun p => by simp [f]
  have h := (PolyRaw.listFlatMap (f := fun p v => f (p, v)) PolyRaw.fst hf).comp PolyRaw.length
  refine (rawLt (PolyRaw.const 0) h).congr fun x => ?_
  obtain ⟨l, v⟩ := x
  rw [Bool.eq_iff_iff, decide_eq_true_eq, List.contains_iff_mem]
  change 0 < (l.flatMap fun w => if w = v then [true] else []).length ↔ v ∈ l
  induction l with
  | nil => simp
  | cons w ws ih =>
    by_cases he : w = v
    · simp [he]
    · simpa [he, Ne.symm he] using ih

private theorem rawCyc {m a b : α → ℕ} (hm : PolyRaw m) (ha : PolyRaw a) (hb : PolyRaw b) :
    PolyRaw (fun x => cyc (m x) (a x) (b x)) :=
  (PolyRaw.ite (rawLt (rawAdd ha hb) hm) (rawAdd ha hb) (rawSub (rawAdd ha hb) hm)).congr
    fun x => by simp [cyc]

private theorem rawHalf {a : α → Constraints} (ha : PolyRaw a) :
    PolyRaw (fun x => half (a x)) :=
  rawAdd (ha.comp PolyRaw.length) (PolyRaw.const 1)

private theorem rawWidth {a : α → Constraints} (ha : PolyRaw a) :
    PolyRaw (fun x => width (a x)) :=
  rawAdd (rawMul (PolyRaw.const 2) (rawHalf ha)) (PolyRaw.const 1)

private theorem rawStart {a : α → Constraints} {v r : α → ℕ} (ha : PolyRaw a)
    (hv : PolyRaw v) (hr : PolyRaw r) : PolyRaw (fun x => start (a x) (v x) (r x)) := by
  have hq := rawHalf ha
  have h₂ := rawLt hr (rawMul (PolyRaw.const 2) hq)
  have hmem := (((ha.pair (rawMod hr hq)).comp rawRow).pair hv).comp rawContains
  have h := PolyRaw.ite (PolyRaw.boolOp (fun p q => p && !q) h₂ hmem)
    (PolyRaw.ite (rawLt hr hq) (rawAdd hr hq) (rawSub hr hq)) hr
  exact h.congr fun x => by
    dsimp [start, active]
    split <;> simp_all

private theorem rawGiven {t : α → ℕ} {a : α → Constraints} {r c : α → ℕ}
    (ht : PolyRaw t) (ha : PolyRaw a) (hr : PolyRaw r) (hc : PolyRaw c) :
    PolyRaw (fun x => given (t x) (a x) (r x) (c x)) := by
  let m := fun x => width (a x)
  have hm := rawWidth ha
  have hq := rawHalf ha
  have hu := rawDiv hr hm
  have hv := rawDiv hc hm
  have hi := rawMod hr hm
  have hj := rawMod hc hm
  have hzero := rawEq hu (PolyRaw.const 0)
  have hstart := rawStart ha hv hi
  have hz := rawCyc hm hstart hj
  have hphase := PolyRaw.ite hzero hstart hi
  have hbase := rawMul hm (rawCyc ht hu hv)
  have hsymbol := rawAdd (rawAdd hbase (rawCyc hm hphase hj)) (PolyRaw.const 1)
  have h := PolyRaw.ite (PolyRaw.boolOp (· && ·) hzero
    (PolyRaw.boolOp (· || ·) (rawEq hz (rawSub hq (PolyRaw.const 1))) (rawEq hz hq)))
    (PolyRaw.const 0) hsymbol
  refine h.congr fun x => ?_
  dsimp [given, symbol, phase, trade]
  by_cases h₁ : r x / m x = 0 <;> simp [h₁, m]

private theorem rawClue {t : α → ℕ} {a : α → Constraints} {r : α → ℕ}
    (ht : PolyRaw t) (ha : PolyRaw a) (hr : PolyRaw r) :
    PolyRaw (fun x => clue (t x) (a x) (r x)) := by
  have hq := rawHalf ha
  refine (PolyRaw.ite (rawLt hr (ha.comp PolyRaw.length))
    (rawAdd (rawAdd (rawMul ht (rawSub (rawWidth ha) (rawAdd hr hq)))
      (rawMul (PolyRaw.const 3) (rawSub hq (PolyRaw.const 1)))) (PolyRaw.const 1))
    (PolyRaw.const 0)).congr fun x => by simp [clue]

private theorem rawPuzzle {t : α → ℕ} {a : α → Constraints} (ht : PolyRaw t) (ha : PolyRaw a)
    {q : Polynomial ℕ} (hb : ∀ x, t x * width (a x) ≤ q.eval (bitEncode x).length) :
    PolyRaw (fun x => puzzle (t x) (a x)) := by
  have hn := rawMul ht (rawWidth ha)
  have hRange := PolyRaw.range hn q hb
  have hcols := PolyRaw.listMap (f := fun (p : α × ℕ) c => given (t p.1) (a p.1) p.2 c)
    (PolyRaw.fst.comp hRange)
    (rawGiven ((PolyRaw.fst.comp PolyRaw.fst).comp ht)
      ((PolyRaw.fst.comp PolyRaw.fst).comp ha) (PolyRaw.fst.comp PolyRaw.snd) PolyRaw.snd)
  have hgrid := PolyRaw.listMap
    (f := fun x r => (List.range (t x * width (a x))).map (given (t x) (a x) r)) hRange hcols
  have hz := PolyRaw.listMap (f := fun _ _ => 0) hRange (PolyRaw.const (0 : ℕ))
  have hclue := PolyRaw.listMap (f := fun x r => clue (t x) (a x) r) hRange
    (rawClue (PolyRaw.fst.comp ht) (PolyRaw.fst.comp ha) PolyRaw.snd)
  exact (hn.pair hgrid).pair (hz.pair (hz.pair (hclue.pair hz)))

end Raw

private abbrev GraphInput := List Bool × List (ℕ × ℕ)

private def fromGraph (x : GraphInput) : BuildingPuzzleInstance :=
  puzzle (blocks x.1.length x.2) (coloringRows x.1.length x.2)

private theorem length_coloringRows (n : ℕ) (es : List (ℕ × ℕ)) :
    (coloringRows n es).length = n + 3 * es.length := by
  simp [coloringRows, List.length_flatMap, Nat.mul_comm]

private theorem rawVertices : PolyRaw (fun x : GraphInput =>
    (List.range x.1.length).map vertexChoices) := by
  have hv : PolyRaw vertexChoices := by
    have h := rawMul (PolyRaw.const 3) (PolyRaw.id (α := ℕ))
    exact PolyRaw.cons h (PolyRaw.cons (rawAdd h (PolyRaw.const 1))
      (PolyRaw.singleton (rawAdd h (PolyRaw.const 2))))
  exact PolyRaw.listMap (f := fun (_ : GraphInput) v => vertexChoices v)
    (PolyRaw.fst.comp PolyRaw.rangeLength) (PolyRaw.snd.comp hv)

private abbrev EdgeInput := GraphInput × ((ℕ × ℕ) × ℕ)

private theorem rawEdge : PolyRaw (fun p : EdgeInput × ℕ =>
    edgeChoices p.1.1.1.length p.1.2.1 p.1.2.2 p.2) := by
  have h₁ : PolyRaw (fun p : EdgeInput × ℕ => p.1.2.1) :=
    (PolyRaw.fst.comp PolyRaw.snd).comp PolyRaw.fst
  have h₂ : PolyRaw (fun p : EdgeInput × ℕ => p.1.2.2) :=
    (PolyRaw.fst.comp PolyRaw.snd).comp PolyRaw.snd
  have hk : PolyRaw (fun p : EdgeInput × ℕ => p.2) := PolyRaw.snd
  have h₃ : PolyRaw (fun p : EdgeInput × ℕ => p.1.1.1.length) :=
    ((PolyRaw.fst.comp PolyRaw.fst).comp PolyRaw.fst).comp PolyRaw.length
  have hthree {f : EdgeInput × ℕ → ℕ} (hf : PolyRaw f) := rawMul (PolyRaw.const 3) hf
  exact PolyRaw.cons (rawAdd (hthree (h₁.comp PolyRaw.fst)) hk)
    (PolyRaw.cons (rawAdd (hthree (h₁.comp PolyRaw.snd)) hk)
      (PolyRaw.singleton (rawAdd (rawAdd (hthree h₃) (hthree h₂)) hk)))

private theorem rawEdges : PolyRaw (fun x : GraphInput =>
    x.2.zipIdx.flatMap fun e => (List.range 3).map (edgeChoices x.1.length e.1 e.2)) := by
  have row (k : ℕ) :
      PolyRaw (fun p : EdgeInput => edgeChoices p.1.1.length p.2.1 p.2.2 k) :=
    (PolyRaw.id.pair (PolyRaw.const k)).comp rawEdge
  have h : PolyRaw (fun p : EdgeInput =>
      (List.range 3).map (edgeChoices p.1.1.length p.2.1 p.2.2)) :=
    (PolyRaw.cons (row 0) (PolyRaw.cons (row 1) (PolyRaw.singleton (row 2)))).congr
      fun _ => rfl
  exact PolyRaw.listFlatMap
    (f := fun (x : GraphInput) (e : (ℕ × ℕ) × ℕ) =>
      (List.range 3).map (edgeChoices x.1.length e.1 e.2))
    (PolyRaw.snd.comp PolyRaw.zipIdx) h

private theorem dimension_bound (x : GraphInput) :
    blocks x.1.length x.2 * width (coloringRows x.1.length x.2) ≤
      (Polynomial.C 18 * (Polynomial.X + 1) ^ 2).eval (bitEncode x).length := by
  let s := (bitEncode x).length
  have h₁ := PolyRaw.length_le_encode_list x.1
  have h₂ := PolyRaw.length_le_encode_list x.2
  have h₃ : x.1.length + x.2.length ≤ s := by
    change _ ≤ (bitEncode x).length
    rw [PolyRaw.encode_prod, List.length_append, length_delimit]
    omega
  have ht : blocks x.1.length x.2 ≤ 3 * (s + 1) := by
    unfold blocks
    omega
  have hw : width (coloringRows x.1.length x.2) ≤ 6 * (s + 1) := by
    rw [width, half, length_coloringRows]
    omega
  change _ ≤ (Polynomial.C 18 * (Polynomial.X + 1) ^ 2).eval s
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]
  calc
    _ ≤ (3 * (s + 1)) * (6 * (s + 1)) := Nat.mul_le_mul ht hw
    _ = 18 * (s + 1) ^ 2 := by ring

private theorem rawGraph : PolyRaw fromGraph := by
  have hn : PolyRaw (fun x : GraphInput => x.1.length) := PolyRaw.fst.comp PolyRaw.length
  have he : PolyRaw (fun x : GraphInput => x.2.length) := PolyRaw.snd.comp PolyRaw.length
  have ht : PolyRaw (fun x : GraphInput => blocks x.1.length x.2) :=
    rawAdd (rawAdd (rawMul (PolyRaw.const 3) hn) (rawMul (PolyRaw.const 3) he))
      (PolyRaw.const 3)
  have hr : PolyRaw (fun x : GraphInput => coloringRows x.1.length x.2) :=
    rawVertices.append rawEdges
  exact rawPuzzle ht hr dimension_bound

open Cslib.Complexity.Karp
open GraphColoring.Hardness (convF_encodeE colorable_target_iff wellFormed_target reduceCol_range)
open GraphColoring.Transducer (convF isPolyTime_convF)
open FrameLoop

private def graphBits (x : List Bool) : List Bool :=
  delimit (bitEncode x) ++ firstFrame (afterFrame (convF x))

private theorem rawGraphBits : IsPolyTime graphBits :=
  polyPack MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode
    ((isPolyTime_convF.comp polyAfterFrame).comp polyFirstFrame)

private def reduction (x : List Bool) : List Bool :=
  bitEncode ((bitDecode (α := GraphInput) (graphBits (reduceCol x))).elim (fromGraph ([], []))
    fromGraph)

private theorem polyReduction : IsPolyTime reduction := by
  have hpair := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have hd := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have h := PolyRaw.decodeElim
    (polyCanonical_prod (polyCanonical_list polyCanonical_bool) (polyCanonical_list hpair))
    (polyDecodable_prod (polyDecodable_list polyDecodable_bool) (polyDecodable_list hd))
    rawGraph (fromGraph ([], []))
  exact ((isPolyTime_reduceCol.comp rawGraphBits).comp h).comp
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode

private theorem graph_bound {n : ℕ} {es : List (ℕ × ℕ)}
    (h : ∀ e ∈ es, e.1 ≠ e.2) : n + 3 * es.length ≤ (encodeE n es).length := by
  induction es with
  | nil => simp [encodeE]
  | cons e es ih =>
    have he := h e List.mem_cons_self
    have ht := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    simp only [encodeE, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_replicate, List.length_nil] at ht ⊢
    omega

private theorem reduction_spec (x : List Bool) :
    Cslib.CookLevin.satDec x = buildingPuzzleDec (reduction x) := by
  obtain ⟨n, es, hx, he⟩ := reduceCol_range x
  let a := encodeE n es
  let edges := GraphColoring.Hardness.gad n es
  have ht : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e h => ⟨(he e h).1, (he e h).2.1⟩
  have hb := graph_bound (n := n) (fun e h => (he e h).2.2)
  have hg : ∀ e ∈ edges, e.1 < a.length ∧ e.2 < a.length ∧ e.1 ≠ e.2 := by
    intro e h
    obtain ⟨h₁, h₂, h₃, _⟩ := (wellFormed_target ht).2 e h
    exact ⟨h₁.trans_le hb, h₂.trans_le hb, h₃⟩
  have hbits : graphBits a = bitEncode ((a, edges) : GraphInput) := by
    unfold graphBits
    rw [convF_encodeE]
    change delimit (bitEncode a) ++ firstFrame
      (afterFrame (delimit (bitEncode (n + 3 * es.length)) ++
        (delimit (bitEncode edges) ++ bitEncode (3 : ℕ)))) = _
    rw [afterFrame_delimit, firstFrame_delimit]
    rfl
  rw [satDec_eq_col3Dec_reduceCol, reduction, hx, ← show a = encodeE n es from rfl,
    hbits, bitDecode_bitEncode]
  change col3Dec (encodeE n es) =
    buildingPuzzleDec (bitEncode (puzzle (blocks a.length edges) (coloringRows a.length edges)))
  rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true, and_iff_right ht,
    puzzle_dec (by simp [blocks]) (coloring_valid hg), coloring_choices hg]
  have hg' : ∀ e ∈ edges, e.1 < n + 3 * es.length ∧ e.2 < n + 3 * es.length ∧
      e.1 ≠ e.2 := by
    intro e he'
    obtain ⟨h₁, h₂, h₃, _⟩ := (wellFormed_target ht).2 e he'
    exact ⟨h₁, h₂, h₃⟩
  exact (colorable_target_iff he).symm.trans (colorable_iff_exists_colProper hg')

/-- **SAT reduces to BUILDING PUZZLE (SKYSCRAPERS).** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Iwamoto and Matsui (2016); statement as in Haraguchi and
Tanaka (2017). -/
public theorem satDec_polyManyOneRed_buildingPuzzle :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec buildingPuzzleDec
    := ⟨reduction, polyReduction, reduction_spec⟩

end MetaMathlibExt.Complexity.NPComplete.BuildingPuzzle
