/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SlantDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.Slant.Basic
import CSLibExt.Complexity.NPComplete.Slant.Tables
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import Mathlib.Tactic.IntervalCases

/-!
# SLANT is NP-hard

`slantDec_npHard`: every decision problem in NP has a polynomial-time many-one reduction to SLANT.

Source: derived here. The module `CSLibExt.Complexity.NPComplete.Slant` names the source of the
NP-completeness of SLANT.
-/

-- The reduction goes through dense CNF-SAT, which is NP-hard by
-- `Cslib.Complexity.CookLevin.Hardness.denseSatDec_npHard`.

namespace MetaMathlibExt.Complexity.NPComplete.Slant

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity Cslib.Complexity.DenseSAT Cslib.Complexity.PolynomialEncoding

/-! ### The tokens of a dense formula -/

-- The formula bits `u` are read two at a time. The pair at position `t` has type `0` when it ends
-- a clause, `1` when its slot is empty, `2` for a positive literal and `3` for a negative one.
private def typ (u : List Bool) (t : ℕ) : ℕ :=
  if u.getD (2 * t) false then (if u.getD (2 * t + 1) false then 3 else 2)
  else (if u.getD (2 * t + 1) false then 1 else 0)

-- The position of the pair `t` in its clause, which is the variable of its slot.
private def slot (u : List Bool) : ℕ → ℕ
  | 0 => 0
  | t + 1 => if typ u t = 0 then 0 else slot u t + 1

-- The type of the pair `t` seen from variable `i`: `0` when the pair does not speak about `i`.
private def kind (u : List Bool) (i t : ℕ) : ℕ := if slot u t = i then typ u t else 0

private theorem typ_lt (u : List Bool) (t : ℕ) : typ u t < 4 := by
  unfold typ; split_ifs <;> omega

private theorem kind_lt (u : List Bool) (i t : ℕ) : kind u i t < 4 := by
  unfold kind; split_ifs
  · exact typ_lt u t
  · omega

private theorem slot_le (u : List Bool) (t : ℕ) : slot u t ≤ t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih => unfold slot; split_ifs <;> omega

/-! ### The board -/

-- A square is colored by its diagonal: `true` for the one from the upper left corner. A line of
-- vertices with clue `2` then keeps the difference between the colors on its two sides, and this
-- difference is the signal that the line carries. The board has one row of `6 × 6` cells for each
-- variable, with its wire on vertex row `3` of the cells, one column of cells for each pair of
-- formula bits, with its wire on vertex column `3`, and a strip of two rows of squares at the
-- bottom, whose middle vertex row is a horizontal wire, the bus. The code `5` stands for a vertex
-- without a number.

-- The clues of a cell by the type of its pair seen from its variable. In the first two cells a `3`
-- at the crossing lowers both signals by `1` and a `1` further on each wire raises it again, so
-- that any two of the signals `0` and `1` cross. In the last two cells a `2` at the crossing keeps
-- both signals, and two signals `1` cannot cross there: in the last cell a wire of the pair that
-- carries `1` forces the signal `0` of the variable. In the third cell the signal of the variable
-- is lowered before the crossing and raised after it, and signals `-1` and `1` cannot cross: there
-- a wire of the pair that carries `1` forces the signal `1` of the variable.
private def rowClues : List (List (List ℕ)) :=
  [[[5, 5, 5, 2, 5, 5], [5, 5, 5, 2, 5, 5], [5, 5, 5, 2, 5, 5],
    [2, 2, 2, 3, 2, 1], [5, 5, 5, 2, 5, 5], [5, 5, 5, 1, 5, 5]],
   [[5, 5, 5, 2, 5, 5], [5, 5, 5, 2, 5, 5], [5, 5, 5, 2, 5, 5],
    [2, 2, 2, 3, 2, 1], [5, 5, 5, 2, 5, 5], [5, 5, 5, 1, 5, 5]],
   [[5, 5, 5, 2, 5, 5], [5, 5, 5, 2, 5, 5], [5, 5, 5, 2, 5, 5],
    [2, 2, 3, 2, 1, 2], [5, 5, 5, 2, 5, 5], [5, 5, 5, 2, 5, 5]],
   [[5, 5, 5, 2, 5, 5], [5, 5, 5, 2, 5, 5], [5, 5, 5, 2, 5, 5],
    [2, 2, 2, 2, 2, 2], [5, 5, 5, 2, 5, 5], [5, 5, 5, 2, 5, 5]]]

-- The clues of the bottom strip by the type of the pair. The end of a clause takes the signal of
-- the bus from `0` to `1`; at a literal the bus passes some of its signal on to the wire of the
-- pair. So the wires of the literals of a clause carry `1` in total.
private def busClues : List (List (List ℕ)) :=
  [[[5, 5, 5, 2, 5, 5], [2, 2, 3, 1, 1, 2], [5, 5, 5, 5, 5, 5]],
   [[5, 5, 5, 2, 5, 5], [2, 2, 2, 2, 2, 2], [5, 5, 5, 5, 5, 5]],
   [[5, 5, 5, 2, 5, 5], [2, 2, 2, 5, 2, 2], [5, 5, 5, 1, 5, 5]],
   [[5, 5, 5, 2, 5, 5], [2, 2, 2, 5, 2, 2], [5, 5, 5, 1, 5, 5]]]

private def look (tab : List (List (List ℕ))) (k r c : ℕ) : ℕ :=
  ((tab.getD k []).getD r []).getD c 5

-- The code of vertex `(r, c)`. The top, left and right sides of the board carry no number.
private def code (u : List Bool) (r c : ℕ) : ℕ :=
  if r = 0 ∨ c = 0 ∨ c = 6 * (u.length / 2) then 5
  else if r < 6 * u.length then look rowClues (kind u (r / 6) (c / 6)) (r % 6) (c % 6)
  else look busClues (typ u (c / 6)) (r - 6 * u.length) (c % 6)

private def num (k : ℕ) : Bool × ℕ := if k < 5 then (true, k) else (false, 0)

private def board (u : List Bool) : SlantInstance :=
  (List.range (6 * u.length + 3)).map fun r =>
    (List.range (6 * (u.length / 2) + 1)).map fun c => num (code u r c)

private theorem height_board (u : List Bool) : height (board u) = 6 * u.length + 2 := by
  simp [height, board]

private theorem headD_board (u : List Bool) : ((board u).headD []).length =
    6 * (u.length / 2) + 1 := by
  simp [board, List.range_succ_eq_map]

private theorem width_board (u : List Bool) : width (board u) = 6 * (u.length / 2) := by
  rw [width, headD_board, Nat.add_sub_cancel]

private theorem clue_board {u : List Bool} {r c : ℕ} (hr : r ≤ 6 * u.length + 2)
    (hc : c ≤ 6 * (u.length / 2)) : clue (board u) r c = num (code u r c) := by
  have h₁ : r < 6 * u.length + 3 := by omega
  have h₂ : c < 6 * (u.length / 2) + 1 := by omega
  simp [clue, board, List.getD_eq_getElem?_getD, h₁, h₂]

private theorem wellFormed_board {u : List Bool} (hu : 2 ≤ u.length) : WellFormed (board u) := by
  refine ⟨by simp [board], by rw [headD_board]; omega, fun row hrow => ?_, fun row hrow v hv => ?_⟩
  · rw [headD_board]
    obtain ⟨r, -, rfl⟩ := List.mem_map.mp hrow
    simp
  · obtain ⟨r, -, rfl⟩ := List.mem_map.mp hrow
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp hv
    unfold num
    split_ifs <;> simp
    omega

private theorem code_row {u : List Bool} {i t r c : ℕ} (hi : i < u.length) (ht : t < u.length / 2)
    (hr : r < 6) (hc : c < 6) (hr' : 0 < 6 * i + r) (hc' : 0 < 6 * t + c) :
    code u (6 * i + r) (6 * t + c) = look rowClues (kind u i t) r c := by
  rw [code, ite_eq_right (by omega), ite_eq_left (by omega), show (6 * i + r) / 6 = i by omega,
    show (6 * i + r) % 6 = r by omega, show (6 * t + c) / 6 = t by omega,
    show (6 * t + c) % 6 = c by omega]

private theorem code_bus {u : List Bool} {t r c : ℕ} (ht : t < u.length / 2) (hc : c < 6)
    (hc' : 0 < 6 * t + c) :
    code u (6 * u.length + r) (6 * t + c) = look busClues (typ u t) r c := by
  rw [code, ite_eq_right (by omega), ite_eq_right (by omega),
    show 6 * u.length + r - 6 * u.length = r by omega, show (6 * t + c) / 6 = t by omega,
    show (6 * t + c) % 6 = c by omega]

/-! ### The number of diagonals at a vertex -/

private theorem toNat_ite (b : Bool) : (if b = true then 1 else 0) = b.toNat := by cases b <;> rfl

private theorem toNat_ite' (b : Bool) : (if b = false then 1 else 0) = 1 - b.toNat := by
  cases b <;> rfl

private theorem deg_inner {H W : ℕ} (d : ℕ → ℕ → Bool) {r c : ℕ} (hr : r + 1 < H)
    (hc : c + 1 < W) : ((diagGraph H W d).neighborSet (r + 1, c + 1)).ncard =
      (d (r + 1) (c + 1)).toNat + (1 - (d (r + 1) c).toNat) + (1 - (d r (c + 1)).toNat) +
        (d r c).toNat := by
  have h₁ : r < H := by omega
  have h₂ : c < W := by omega
  simp [ncard_neighborSet_diagGraph, hr, hc, h₁, h₂, toNat_ite, toNat_ite']

private theorem deg_bottom {W : ℕ} (d : ℕ → ℕ → Bool) {r c : ℕ} (hc : c + 1 < W) :
    ((diagGraph (r + 1) W d).neighborSet (r + 1, c + 1)).ncard =
      (1 - (d r (c + 1)).toNat) + (d r c).toNat := by
  have h₂ : c < W := by omega
  simp [ncard_neighborSet_diagGraph, hc, h₂, toNat_ite, toNat_ite']

/-! ### Reading an assignment off a solved board -/

section sound

variable {u : List Bool} {d : ℕ → ℕ → Bool}

-- The clue at an inner vertex, as an equation between the four colors around it.
private theorem eqn (hd : Solves (board u) d) {r c k : ℕ} (hr : r + 1 < 6 * u.length + 2)
    (hc : c + 1 < 6 * (u.length / 2)) (hk : code u (r + 1) (c + 1) = k) (hk' : k < 5) :
    ((d r c).toNat : ℤ) + (d (r + 1) (c + 1)).toNat - (d r (c + 1)).toNat - (d (r + 1) c).toNat =
      k - 2 := by
  have h := hd.2 (r + 1) (by rw [height_board]; omega) (c + 1) (by rw [width_board]; omega)
  rw [clue_board (by omega) (by omega), hk, num, ite_eq_left hk', height_board, width_board,
    deg_inner d hr hc] at h
  have := h rfl
  have := (d r c).toNat_le
  have := (d r (c + 1)).toNat_le
  have := (d (r + 1) c).toNat_le
  have := (d (r + 1) (c + 1)).toNat_le
  omega

-- The signals: on the wire of variable `i` at column `c`, on the wire of pair `t` at row `r`, and
-- on the bus at column `c`.
private def sigH (d : ℕ → ℕ → Bool) (r c : ℕ) : ℤ := (d r c).toNat - (d (r + 1) c).toNat

private def sigV (d : ℕ → ℕ → Bool) (r c : ℕ) : ℤ := (d r c).toNat - (d r (c + 1)).toNat

private theorem sigH_step (hd : Solves (board u) d) {r c k : ℕ} (hr : r + 1 < 6 * u.length + 2)
    (hc : c + 1 < 6 * (u.length / 2)) (hk : code u (r + 1) (c + 1) = k) (hk' : k < 5) :
    sigH d r c - sigH d r (c + 1) = k - 2 := by
  have := eqn hd hr hc hk hk'
  unfold sigH
  omega

private theorem sigV_step (hd : Solves (board u) d) {r c k : ℕ} (hr : r + 1 < 6 * u.length + 2)
    (hc : c + 1 < 6 * (u.length / 2)) (hk : code u (r + 1) (c + 1) = k) (hk' : k < 5) :
    sigV d r c - sigV d (r + 1) c = k - 2 := by
  have := eqn hd hr hc hk hk'
  unfold sigV
  omega

-- The clues on the two wires of a cell: together they leave both signals unchanged, and the first
-- two on the wire of the variable lower its signal by `1` when the pair is a positive literal.
private theorem wire_clues : ∀ k < 4,
    ((∀ c < 5, look rowClues k 3 (c + 1) < 5) ∧ look rowClues k 3 1 + look rowClues k 3 2 +
        look rowClues k 3 3 + look rowClues k 3 4 + look rowClues k 3 5 = 10 ∧
      (k = 2 → look rowClues k 3 1 + look rowClues k 3 2 = 5) ∧
      (k = 3 → look rowClues k 3 1 + look rowClues k 3 2 = 4)) ∧
    (∀ r < 5, look rowClues k (r + 1) 3 < 5) ∧ look rowClues k 1 3 + look rowClues k 2 3 +
        look rowClues k 3 3 + look rowClues k 4 3 + look rowClues k 5 3 = 10 ∧
      look rowClues k 1 3 + look rowClues k 2 3 = 4 := by decide

private theorem sigH_cell (hd : Solves (board u) d) {i t : ℕ} (hi : i < u.length)
    (ht : t < u.length / 2) : sigH d (6 * i + 2) (6 * t + 5) = sigH d (6 * i + 2) (6 * t) ∧
      (kind u i t = 2 → sigH d (6 * i + 2) (6 * t + 2) = sigH d (6 * i + 2) (6 * t) - 1) ∧
      (kind u i t = 3 → sigH d (6 * i + 2) (6 * t + 2) = sigH d (6 * i + 2) (6 * t)) := by
  obtain ⟨⟨hl, h₁, h₂, h₃⟩, -⟩ := wire_clues _ (kind_lt u i t)
  have hs (c : ℕ) (hc : c < 5) : sigH d (6 * i + 2) (6 * t + c) -
      sigH d (6 * i + 2) (6 * t + (c + 1)) = look rowClues (kind u i t) 3 (c + 1) - 2 :=
    sigH_step (r := 6 * i + 2) (c := 6 * t + c) hd (by omega) (by omega)
      (code_row (r := 3) (c := c + 1) hi ht (by omega) (by omega) (by omega) (by omega)) (hl c hc)
  have s₀ := hs 0 (by omega)
  have s₁ := hs 1 (by omega)
  have s₂ := hs 2 (by omega)
  have s₃ := hs 3 (by omega)
  have s₄ := hs 4 (by omega)
  simp only [Nat.reduceAdd, Nat.add_zero] at s₀ s₁ s₂ s₃ s₄
  exact ⟨by omega, fun h => by have := h₂ h; omega, fun h => by have := h₃ h; omega⟩

private theorem sigH_const (hd : Solves (board u) d) {i t : ℕ} (hi : i < u.length)
    (ht : t < u.length / 2) : sigH d (6 * i + 2) (6 * t) = sigH d (6 * i + 2) 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h := sigH_step (k := 2) hd (r := 6 * i + 2) (c := 6 * t + 5) (by omega) (by omega) (by
      refine (code_row (t := t + 1) (r := 3) (c := 0) hi ht (by omega) (by omega) (by omega)
        (by omega)).trans ?_
      have := kind_lt u i (t + 1)
      interval_cases kind u i (t + 1) <;> rfl) (by omega)
    have h₅ := (sigH_cell hd hi (by omega : t < u.length / 2)).1
    have h₀ := ih (by omega)
    rw [show 6 * t + 5 + 1 = 6 * (t + 1) by omega] at h
    omega

private theorem sigV_cell (hd : Solves (board u) d) {i t : ℕ} (hi : i < u.length)
    (ht : t < u.length / 2) : sigV d (6 * i + 5) (6 * t + 2) = sigV d (6 * i) (6 * t + 2) ∧
      sigV d (6 * i + 2) (6 * t + 2) = sigV d (6 * i) (6 * t + 2) := by
  obtain ⟨-, hl, h₁, h₂⟩ := wire_clues _ (kind_lt u i t)
  have hs (r : ℕ) (hr : r < 5) : sigV d (6 * i + r) (6 * t + 2) -
      sigV d (6 * i + (r + 1)) (6 * t + 2) = look rowClues (kind u i t) (r + 1) 3 - 2 :=
    sigV_step (r := 6 * i + r) (c := 6 * t + 2) hd (by omega) (by omega)
      (code_row (r := r + 1) (c := 3) hi ht (by omega) (by omega) (by omega) (by omega)) (hl r hr)
  have s₀ := hs 0 (by omega)
  have s₁ := hs 1 (by omega)
  have s₂ := hs 2 (by omega)
  have s₃ := hs 3 (by omega)
  have s₄ := hs 4 (by omega)
  simp only [Nat.reduceAdd, Nat.add_zero] at s₀ s₁ s₂ s₃ s₄
  exact ⟨by omega, by omega⟩

private theorem sigV_const (hd : Solves (board u) d) {i t : ℕ} (hi : i ≤ u.length)
    (ht : t < u.length / 2) : sigV d (6 * i) (6 * t + 2) = sigV d 0 (6 * t + 2) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hc : code u (6 * i + 5 + 1) (6 * t + 2 + 1) = 2 := by
      by_cases hn : i + 1 < u.length
      · refine (code_row (i := i + 1) (r := 0) (c := 3) hn ht (by omega) (by omega) (by omega)
          (by omega)).trans ?_
        have := kind_lt u (i + 1) t
        interval_cases kind u (i + 1) t <;> rfl
      · rw [show 6 * i + 5 + 1 = 6 * u.length + 0 by omega]
        refine (code_bus (r := 0) (c := 3) ht (by omega) (by omega)).trans ?_
        have := typ_lt u t
        interval_cases typ u t <;> rfl
    have h := sigV_step hd (by omega) (by omega) hc (by omega)
    have h₅ := (sigV_cell hd (by omega : i < u.length) ht).1
    have h₀ := ih (by omega)
    rw [show 6 * i + 5 + 1 = 6 * (i + 1) by omega] at h
    omega

-- A literal wire that carries `1` makes its literal true.
private theorem literal_true (hd : Solves (board u) d) {t : ℕ} (ht : t < u.length / 2)
    (he : sigV d 0 (6 * t + 2) = 1) :
    (typ u t = 2 → sigH d (6 * slot u t + 2) 0 = 1) ∧
      (typ u t = 3 → sigH d (6 * slot u t + 2) 0 ≠ 1) := by
  have hs := slot_le u t
  have hi : slot u t < u.length := by omega
  have hk : kind u (slot u t) t = typ u t := by simp [kind]
  obtain ⟨-, h₂, h₃⟩ := sigH_cell hd hi ht
  have hv := (sigV_cell hd hi ht).2.trans (sigV_const hd hi.le ht)
  rw [hk] at h₂ h₃
  rw [sigH_const hd hi ht] at h₂ h₃
  have hq (h : typ u t = 2 ∨ typ u t = 3) := eqn (k := 2) hd (r := 6 * slot u t + 2)
    (c := 6 * t + 2) (by omega) (by omega) (by
      refine (code_row (r := 3) (c := 3) hi ht (by omega) (by omega) (by omega)
        (by omega)).trans ?_
      rw [hk]
      rcases h with h | h <;> rw [h] <;> rfl) (by omega)
  have b₁ := (d (6 * slot u t + 2) (6 * t + 2)).toNat_le
  have b₂ := (d (6 * slot u t + 2) (6 * t + 2 + 1)).toNat_le
  have b₃ := (d (6 * slot u t + 2 + 1) (6 * t + 2)).toNat_le
  unfold sigH at h₂ h₃ ⊢
  unfold sigV at hv he
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := h₂ h
    have := hq (Or.inl h)
    omega
  · have := h₃ h
    have := hq (Or.inr h)
    omega

private theorem sigH_bound (d : ℕ → ℕ → Bool) (r c : ℕ) : -1 ≤ sigH d r c ∧ sigH d r c ≤ 1 := by
  have := (d r c).toNat_le
  have := (d (r + 1) c).toNat_le
  unfold sigH
  omega

-- One cell of the bus. At the end of a clause the signal is `0` before the pair and `1` after it;
-- an empty slot keeps the signal; a literal takes off the part that its own wire carries.
private theorem bus_step (hd : Solves (board u) d) {t : ℕ} (ht : t < u.length / 2) :
    (typ u t = 0 → sigH d (6 * u.length) (6 * t) = 0) ∧
      (t + 1 < u.length / 2 → sigH d (6 * u.length) (6 * (t + 1)) =
        if typ u t = 0 then 1 else if typ u t = 1 then sigH d (6 * u.length) (6 * t)
        else sigH d (6 * u.length) (6 * t) - sigV d 0 (6 * t + 2)) := by
  have hs (c k : ℕ) (hc : c < 5) (hk : look busClues (typ u t) 1 (c + 1) = k) (hk' : k < 5) :
      sigH d (6 * u.length) (6 * t + c) - sigH d (6 * u.length) (6 * t + c + 1) = k - 2 :=
    sigH_step hd (by omega) (by omega)
      ((code_bus ht (by omega) (by omega)).trans hk) hk'
  have hside (h : t + 1 < u.length / 2) :
      sigH d (6 * u.length) (6 * t + 5) = sigH d (6 * u.length) (6 * (t + 1)) := by
    have := sigH_step (k := 2) hd (r := 6 * u.length) (c := 6 * t + 5) (by omega) (by omega) (by
      refine (code_bus (t := t + 1) (r := 1) (c := 0) h (by omega) (by omega)).trans ?_
      have := typ_lt u (t + 1)
      interval_cases typ u (t + 1) <;> rfl) (by omega)
    rw [show 6 * t + 5 + 1 = 6 * (t + 1) by omega] at this
    omega
  have hk := typ_lt u t
  have h₀ := hs 0 2 (by omega) (by interval_cases typ u t <;> rfl) (by omega)
  have h₄ := hs 4 2 (by omega) (by interval_cases typ u t <;> rfl) (by omega)
  simp only [Nat.add_assoc, Nat.reduceAdd, Nat.add_zero] at h₀ h₄
  have b₀ := sigH_bound d (6 * u.length) (6 * t + 2)
  have b₁ := sigH_bound d (6 * u.length) (6 * t + 4)
  rcases Nat.lt_or_ge (typ u t) 2 with h | h
  · rcases (by omega : typ u t = 0 ∨ typ u t = 1) with h' | h' <;> simp only [h'] at hs ⊢
    · have h₁ := hs 1 3 (by omega) rfl (by omega)
      have h₂ := hs 2 1 (by omega) rfl (by omega)
      have h₃ := hs 3 1 (by omega) rfl (by omega)
      simp only [Nat.add_assoc, Nat.reduceAdd] at h₁ h₂ h₃
      refine ⟨fun _ => by omega, fun hn => ?_⟩
      have := hside hn
      simp only [↓reduceIte]
      omega
    · have h₁ := hs 1 2 (by omega) rfl (by omega)
      have h₂ := hs 2 2 (by omega) rfl (by omega)
      have h₃ := hs 3 2 (by omega) rfl (by omega)
      simp only [Nat.add_assoc, Nat.reduceAdd] at h₁ h₂ h₃
      refine ⟨fun h => by omega, fun hn => ?_⟩
      have := hside hn
      simp only [one_ne_zero, ↓reduceIte]
      omega
  · have h₁ := hs 1 2 (by omega) (by interval_cases typ u t <;> rfl) (by omega)
    have h₃ := hs 3 2 (by omega) (by interval_cases typ u t <;> rfl) (by omega)
    simp only [Nat.add_assoc, Nat.reduceAdd] at h₁ h₃
    refine ⟨fun h => by omega, fun hn => ?_⟩
    have := hside hn
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    -- the blank bus vertex sits above a border vertex with clue `1`
    have hv := sigV_const hd le_rfl ht
    have hb := hd.2 (6 * u.length + 1 + 1) (by rw [height_board]) (6 * t + 2 + 1)
      (by rw [width_board]; omega)
    have hc : code u (6 * u.length + 1 + 1) (6 * t + 2 + 1) = 1 := by
      refine (code_bus (r := 2) (c := 3) ht (by omega) (by omega)).trans ?_
      interval_cases typ u t <;> rfl
    rw [clue_board (by omega) (by omega), hc, height_board, width_board,
      deg_bottom d (by omega)] at hb
    have hb' : (1 - (d (6 * u.length + 1) (6 * t + 2 + 1)).toNat) +
      (d (6 * u.length + 1) (6 * t + 2)).toNat = 1 := hb rfl
    have := (d (6 * u.length + 1) (6 * t + 2 + 1)).toNat_le
    unfold sigH at *
    unfold sigV at hv ⊢
    simp only [Nat.add_assoc, Nat.reduceAdd] at *
    omega

private theorem getD_drop {u : List Bool} {t : ℕ} (ht : t < u.length / 2) :
    u.drop (2 * t) = u.getD (2 * t) false :: u.getD (2 * t + 1) false :: u.drop (2 * (t + 1)) := by
  rw [List.drop_eq_getElem_cons (by omega : 2 * t < u.length),
    List.drop_eq_getElem_cons (by omega : 2 * t + 1 < u.length),
    List.getD_eq_getElem _ _ (by omega : 2 * t < u.length),
    List.getD_eq_getElem _ _ (by omega : 2 * t + 1 < u.length)]
  rfl

-- One step of the scan of the formula, by the type of the pair.
private theorem evalIdx_step {u : List Bool} (a : List Bool) {t : ℕ} (ht : t < u.length / 2)
    (fl : Bool) : evalIdx (u.drop (2 * t)) a (slot u t) fl =
      if typ u t = 0 then fl && evalIdx (u.drop (2 * (t + 1))) a (slot u (t + 1)) false
      else evalIdx (u.drop (2 * (t + 1))) a (slot u (t + 1))
        (if typ u t = 1 then fl else fl || a[slot u t]? == some (decide (typ u t = 2))) := by
  have hs : slot u (t + 1) = if typ u t = 0 then 0 else slot u t + 1 := rfl
  rw [getD_drop ht, hs]
  cases h₀ : u.getD (2 * t) false <;> cases h₁ : u.getD (2 * t + 1) false
  · rw [show typ u t = 0 by rw [typ, h₀, h₁]; rfl]; simp [evalIdx]
  · rw [show typ u t = 1 by rw [typ, h₀, h₁]; rfl]; simp [evalIdx]
  · rw [show typ u t = 2 by rw [typ, h₀, h₁]; rfl]; simp [evalIdx]
  · rw [show typ u t = 3 by rw [typ, h₀, h₁]; rfl]; simp [evalIdx]

private theorem evalIdx_end {u : List Bool} (a : List Bool) (j : ℕ) (fl : Bool) :
    evalIdx (u.drop (2 * (u.length / 2))) a j fl = true := by
  have h : (u.drop (2 * (u.length / 2))).length ≤ 1 := by rw [List.length_drop]; omega
  match u.drop (2 * (u.length / 2)), h with
  | [], _ => simp [evalIdx]
  | [_], _ => simp [evalIdx]

-- The signals of the variables on the left side of a solved board give a satisfying assignment.
private theorem sound (hd : Solves (board u) d) : ∃ a : List Bool, evalIdx u a 0 true = true := by
  let a := (List.range u.length).map fun i => decide (sigH d (6 * i + 2) 0 = 1)
  have key : ∀ m t, t + m = u.length / 2 → ∀ fl,
      (t < u.length / 2 → sigH d (6 * u.length) (6 * t) ≤ 0 → fl = true) →
        evalIdx (u.drop (2 * t)) a (slot u t) fl = true := by
    intro m
    induction m with
    | zero =>
      intro t ht fl _
      rw [show t = u.length / 2 by omega]
      exact evalIdx_end a _ fl
    | succ m ih =>
      intro t ht fl hfl
      have ht' : t < u.length / 2 := by omega
      obtain ⟨h₀, h₁⟩ := bus_step hd ht'
      rw [evalIdx_step a ht']
      split_ifs with h h'
      · rw [hfl ht' (h₀ h).le, Bool.true_and]
        refine ih (t + 1) (by omega) false fun hn hle => ?_
        rw [h₁ hn, ite_eq_left h] at hle
        omega
      · refine ih (t + 1) (by omega) fl fun hn hle => hfl ht' ?_
        rwa [h₁ hn, ite_eq_right h, ite_eq_left h'] at hle
      · refine ih (t + 1) (by omega) _ fun hn hle => ?_
        rw [h₁ hn, ite_eq_right h, ite_eq_right h'] at hle
        rcases (by omega : sigH d (6 * u.length) (6 * t) ≤ 0 ∨
          0 < sigH d (6 * u.length) (6 * t)) with hb | hb
        · rw [hfl ht' hb, Bool.true_or]
        · have he : sigV d 0 (6 * t + 2) = 1 := by
            have := (d 0 (6 * t + 2)).toNat_le
            unfold sigV at hle ⊢
            omega
          obtain ⟨h₂, h₃⟩ := literal_true hd ht' he
          have hs := slot_le u t
          have hj : slot u t < u.length := by omega
          have hlt := typ_lt u t
          rw [show a[slot u t]? = some (decide (sigH d (6 * slot u t + 2) 0 = 1)) by
            simp [a, hj]]
          rcases (by omega : typ u t = 2 ∨ typ u t = 3) with h₄ | h₄
          · simp [h₄, h₂ h₄]
          · simp [h₄, h₃ h₄]
  exact ⟨a, by simpa [slot] using key (u.length / 2) 0 (by omega) true fun _ _ => rfl⟩

end sound

/-! ### The fillings of the cells -/

-- A filled cell is a list with one triple of numerals for each row of its vertices. The digits of
-- the first numeral are the colors of the six squares below that row, `1` for `true`. The digits
-- of the second are the potentials of the seven vertices of the row, and those of the third point
-- from these vertices to their parents: `1` up left, `2` up right, `3` down left, `4` down right.
-- The arguments are the type of the pair seen from the variable, the value `x` of the variable
-- and the signal `e` of the wire of the pair. The potentials and the directions on the sides of a
-- cell depend only on the signal of the wire that crosses the side.
private def rowT (k : ℕ) (x e : Bool) : List (ℕ × ℕ × ℕ) :=
  match k, x, e with
  | 2, false, false => [(1111, 4465424, 2344242), (111110, 5515405, 3244413),
      (100001, 2225462, 4113344), (101101, 6165056, 4244244), (1100, 4565434, 3244233),
      (1, 4535454, 2233342), (0, 4465424, 2344242)]
  | 2, true, false => [(11111, 4465424, 2344242), (110010, 6415616, 4413414),
      (111111, 5565255, 4442424), (1100, 1445011, 1344131), (101110, 6363406, 4244424),
      (0, 525250, 3233323), (0, 4465424, 2344242)]
  | 2, true, true => [(1001, 4445054, 2332342), (111000, 6541416, 4441234),
      (111011, 5543455, 4442424), (1000, 1443031, 1332331), (111010, 6531406, 4441424),
      (11010, 562650, 3442423), (0, 4445054, 2332342)]
  | 3, false, false => [(11111, 4465424, 2344242), (110000, 5315415, 3413313),
      (101101, 2165062, 4144244), (101101, 6165456, 4244244), (1100, 4565434, 3244233),
      (1, 4525454, 2233342), (0, 4465424, 2344242)]
  | 3, false, true => [(1001, 4445054, 2332342), (111000, 5611415, 3441233),
      (101011, 2153562, 4142444), (101011, 6264646, 4242444), (1000, 4545054, 3232333),
      (11011, 4521654, 2441442), (0, 4445054, 2332342)]
  | 3, true, false => [(1111, 4465424, 2344242), (101110, 6365616, 4244414),
      (111111, 5545555, 4244424), (0, 1424441, 1313331), (101110, 6165506, 4244424),
      (0, 505450, 3233323), (0, 4465424, 2344242)]
  | _, false, false => [(1111, 4465424, 2344242), (111110, 5525615, 3244413),
      (100001, 2223462, 4113344), (100111, 6145416, 4234244), (10110, 4543414, 3423413),
      (11101, 4565054, 2444142), (0, 4465424, 2344242)]
  | _, false, true => [(1001, 4445054, 2332342), (111000, 5541415, 3441233),
      (101001, 2263262, 4142344), (101111, 6565516, 4244244), (10, 4505424, 3233413),
      (11011, 4560654, 2442442), (0, 4445054, 2332342)]
  | _, true, false => [(11111, 4465424, 2344242), (110000, 6315416, 4413314),
      (111101, 5565055, 4444224), (100, 1455451, 1334231), (110110, 6613606, 4423424),
      (11100, 565050, 3444123), (0, 4465424, 2344242)]
  | _, true, true => [(1001, 4445054, 2332342), (111001, 6521466, 4441244),
      (111001, 5543545, 4442234), (0, 1444551, 1332331), (111110, 6536606, 4424424),
      (11010, 540650, 3441423), (0, 4445054, 2332342)]

-- The same for the bottom strip, by the type of the pair, the signal `b` of the bus on the left
-- side and the signal `e` of the wire of the pair.
private def busT (k : ℕ) (b e : Bool) : List (ℕ × ℕ × ℕ) :=
  match k, b, e with
  | 0, false, _ => [(11, 4465424, 2344242), (1000, 5142011, 2222311), (0, 261000, 2211222)]
  | _, false, _ => [(0, 4465424, 2344242), (0, 5113115, 2222222), (0, 20030, 2222222)]
  | _, true, false => [(111111, 4465424, 2344242), (0, 1115111, 1111111), (0, 0, 2222222)]
  | _, true, true => [(111000, 4445054, 2332342), (0, 1111135, 1111222), (0, 230, 2222222)]

private def col (T : List (ℕ × ℕ × ℕ)) (r c : ℕ) : Bool :=
  (T.getD r (0, 0, 0)).1 / 10 ^ (5 - c) % 10 == 1

-- The potential and the direction of a vertex.
private def pd (T : List (ℕ × ℕ × ℕ)) (r c : ℕ) : ℕ × ℕ :=
  ((T.getD r (0, 0, 0)).2.1 / 10 ^ (6 - c) % 10, (T.getD r (0, 0, 0)).2.2 / 10 ^ (6 - c) % 10)

-- The combinations that occur.
private def rowOk (k : ℕ) (x e : Bool) : Bool := !(k == 2 && !x && e) && !(k == 3 && x && e)

private def busOk (k : ℕ) (b e : Bool) : Bool :=
  (!(k == 0) || !b) && (!e || (b && decide (2 ≤ k)))

-- The signal of the bus on the right side.
private def next (k : ℕ) (b e : Bool) : Bool := if k = 0 then true else b && !e

-- The diagonal of the square `(r, c)` joins a vertex to its parent, and the row plus the column
-- plus the potential increases towards the parent.
private def EdgeOk (T : List (ℕ × ℕ × ℕ)) (r c : ℕ) : Prop :=
  if col T r c then
    ((pd T r c).2 = 4 ∧ (pd T r c).1 < (pd T (r + 1) (c + 1)).1 + 2) ∨
      ((pd T (r + 1) (c + 1)).2 = 1 ∧ (pd T (r + 1) (c + 1)).1 + 2 < (pd T r c).1)
  else
    ((pd T r (c + 1)).2 = 3 ∧ (pd T r (c + 1)).1 < (pd T (r + 1) c).1) ∨
      ((pd T (r + 1) c).2 = 2 ∧ (pd T (r + 1) c).1 < (pd T r (c + 1)).1)

private instance instDecidableEdgeOk (T : List (ℕ × ℕ × ℕ)) (r c : ℕ) :
    Decidable (EdgeOk T r c) := by
  unfold EdgeOk; infer_instance

-- The number of diagonals at the vertex between the squares `(r, c)` and `(r + 1, c + 1)`.
private def cnt (T : List (ℕ × ℕ × ℕ)) (r c : ℕ) : ℕ :=
  (col T (r + 1) (c + 1)).toNat + (1 - (col T (r + 1) c).toNat) + (1 - (col T r (c + 1)).toNat) +
    (col T r c).toNat

private theorem row_edges : ∀ k < 4, ∀ x e, rowOk k x e = true →
    ∀ r < 6, ∀ c < 6, EdgeOk (rowT k x e) r c := by decide

private theorem bus_edges : ∀ k < 4, ∀ b e, busOk k b e = true →
    ∀ r < 2, ∀ c < 6, EdgeOk (busT k b e) r c := by decide

private theorem row_clues : ∀ k < 4, ∀ x e, rowOk k x e = true → ∀ r < 5, ∀ c < 5,
    look rowClues k (r + 1) (c + 1) < 5 →
      cnt (rowT k x e) r c = look rowClues k (r + 1) (c + 1) := by decide

private theorem bus_clues : ∀ k < 4, ∀ b e, busOk k b e = true → ∀ c < 5,
    look busClues k 1 (c + 1) < 5 → cnt (busT k b e) 0 c = look busClues k 1 (c + 1) := by decide

/-! ### The sides of the cells -/

-- The colors next to a wire at a side differ by its signal.
private theorem row_sig : ∀ k < 4, ∀ x e, rowOk k x e = true →
    ((col (rowT k x e) 2 0).toNat = (col (rowT k x e) 3 0).toNat + x.toNat ∧
      (col (rowT k x e) 2 5).toNat = (col (rowT k x e) 3 5).toNat + x.toNat) ∧
    (col (rowT k x e) 0 2).toNat = (col (rowT k x e) 0 3).toNat + e.toNat ∧
      (col (rowT k x e) 5 2).toNat = (col (rowT k x e) 5 3).toNat + e.toNat := by decide

private theorem bus_sig : ∀ k < 4, ∀ b e, busOk k b e = true →
    ((col (busT k b e) 0 0).toNat = (col (busT k b e) 1 0).toNat + b.toNat ∧
      (col (busT k b e) 0 5).toNat = (col (busT k b e) 1 5).toNat + (next k b e).toNat) ∧
    (col (busT k b e) 0 2).toNat = (col (busT k b e) 0 3).toNat + e.toNat ∧
      (2 ≤ k → col (busT k b e) 1 2 = col (busT k b e) 1 3) := by decide

-- The numbered vertices on the sides of the cells are those of the wires.
private theorem row_side : ∀ k < 4, (∀ c < 6, look rowClues k 0 c < 5 →
      c = 3 ∧ look rowClues k 0 c = 2) ∧
    ∀ r < 6, look rowClues k r 0 < 5 → r = 3 ∧ look rowClues k r 0 = 2 := by decide

private theorem bus_side : ∀ k < 4, (∀ c < 6, look busClues k 0 c < 5 →
      c = 3 ∧ look busClues k 0 c = 2) ∧ look busClues k 1 0 = 2 ∧
    ∀ c < 6, look busClues k 2 c < 5 → c = 3 ∧ look busClues k 2 c = 1 ∧ 2 ≤ k := by decide

-- The potentials and the directions on a side are those of the empty cell with the same signal.
private theorem row_left_right : ∀ k < 4, ∀ x e, ∀ r < 7,
    pd (rowT k x e) r 0 = pd (rowT 0 x false) r 0 ∧
      pd (rowT k x e) r 6 = pd (rowT 0 x false) r 0 := by decide

private theorem row_top_bottom : ∀ k < 4, ∀ x e, ∀ c < 7,
    pd (rowT k x e) 0 c = pd (rowT 0 false e) 0 c ∧
      pd (rowT k x e) 6 c = pd (rowT 0 false e) 0 c := by decide

private theorem bus_top : ∀ k < 4, ∀ b e, busOk k b e = true → ∀ c < 7,
    pd (busT k b e) 0 c = pd (rowT 0 false e) 0 c := by decide

private theorem bus_left_right : ∀ k < 4, ∀ b e, ∀ r < 3,
    pd (busT k b e) r 0 = pd (busT 1 b false) r 0 ∧
      (busOk k b e = true → pd (busT k b e) r 6 = pd (busT 1 (next k b e) false) r 0) := by decide

private theorem corner : ∀ e e' b, pd (rowT 0 false e) 0 0 = pd (rowT 0 false e') 0 6 ∧
    pd (busT 1 b false) 0 0 = pd (rowT 0 false e') 0 6 := by decide

/-! ### Filling the board from an assignment -/

section complete

variable {u : List Bool} {x b e : ℕ → Bool}

-- The value at `(r, c)` of a map on the cells: `x i` is the value of variable `i`, `b t` the signal
-- of the bus before the pair `t` and `e t` the signal of the wire of this pair.
private def glob {β : Type} (f : List (ℕ × ℕ × ℕ) → ℕ → ℕ → β) (u : List Bool) (x b e : ℕ → Bool)
    (r c : ℕ) : β :=
  if r < 6 * u.length then f (rowT (kind u (r / 6) (c / 6)) (x (r / 6)) (e (c / 6))) (r % 6) (c % 6)
  else f (busT (typ u (c / 6)) (b (c / 6)) (e (c / 6))) (r - 6 * u.length) (c % 6)

private theorem glob_row {β : Type} (f : List (ℕ × ℕ × ℕ) → ℕ → ℕ → β) {i r c : ℕ} (t : ℕ)
    (hi : i < u.length) (hr : r < 6) (hc : c < 6) :
    glob f u x b e (6 * i + r) (6 * t + c) = f (rowT (kind u i t) (x i) (e t)) r c := by
  rw [glob, ite_eq_left (by omega), show (6 * i + r) / 6 = i by omega,
    show (6 * i + r) % 6 = r by omega, show (6 * t + c) / 6 = t by omega,
    show (6 * t + c) % 6 = c by omega]

private theorem glob_bus {β : Type} (f : List (ℕ × ℕ × ℕ) → ℕ → ℕ → β) {c : ℕ} (r t : ℕ)
    (hc : c < 6) :
    glob f u x b e (6 * u.length + r) (6 * t + c) = f (busT (typ u t) (b t) (e t)) r c := by
  rw [glob, ite_eq_right (by omega), show 6 * u.length + r - 6 * u.length = r by omega,
    show (6 * t + c) / 6 = t by omega, show (6 * t + c) % 6 = c by omega]

-- The signals of a filled board that follow the scan of the formula under the values `x`.
private structure Run (u : List Bool) (x b e : ℕ → Bool) : Prop where
  step : ∀ t, b (t + 1) = next (typ u t) (b t) (e t)
  row : ∀ i t, rowOk (kind u i t) (x i) (e t) = true
  bus : ∀ t < u.length / 2, busOk (typ u t) (b t) (e t) = true

private theorem pd_row (h : Run u x b e) {i t r c : ℕ} (hi : i < u.length) (ht : t < u.length / 2)
    (hr : r ≤ 6) (hc : c ≤ 6) : glob pd u x b e (6 * i + r) (6 * t + c) =
      pd (rowT (kind u i t) (x i) (e t)) r c := by
  have hk := kind_lt u i t
  rcases hr.lt_or_eq with hr | rfl
  · rcases hc.lt_or_eq with hc | rfl
    · exact glob_row pd t hi hr hc
    · rw [show 6 * t + 6 = 6 * (t + 1) + 0 by omega, glob_row pd (t + 1) hi hr (by omega),
        (row_left_right _ (kind_lt u i (t + 1)) _ _ r (by omega)).1,
        (row_left_right _ hk _ _ r (by omega)).2]
  · rw [(row_top_bottom _ hk _ _ c (by omega)).2]
    by_cases hn : i + 1 < u.length
    · rw [show 6 * i + 6 = 6 * (i + 1) + 0 by omega]
      rcases hc.lt_or_eq with hc | rfl
      · rw [glob_row pd t hn (by omega) hc,
          (row_top_bottom _ (kind_lt u (i + 1) t) _ _ c (by omega)).1]
      · rw [show 6 * t + 6 = 6 * (t + 1) + 0 by omega, glob_row pd (t + 1) hn (by omega) (by omega),
          (row_top_bottom _ (kind_lt u (i + 1) (t + 1)) _ _ 0 (by omega)).1]
        exact (corner _ _ false).1
    · rw [show 6 * i + 6 = 6 * u.length + 0 by omega]
      rcases hc.lt_or_eq with hc | rfl
      · rw [glob_bus pd 0 t hc, bus_top _ (typ_lt u t) _ _ (h.bus t ht) c (by omega)]
      · rw [show 6 * t + 6 = 6 * (t + 1) + 0 by omega, glob_bus pd 0 (t + 1) (by omega),
          (bus_left_right _ (typ_lt u (t + 1)) _ _ 0 (by omega)).1]
        exact (corner false _ _).2

private theorem pd_bus (h : Run u x b e) {t r c : ℕ} (ht : t < u.length / 2) (hr : r < 3)
    (hc : c ≤ 6) : glob pd u x b e (6 * u.length + r) (6 * t + c) =
      pd (busT (typ u t) (b t) (e t)) r c := by
  rcases hc.lt_or_eq with hc | rfl
  · exact glob_bus pd r t hc
  · rw [show 6 * t + 6 = 6 * (t + 1) + 0 by omega, glob_bus pd r (t + 1) (by omega),
      (bus_left_right _ (typ_lt u (t + 1)) _ _ r hr).1, h.step,
      (bus_left_right _ (typ_lt u t) _ _ r hr).2 (h.bus t ht)]

-- The parent of a vertex.
private def par (g : ℕ → ℕ → ℕ × ℕ) (v : ℕ × ℕ) : ℕ × ℕ :=
  match (g v.1 v.2).2 with
  | 1 => (v.1 - 1, v.2 - 1)
  | 2 => (v.1 - 1, v.2 + 1)
  | 3 => (v.1 + 1, v.2 - 1)
  | 4 => (v.1 + 1, v.2 + 1)
  | _ => v

private def rk (g : ℕ → ℕ → ℕ × ℕ) (v : ℕ × ℕ) : ℕᵒᵈ := OrderDual.toDual (v.1 + v.2 + (g v.1 v.2).1)

private theorem edge_glob (h : Run u x b e) {r c : ℕ} (hr : r < 6 * u.length + 2)
    (hc : c < 6 * (u.length / 2)) : ∃ T r' c', EdgeOk T r' c' ∧ glob col u x b e r c = col T r' c' ∧
      glob pd u x b e r c = pd T r' c' ∧ glob pd u x b e r (c + 1) = pd T r' (c' + 1) ∧
      glob pd u x b e (r + 1) c = pd T (r' + 1) c' ∧
      glob pd u x b e (r + 1) (c + 1) = pd T (r' + 1) (c' + 1) := by
  obtain ⟨t, c', hc', rfl⟩ : ∃ t c', c' < 6 ∧ c = 6 * t + c' :=
    ⟨c / 6, c % 6, Nat.mod_lt _ (by omega), by omega⟩
  have ht : t < u.length / 2 := by omega
  by_cases hr' : r < 6 * u.length
  · obtain ⟨i, r', hr'', rfl⟩ : ∃ i r', r' < 6 ∧ r = 6 * i + r' :=
      ⟨r / 6, r % 6, Nat.mod_lt _ (by omega), by omega⟩
    have hi : i < u.length := by omega
    refine ⟨_, r', c', row_edges _ (kind_lt u i t) _ _ (h.row i t) r' hr'' c' hc',
      glob_row col t hi hr'' hc', pd_row h hi ht hr''.le hc'.le, ?_, ?_, ?_⟩
    · rw [Nat.add_assoc, pd_row h hi ht hr''.le (by omega)]
    · rw [Nat.add_assoc, pd_row h hi ht (by omega) hc'.le]
    · rw [Nat.add_assoc, Nat.add_assoc (6 * t), pd_row h hi ht (by omega) (by omega)]
  · obtain ⟨r', hr'', rfl⟩ : ∃ r', r' < 2 ∧ r = 6 * u.length + r' :=
      ⟨r - 6 * u.length, by omega, by omega⟩
    refine ⟨_, r', c', bus_edges _ (typ_lt u t) _ _ (h.bus t ht) r' hr'' c' hc',
      glob_bus col r' t hc', pd_bus h ht (by omega) hc'.le, ?_, ?_, ?_⟩
    · rw [Nat.add_assoc, pd_bus h ht (by omega) (by omega)]
    · rw [Nat.add_assoc, pd_bus h ht (by omega) hc'.le]
    · rw [Nat.add_assoc, Nat.add_assoc (6 * t), pd_bus h ht (by omega) (by omega)]

private theorem acyclic_glob (h : Run u x b e) :
    (diagGraph (6 * u.length + 2) (6 * (u.length / 2)) (glob col u x b e)).IsAcyclic := by
  refine isAcyclic_diagGraph (par (glob pd u x b e)) (rk (glob pd u x b e)) ?_ ?_
  · intro r hr c hc hd
    obtain ⟨T, r', c', hT, h₀, h₁, -, -, h₂⟩ := edge_glob h hr hc
    rw [h₀] at hd
    simp only [EdgeOk, hd, ↓reduceIte] at hT
    simp only [par, rk, h₁, h₂, OrderDual.toDual_lt_toDual]
    refine hT.imp (fun hT => ?_) fun hT => ?_
    · exact ⟨by rw [hT.1]; rfl, by omega⟩
    · exact ⟨by rw [hT.1]; rfl, by omega⟩
  · intro r hr c hc hd
    obtain ⟨T, r', c', hT, h₀, -, h₁, h₂, -⟩ := edge_glob h hr hc
    rw [h₀] at hd
    simp only [EdgeOk, hd, Bool.false_eq_true, ↓reduceIte] at hT
    simp only [par, rk, h₁, h₂, OrderDual.toDual_lt_toDual]
    refine hT.imp (fun hT => ?_) fun hT => ?_
    · exact ⟨by rw [hT.1]; rfl, by omega⟩
    · exact ⟨by rw [hT.1]; rfl, by omega⟩

-- A vertex of a wire with the same signal on both sides has two diagonals.
private theorem deg_vertical {H W r c s : ℕ} {d : ℕ → ℕ → Bool} (hr : r + 1 < H) (hc : c + 1 < W)
    (h₁ : (d r c).toNat = (d r (c + 1)).toNat + s)
    (h₂ : (d (r + 1) c).toNat = (d (r + 1) (c + 1)).toNat + s) :
    ((diagGraph H W d).neighborSet (r + 1, c + 1)).ncard = 2 := by
  rw [deg_inner d hr hc]
  have := (d r c).toNat_le
  have := (d (r + 1) c).toNat_le
  omega

private theorem deg_horizontal {H W r c s : ℕ} {d : ℕ → ℕ → Bool} (hr : r + 1 < H)
    (hc : c + 1 < W) (h₁ : (d r c).toNat = (d (r + 1) c).toNat + s)
    (h₂ : (d r (c + 1)).toNat = (d (r + 1) (c + 1)).toNat + s) :
    ((diagGraph H W d).neighborSet (r + 1, c + 1)).ncard = 2 := by
  rw [deg_inner d hr hc]
  have := (d r c).toNat_le
  have := (d r (c + 1)).toNat_le
  omega

private theorem clue_row (h : Run u x b e) {i t r c : ℕ} (hi : i < u.length)
    (ht : t < u.length / 2) (hr : r < 6) (hc : c < 6) (hr₀ : 0 < 6 * i + r) (hc₀ : 0 < 6 * t + c)
    (hk : look rowClues (kind u i t) r c < 5) :
    ((diagGraph (6 * u.length + 2) (6 * (u.length / 2)) (glob col u x b e)).neighborSet
      (6 * i + r, 6 * t + c)).ncard = look rowClues (kind u i t) r c := by
  have hk4 := kind_lt u i t
  match r, c with
  | 0, c =>
    obtain ⟨rfl, hv⟩ := (row_side _ hk4).1 c hc hk
    obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    rw [hv, show 6 * (i + 1) + 0 = 6 * i + 5 + 1 by omega]
    refine deg_vertical (s := (e t).toNat) (by omega) (by omega) ?_ ?_
    · rw [glob_row col t (by omega) (by omega) (by omega), Nat.add_assoc,
        glob_row col t (by omega) (by omega) (by omega)]
      exact (row_sig _ (kind_lt u i t) _ _ (h.row i t)).2.2
    · rw [show 6 * i + 5 + 1 = 6 * (i + 1) + 0 by omega,
        glob_row col t hi (by omega) (by omega), Nat.add_assoc,
        glob_row col t hi (by omega) (by omega)]
      exact (row_sig _ hk4 _ _ (h.row (i + 1) t)).2.1
  | r + 1, 0 =>
    obtain ⟨hr', hv⟩ := (row_side _ hk4).2 (r + 1) hr hk
    obtain rfl : r = 2 := by omega
    obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    rw [hv, show 6 * (t + 1) + 0 = 6 * t + 5 + 1 by omega]
    refine deg_horizontal (s := (x i).toNat) (by omega) (by omega) ?_ ?_
    · rw [glob_row col t hi (by omega) (by omega), Nat.add_assoc,
        glob_row col t hi (by omega) (by omega)]
      exact (row_sig _ (kind_lt u i t) _ _ (h.row i t)).1.2
    · rw [show 6 * t + 5 + 1 = 6 * (t + 1) + 0 by omega,
        glob_row col (t + 1) hi (by omega) (by omega), Nat.add_assoc,
        glob_row col (t + 1) hi (by omega) (by omega)]
      exact (row_sig _ hk4 _ _ (h.row i (t + 1))).1.1
  | r + 1, c + 1 =>
    refine (deg_inner (r := 6 * i + r) (c := 6 * t + c) _ (by omega) (by omega)).trans ?_
    rw [Nat.add_assoc (6 * i) r 1, Nat.add_assoc (6 * t), glob_row col t hi hr hc,
      glob_row col t hi hr (by omega), glob_row col t hi (by omega) hc,
      glob_row col t hi (by omega) (by omega)]
    exact row_clues _ hk4 _ _ (h.row i t) r (by omega) c (by omega) hk

private theorem clue_bus (h : Run u x b e) {t r c : ℕ} (ht : t < u.length / 2) (hr : r < 3)
    (hc : c < 6) (hc₀ : 0 < 6 * t + c) (hk : look busClues (typ u t) r c < 5) :
    ((diagGraph (6 * u.length + 2) (6 * (u.length / 2)) (glob col u x b e)).neighborSet
      (6 * u.length + r, 6 * t + c)).ncard = look busClues (typ u t) r c := by
  have hk4 := typ_lt u t
  have hb := h.bus t ht
  obtain ⟨s₁, s₂, s₃⟩ := bus_side _ hk4
  match r, c with
  | 0, c =>
    obtain ⟨rfl, hv⟩ := s₁ c hc hk
    obtain ⟨n, hn⟩ : ∃ n, u.length = n + 1 := ⟨u.length - 1, by omega⟩
    rw [hv, show 6 * u.length + 0 = 6 * n + 5 + 1 by omega]
    refine deg_vertical (s := (e t).toNat) (by omega) (by omega) ?_ ?_
    · rw [glob_row col t (by omega) (by omega) (by omega), Nat.add_assoc,
        glob_row col t (by omega) (by omega) (by omega)]
      exact (row_sig _ (kind_lt u n t) _ _ (h.row n t)).2.2
    · rw [show 6 * n + 5 + 1 = 6 * u.length + 0 by omega, glob_bus col 0 t (by omega),
        Nat.add_assoc, glob_bus col 0 t (by omega)]
      exact (bus_sig _ hk4 _ _ hb).2.1
  | 1, 0 =>
    obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    rw [s₂, show 6 * (t + 1) + 0 = 6 * t + 5 + 1 by omega]
    refine deg_horizontal (s := (b (t + 1)).toNat) (r := 6 * u.length) (by omega) (by omega) ?_ ?_
    · have g := glob_bus (u := u) (x := x) (b := b) (e := e) col (c := 5) 0 t (by omega)
      rw [Nat.add_zero] at g
      rw [g, glob_bus col 1 t (by omega), h.step]
      exact (bus_sig _ (typ_lt u t) _ _ (h.bus t (by omega))).1.2
    · have g := glob_bus (u := u) (x := x) (b := b) (e := e) col (c := 0) 0 (t + 1) (by omega)
      rw [Nat.add_zero] at g
      rw [show 6 * t + 5 + 1 = 6 * (t + 1) + 0 by omega, g, glob_bus col 1 (t + 1) (by omega)]
      exact (bus_sig _ hk4 _ _ hb).1.1
  | 1, c + 1 =>
    have g (c' : ℕ) (hc' : c' < 6) :=
      glob_bus (u := u) (x := x) (b := b) (e := e) col (c := c') 0 t hc'
    simp only [Nat.add_zero] at g
    refine (deg_inner (r := 6 * u.length) (c := 6 * t + c) _ (by omega) (by omega)).trans ?_
    rw [Nat.add_assoc (6 * t), glob_bus col 1 t hc, glob_bus col 1 t (by omega), g _ hc,
      g _ (by omega)]
    exact bus_clues _ hk4 _ _ hb c (by omega) hk
  | 2, c =>
    obtain ⟨rfl, hv, h₂⟩ := s₃ c hc hk
    rw [hv]
    refine (deg_bottom (r := 6 * u.length + 1) (c := 6 * t + 2) _ (by omega)).trans ?_
    rw [Nat.add_assoc (6 * t), glob_bus col 1 t (by omega), glob_bus col 1 t (by omega),
      (bus_sig _ hk4 _ _ hb).2.2 h₂]
    have := (col (busT (typ u t) (b t) (e t)) 1 3).toNat_le
    simp only [Nat.reduceAdd]
    omega

private theorem clue_glob (h : Run u x b e) {r c : ℕ} (hr : r ≤ 6 * u.length + 2)
    (hc : c ≤ 6 * (u.length / 2)) (hk : code u r c < 5) :
    ((diagGraph (6 * u.length + 2) (6 * (u.length / 2)) (glob col u x b e)).neighborSet
      (r, c)).ncard = code u r c := by
  have hn : ¬ (r = 0 ∨ c = 0 ∨ c = 6 * (u.length / 2)) := fun hn => by
    rw [code, ite_eq_left hn] at hk
    exact lt_irrefl _ hk
  obtain ⟨t, c', hc', rfl⟩ : ∃ t c', c' < 6 ∧ c = 6 * t + c' :=
    ⟨c / 6, c % 6, Nat.mod_lt _ (by omega), by omega⟩
  have ht : t < u.length / 2 := by omega
  have hc₀ : 0 < 6 * t + c' := by omega
  by_cases hr' : r < 6 * u.length
  · obtain ⟨i, r', hr'', rfl⟩ : ∃ i r', r' < 6 ∧ r = 6 * i + r' :=
      ⟨r / 6, r % 6, Nat.mod_lt _ (by omega), by omega⟩
    have hi : i < u.length := by omega
    have hr₀ : 0 < 6 * i + r' := by omega
    rw [code_row hi ht hr'' hc' hr₀ hc₀] at hk ⊢
    exact clue_row h hi ht hr'' hc' hr₀ hc₀ hk
  · obtain ⟨r', hr'', rfl⟩ : ∃ r', r' < 3 ∧ r = 6 * u.length + r' :=
      ⟨r - 6 * u.length, by omega, by omega⟩
    rw [code_bus ht hc' hc₀] at hk ⊢
    exact clue_bus h ht hr'' hc' hc₀ hk

private theorem solves_of_run (h : Run u x b e) : SlantFeasible (board u) := by
  refine ⟨glob col u x b e, ?_, fun r hr c hc hn => ?_⟩
  · rw [height_board, width_board]
    exact acyclic_glob h
  · rw [height_board] at hr ⊢
    rw [width_board] at hc ⊢
    rw [clue_board hr hc] at hn ⊢
    by_cases hk : code u r c < 5
    · rw [num, ite_eq_left hk]
      exact clue_glob h hr hc hk
    · simp [num, hk] at hn

end complete

-- The scan of the formula: whether the current clause already holds before the pair `t`.
private def held (u a : List Bool) : ℕ → Bool
  | 0 => true
  | t + 1 => if typ u t = 0 then false else if typ u t = 1 then held u a t
      else held u a t || a[slot u t]? == some (decide (typ u t = 2))

private theorem evalIdx_held {u a : List Bool} (h : evalIdx u a 0 true = true) :
    ∀ t ≤ u.length / 2, evalIdx (u.drop (2 * t)) a (slot u t) (held u a t) = true := by
  intro t
  induction t with
  | zero => intro _; simpa [slot, held] using h
  | succ t ih =>
    intro ht
    have h' := ih (by omega)
    rw [evalIdx_step a (by omega)] at h'
    rw [held]
    split_ifs at h' ⊢
    · exact (Bool.and_eq_true_iff.mp h').2
    · exact h'
    · exact h'

private theorem complete {u a : List Bool} (h : evalIdx u a 0 true = true) :
    SlantFeasible (board u) := by
  -- the bus carries `1` while the clause does not hold, and the first true literal takes it over
  let e (t : ℕ) : Bool := decide (2 ≤ typ u t) && !held u a t &&
    a[slot u t]? == some (decide (typ u t = 2))
  refine solves_of_run (x := fun i => a.getD i false) (b := fun t => !held u a t) (e := e)
    ⟨fun t => ?_, fun i t => ?_, fun t ht => ?_⟩
  · simp only [held, next, e]
    split_ifs with h₀ h₁
    · rfl
    · simp [h₁]
    · have h₂ : 2 ≤ typ u t := by omega
      cases held u a t <;> simp [h₂]
  · simp only [rowOk, kind, e]
    split_ifs with h₀
    · subst h₀
      have hk := typ_lt u t
      interval_cases h₂ : typ u t <;> cases ha : a[slot u t]? with
      | none => simp
      | some v => cases v <;> simp [List.getD_eq_getElem?_getD, ha]
    · simp
  · have h₁ := evalIdx_held h t ht.le
    rw [evalIdx_step a ht] at h₁
    simp only [busOk, e]
    by_cases h₀ : typ u t = 0
    · rw [ite_eq_left h₀] at h₁
      simp [h₀, (Bool.and_eq_true_iff.mp h₁).1]
    · cases held u a t <;> by_cases h₂ : 2 ≤ typ u t <;> simp [h₀, h₂]

private theorem slantFeasible_board_iff (u : List Bool) :
    SlantFeasible (board u) ↔ ∃ a, evalIdx u a 0 true = true :=
  ⟨fun ⟨_, hd⟩ => sound hd, fun ⟨_, h⟩ => complete h⟩

/-! ### Polynomial time -/

section poly

open Tables

private theorem polyTyp {α : Type} [BitstringEncoding α] {f : α → List Bool} {g : α → ℕ}
    (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw fun a => typ (f a) (g a) := by
  have h2 := PolyRaw.natMul (PolyRaw.const 2) hg
  have h₀ := polyRaw_getD hf h2 false
  have h₁ := polyRaw_getD hf (PolyRaw.comp h2 PolyRaw.succ) false
  exact PolyRaw.ite h₀ (PolyRaw.ite h₁ (PolyRaw.const 3) (PolyRaw.const 2))
    (PolyRaw.ite h₁ (PolyRaw.const 1) (PolyRaw.const 0))

-- One step of the count of the slots: skip a pair that comes too late, restart after the end of a
-- clause.
private def slotStep (p : ℕ × Bool × Bool) : ℕ :=
  if p.2.1 then (if p.2.2 then 0 else p.1 + 1) else p.1

-- The slot of the pair `t`, computed by a fold over all positions of `u`.
private def slotFold (u : List Bool) (t : ℕ) : ℕ :=
  ((List.range u.length).map fun s => (decide (s < t), decide (typ u s = 0))).foldl
    (fun j p => slotStep (j, p)) 0

private theorem slotFold_eq {u : List Bool} {t : ℕ} (ht : t ≤ u.length) :
    slotFold u t = slot u t := by
  have key (n : ℕ) : ((List.range n).map fun s => (decide (s < t), decide (typ u s = 0))).foldl
      (fun j p => slotStep (j, p)) 0 = slot u (min n t) := by
    induction n with
    | zero => simp [slot]
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.foldl_append, ih]
      by_cases h : n < t
      · rw [show min n t = n by omega, show min (n + 1) t = n + 1 by omega]
        simp [slotStep, slot, h]
      · rw [show min n t = t by omega, show min (n + 1) t = t by omega]
        simp [slotStep, h]
  rw [slotFold, key, Nat.min_eq_right ht]

private theorem size_foldl_slotStep_le (l : List (Bool × Bool)) (j : ℕ) :
    (l.foldl (fun j p => slotStep (j, p)) j).size ≤ j.size + l.length := by
  induction l generalizing j with
  | nil => simp
  | cons p l ih =>
    have h := ih (slotStep (j, p))
    have : (slotStep (j, p)).size ≤ j.size + 1 := by
      have := Nat.lt_size_self j
      rw [Nat.size_le, pow_succ]
      unfold slotStep
      split_ifs <;> omega
    simp only [List.foldl_cons, List.length_cons]
    omega

private theorem polySlotFold {α : Type} [BitstringEncoding α] {f : α → List Bool} {g : α → ℕ}
    (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw fun a => slotFold (f a) (g a) := by
  have hstep : PolyRaw slotStep :=
    PolyRaw.ite (PolyRaw.comp PolyRaw.snd PolyRaw.fst)
      (PolyRaw.ite (PolyRaw.comp PolyRaw.snd PolyRaw.snd) (PolyRaw.const 0)
        (PolyRaw.comp PolyRaw.fst PolyRaw.succ)) PolyRaw.fst
  have hfold := PolyRaw.foldl hstep Polynomial.X fun j l => by
    have h₁ := size_foldl_slotStep_le l j
    have h₂ := PolyRaw.length_le_encode_list l
    simp only [PolyRaw.encode_pair, PolyRaw.encode_nat, BinaryNatEncoding.length_encodeNat,
      List.length_append, length_delimit, Polynomial.eval_X]
    omega
  have hmap := PolyRaw.listMap (h := fun a => List.range (f a).length)
    (f := fun a s => (decide (s < g a), decide (typ (f a) s = 0)))
    (PolyRaw.comp (g := fun l : List Bool => List.range l.length) hf PolyRaw.rangeLength)
    (PolyRaw.pair (polyRaw_lt PolyRaw.snd (PolyRaw.comp PolyRaw.fst hg))
      (polyRaw_eq (polyTyp (PolyRaw.comp PolyRaw.fst hf) PolyRaw.snd) (PolyRaw.const 0)))
  exact PolyRaw.comp (g := fun p : ℕ × List (Bool × Bool) =>
    p.2.foldl (fun j q => slotStep (j, q)) p.1) (PolyRaw.pair (PolyRaw.const 0) hmap) hfold

private theorem polyLook {α : Type} [BitstringEncoding α] {k r c : α → ℕ}
    (tab : List (List (List ℕ))) (hk : PolyRaw k) (hr : PolyRaw r) (hc : PolyRaw c) :
    PolyRaw fun a => look tab (k a) (r a) (c a) :=
  polyRaw_getD (polyRaw_getD (polyRaw_getD (PolyRaw.const tab) hk []) hr []) hc 5

-- The code of a vertex with the slot computed by the fold.
private def codeFold (p : (List Bool × ℕ) × ℕ) : ℕ :=
  if decide (p.1.2 = 0) || (decide (p.2 = 0) || decide (p.2 = 6 * (p.1.1.length / 2))) then 5
  else if decide (p.1.2 < 6 * p.1.1.length) then
    look rowClues (if decide (slotFold p.1.1 (p.2 / 6) = p.1.2 / 6) then typ p.1.1 (p.2 / 6) else 0)
      (p.1.2 % 6) (p.2 % 6)
  else look busClues (typ p.1.1 (p.2 / 6)) (p.1.2 - 6 * p.1.1.length) (p.2 % 6)

private theorem codeFold_eq {u : List Bool} {r c : ℕ} (hc : c ≤ 6 * (u.length / 2)) :
    codeFold ((u, r), c) = code u r c := by
  simp only [codeFold, code, kind, slotFold_eq (show c / 6 ≤ u.length by omega), Bool.or_eq_true,
    decide_eq_true_eq]

private theorem polyCodeFold : PolyRaw codeFold := by
  have hu : PolyRaw fun p : (List Bool × ℕ) × ℕ => p.1.1 := PolyRaw.comp PolyRaw.fst PolyRaw.fst
  have hr : PolyRaw fun p : (List Bool × ℕ) × ℕ => p.1.2 := PolyRaw.comp PolyRaw.fst PolyRaw.snd
  have hc : PolyRaw fun p : (List Bool × ℕ) × ℕ => p.2 := PolyRaw.snd
  have h0 : PolyRaw fun _ : (List Bool × ℕ) × ℕ => 0 := PolyRaw.const 0
  have h6 : PolyRaw fun _ : (List Bool × ℕ) × ℕ => 6 := PolyRaw.const 6
  have hl := PolyRaw.comp hu PolyRaw.length
  have hn := PolyRaw.natMul h6 hl
  have hc' := PolyRaw.natDiv hc h6
  have ht := polyTyp hu hc'
  exact PolyRaw.ite (PolyRaw.boolOp (· || ·) (polyRaw_eq hr h0) (PolyRaw.boolOp (· || ·)
      (polyRaw_eq hc h0) (polyRaw_eq hc (PolyRaw.natMul h6 (PolyRaw.natDiv hl (PolyRaw.const 2))))))
    (PolyRaw.const 5)
    (PolyRaw.ite (polyRaw_lt hr hn)
      (polyLook rowClues (PolyRaw.ite (polyRaw_eq (polySlotFold hu hc') (PolyRaw.natDiv hr h6))
        ht h0) (polyRaw_mod hr 6) (polyRaw_mod hc 6))
      (polyLook busClues ht (PolyRaw.natSub hr hn) (polyRaw_mod hc 6)))

private theorem polyNum : PolyRaw num :=
  (PolyRaw.ite (polyRaw_lt PolyRaw.id (PolyRaw.const 5))
    (PolyRaw.pair (PolyRaw.const true) PolyRaw.id) (PolyRaw.const (false, 0))).congr fun k => by
      simp [num]

private theorem polyBoard : PolyRaw board := by
  have hcol : PolyRaw fun q : List Bool × ℕ => List.range (6 * (q.1.length / 2) + 1) :=
    PolyRaw.range (PolyRaw.comp (PolyRaw.natMul (PolyRaw.const 6) (PolyRaw.natDiv
      (PolyRaw.comp PolyRaw.fst PolyRaw.length) (PolyRaw.const 2))) PolyRaw.succ)
        (Polynomial.C 3 * Polynomial.X + 1) fun q => by
        have := PolyRaw.length_le_encode_list q.1
        simp only [PolyRaw.encode_prod, List.length_append, length_delimit, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
        omega
  have hrow : PolyRaw fun u : List Bool => List.range (6 * u.length + 3) :=
    PolyRaw.range (PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 6) PolyRaw.length)
      (PolyRaw.const 3))
      (Polynomial.C 6 * Polynomial.X + Polynomial.C 3) fun u => by
        have := PolyRaw.length_le_encode_list u
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        omega
  have h := PolyRaw.listMap (h := fun u : List Bool => List.range (6 * u.length + 3))
    (f := fun u r => (List.range (6 * (u.length / 2) + 1)).map fun c => num (codeFold ((u, r), c)))
    hrow (PolyRaw.listMap (h := fun q : List Bool × ℕ => List.range (6 * (q.1.length / 2) + 1))
      (f := fun q c => num (codeFold (q, c))) hcol (PolyRaw.comp polyCodeFold polyNum))
  refine h.congr fun u => List.map_congr_left fun r _ => List.map_congr_left fun c hc => ?_
  rw [codeFold_eq (by have := List.mem_range.mp hc; omega)]

end poly

/-! ### The reduction -/

-- The formula `w` holds under an assignment when the scan of `w` that starts with an unsatisfied
-- clause accepts. Two bits in front of `w` end an empty clause and leave the scan in this state.
private def reduce (w : List Bool) : List Bool := bitEncode (board (false :: false :: w))

private theorem isPolyTime_reduce : IsPolyTime reduce :=
  (PolyRaw.comp (PolyRaw.cons (PolyRaw.const false) (PolyRaw.cons (PolyRaw.const false)
    PolyRaw.id)) polyBoard).isPolyTime.comp
      MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode

private theorem reduce_correct (w : List Bool) : denseSatDec w = slantDec (reduce w) := by
  have h : SAT w ↔ SlantFeasible (board (false :: false :: w)) := by
    rw [slantFeasible_board_iff]
    refine exists_congr fun a => ?_
    rw [show evalIdx (false :: false :: w) a 0 true = evalIdx w a 0 false by simp [evalIdx]]
    exact (evalIdx_iff w [] a false (by simp [clauseSat_nil])).symm
  simp only [reduce, slantDec, bitDecode_bitEncode, denseSatDec]
  exact decide_eq_decide.mpr
    ⟨fun hw => ⟨wellFormed_board (by simp), h.mp hw⟩, fun hw => h.mpr hw.2⟩

/-- **SLANT is NP-hard.** Every decision problem in NP has a polynomial-time many-one reduction to
SLANT.

Source: derived here. -/
public theorem slantDec_npHard (L : DecisionProblem) (hL : L ∈ ComplexityTheory.NP) :
    Cslib.CookLevin.PolyManyOneRed L slantDec :=
  (Cslib.Complexity.CookLevin.Hardness.denseSatDec_npHard L hL).trans
    ⟨reduce, isPolyTime_reduce, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.Slant
