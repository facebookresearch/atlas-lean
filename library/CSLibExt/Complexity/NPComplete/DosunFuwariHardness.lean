/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DosunFuwariDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.SatVerifierSpec
import Mathlib.Tactic.IntervalCases

/-!
# SAT reduces to DOSUN-FUWARI

This module proves `satDec_polyManyOneRed_dosunFuwari`: SAT reduces to DOSUN-FUWARI.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DosunFuwari

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyEncode)
open GraphColoring.Hardness (gad gad_good reduceCol_range colorable_target_iff convF_encodeE)
open GraphColoring.Transducer (convF isPolyTime_convF)

/-! ### Grids of rooms -/

-- The rooms of the construction, by shape and position.
private inductive Room
  | chain (i j : ℕ)
  | bar (i j : ℕ)
  | hook (i j : ℕ)
  | elbow (i j : ℕ)
  | wire (i j : ℕ)
  | top (v : ℕ)

private def Room.code : Room → ℕ × ℕ × ℕ
  | chain i j => (0, i, j)
  | bar i j => (1, i, j)
  | hook i j => (2, i, j)
  | elbow i j => (3, i, j)
  | wire i j => (4, i, j)
  | top v => (5, v, 0)

-- The number of a room: its code read in binary, with a high bit that keeps it positive.
private def Room.number (r : Room) : ℕ := decodeNat (bitEncode r.code ++ [true])

-- The entry of a cell in a room, or of a black cell.
private def entry : Option Room → ℕ
  | none => 0
  | some r => r.number

private theorem encode_number (c : ℕ × ℕ × ℕ) :
    encodeNat (decodeNat (bitEncode c ++ [true])) = bitEncode c ++ [true] :=
  (SatVerifier.encodeNat_decodeNat_eq_iff _).mpr (.inr (by simp))

private theorem number_injective : Function.Injective Room.number := fun r s h => by
  have h' := congrArg encodeNat h
  rw [Room.number, Room.number, encode_number, encode_number, List.append_cancel_right_eq] at h'
  have hc := congrArg (bitDecode (α := ℕ × ℕ × ℕ)) h'
  rw [bitDecode_bitEncode, bitDecode_bitEncode, Option.some.injEq] at hc
  cases r <;> cases s <;> simp_all [Room.code]

private theorem entry_eq_zero {o : Option Room} : entry o = 0 ↔ o = none := by
  cases o with
  | none => simp [entry]
  | some r =>
    refine iff_of_false (fun h => ?_) (by simp)
    have h' := congrArg encodeNat h
    rw [entry, Room.number, encode_number] at h'
    simp [encodeNat, encodeNum] at h'

private theorem entry_inj {o q : Option Room} : entry o = entry q ↔ o = q := by
  refine ⟨fun h => ?_, congrArg entry⟩
  cases o with
  | none => exact (entry_eq_zero.mp h.symm).symm
  | some r =>
    cases q with
    | none => exact entry_eq_zero.mp h
    | some s => exact congrArg some (number_injective h)

-- The grid with `h` rows and `w` columns whose cell in row `y` and column `x` is black when
-- `R y x` is `none` and belongs to the room `r` when `R y x = some r`.
private def draw (h w : ℕ) (R : ℕ → ℕ → Option Room) : DosunFuwariInstance :=
  (List.range h).map fun y => (List.range w).map fun x => entry (R y x)

section Draw

variable {h w : ℕ} {R : ℕ → ℕ → Option Room}

private theorem rows_draw : rows (draw h w R) = h := by simp [rows, draw]

private theorem cols_draw (hh : 0 < h) : cols (draw h w R) = w := by
  obtain ⟨h, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  simp [cols, draw, List.range_succ_eq_map]

private abbrev Cell (h w : ℕ) (R : ℕ → ℕ → Option Room) :=
  Fin (rows (draw h w R)) × Fin (cols (draw h w R))

private theorem row_lt (p : Cell h w R) : (p.1 : ℕ) < h := p.1.isLt.trans_eq rows_draw

private theorem col_lt (p : Cell h w R) : (p.2 : ℕ) < w :=
  p.2.isLt.trans_eq (cols_draw (Nat.zero_lt_of_lt (row_lt p)))

private def cell {y x : ℕ} (hy : y < h) (hx : x < w) : Cell h w R :=
  (⟨y, hy.trans_eq rows_draw.symm⟩, ⟨x, hx.trans_eq (cols_draw (Nat.zero_lt_of_lt hy)).symm⟩)

private theorem label_draw (p : Cell h w R) : label (draw h w R) p = entry (R p.1 p.2) := by
  simp [label, draw, List.getD_eq_getElem?_getD, row_lt p, col_lt p]

private theorem label_ne_zero {p : Cell h w R} : label (draw h w R) p ≠ 0 ↔ R p.1 p.2 ≠ none := by
  rw [label_draw, ne_eq, entry_eq_zero]

private theorem label_eq {p q : Cell h w R} :
    label (draw h w R) p = label (draw h w R) q ↔ R p.1 p.2 = R q.1 q.2 := by
  rw [label_draw, label_draw, entry_inj]

-- The cells with coordinates `a` and `b` are joined inside a room.
private def Joined (h w : ℕ) (R : ℕ → ℕ → Option Room) (a b : ℕ × ℕ) : Prop :=
  ∀ p q : Cell h w R, ((p.1 : ℕ), (p.2 : ℕ)) = a → ((q.1 : ℕ), (q.2 : ℕ)) = b →
    (roomGraph (draw h w R)).Reachable p q

private theorem joined_refl (a : ℕ × ℕ) : Joined h w R a a := by
  rintro p q rfl hq
  rw [show p = q from Prod.ext (Fin.ext (Prod.ext_iff.mp hq).1.symm)
    (Fin.ext (Prod.ext_iff.mp hq).2.symm)]

private theorem joined_step {y x y' x' : ℕ} {b : ℕ × ℕ} (hy : y' < h) (hx : x' < w)
    (hR : R y x = R y' x')
    (ha : (y = y' ∧ (x + 1 = x' ∨ x' + 1 = x)) ∨ (x = x' ∧ (y + 1 = y' ∨ y' + 1 = y)))
    (hj : Joined h w R (y', x') b) : Joined h w R (y, x) b := by
  intro p q hp hq
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hp
  refine SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable ?_) (hj (cell hy hx) q rfl hq)
  refine ⟨?_, fun h => ?_, .inl (label_eq.mpr hR)⟩
  · rw [SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, SimpleGraph.pathGraph_adj]
    rcases ha with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact .inr ⟨h₂, Fin.ext h₁⟩
    · exact .inl ⟨h₂, Fin.ext h₁⟩
  · have h₁ : (p.1 : ℕ) = y' := congrArg (fun p => (p.1 : ℕ)) h
    have h₂ : (p.2 : ℕ) = x' := congrArg (fun p => (p.2 : ℕ)) h
    omega

private theorem wellFormed_draw (hh : 0 < h) (hw : 0 < w) (root : Room → ℕ × ℕ)
    (hr : ∀ y < h, ∀ x < w, ∀ r, R y x = some r →
      (root r).1 < h ∧ (root r).2 < w ∧ Joined h w R (y, x) (root r)) :
    WellFormed (draw h w R) := by
  refine ⟨hh.trans_eq rows_draw.symm, hw.trans_eq (cols_draw hh).symm, fun row hrow => ?_,
    fun p q hp hq => ?_⟩
  · obtain ⟨y, -, rfl⟩ := List.mem_map.mp hrow
    simp [cols_draw hh]
  · obtain ⟨r, hr'⟩ := Option.ne_none_iff_exists'.mp (label_ne_zero.mp hp)
    obtain ⟨h₁, h₂, hj⟩ := hr _ (row_lt p) _ (col_lt p) r hr'
    obtain ⟨-, -, hj'⟩ := hr _ (row_lt q) _ (col_lt q) r (label_eq.mp hq ▸ hr')
    exact (hj p (cell h₁ h₂) rfl rfl).trans (hj' q (cell h₁ h₂) rfl rfl).symm

-- The cells of `S` are in rooms, and every room has exactly one of them.
private structure Placed (h w : ℕ) (R : ℕ → ℕ → Option Room) (S : ℕ → ℕ → Prop) : Prop where
  mem : ∀ y x, S y x → y < h ∧ x < w ∧ R y x ≠ none
  exist : ∀ y < h, ∀ x < w, R y x ≠ none → ∃ y' x', S y' x' ∧ R y' x' = R y x
  uniq : ∀ y x y' x', S y x → S y' x' → R y x = R y' x' → y = y' ∧ x = x'

open Classical in
private theorem placed_of_finset {S : Finset (Cell h w R)}
    (hS : ∀ p ∈ S, label (draw h w R) p ≠ 0)
    (hc : ∀ p, label (draw h w R) p ≠ 0 →
      (S.filter fun q => label (draw h w R) q = label (draw h w R) p).card = 1) :
    Placed h w R fun y x => ∃ p ∈ S, (p.1 : ℕ) = y ∧ (p.2 : ℕ) = x := by
  refine ⟨?_, fun y hy x hx hR => ?_, ?_⟩
  · rintro _ _ ⟨p, hp, rfl, rfl⟩
    exact ⟨row_lt p, col_lt p, label_ne_zero.mp (hS p hp)⟩
  · obtain ⟨q, hq⟩ := Finset.card_pos.mp
      ((hc (cell hy hx) (label_ne_zero.mpr hR)).symm ▸ Nat.one_pos)
    rw [Finset.mem_filter, label_eq] at hq
    exact ⟨q.1, q.2, ⟨q, hq.1, rfl, rfl⟩, hq.2⟩
  · rintro _ _ _ _ ⟨p, hp, rfl, rfl⟩ ⟨q, hq, rfl, rfl⟩ hR
    obtain ⟨r, hr⟩ := Finset.card_eq_one.mp (hc p (hS p hp))
    have h₁ : p = r := Finset.mem_singleton.mp (hr ▸ Finset.mem_filter.mpr ⟨hp, rfl⟩)
    have h₂ : q = r := Finset.mem_singleton.mp
      (hr ▸ Finset.mem_filter.mpr ⟨hq, label_eq.mpr hR.symm⟩)
    rw [h₁, h₂]
    exact ⟨rfl, rfl⟩

open Classical in
private theorem finset_of_placed {S : ℕ → ℕ → Prop} (hS : Placed h w R S) :
    ∃ T : Finset (Cell h w R), (∀ p, p ∈ T ↔ S p.1 p.2) ∧ (∀ p ∈ T, label (draw h w R) p ≠ 0) ∧
      ∀ p, label (draw h w R) p ≠ 0 →
        (T.filter fun q => label (draw h w R) q = label (draw h w R) p).card = 1 := by
  refine ⟨Finset.univ.filter fun p => S p.1 p.2, fun p => by simp, fun p hp => ?_,
    fun p hp => ?_⟩
  · exact label_ne_zero.mpr (hS.mem _ _ (Finset.mem_filter.mp hp).2).2.2
  · obtain ⟨y, x, hs, hR⟩ := hS.exist _ (row_lt p) _ (col_lt p) (label_ne_zero.mp hp)
    obtain ⟨hy, hx, -⟩ := hS.mem _ _ hs
    refine Finset.card_eq_one.mpr ⟨cell hy hx, Finset.ext fun t => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, label_eq]
    constructor
    · rintro ⟨ht, hR'⟩
      obtain ⟨h₁, h₂⟩ := hS.uniq _ _ _ _ ht hs (hR'.trans hR.symm)
      exact Prod.ext (Fin.ext h₁) (Fin.ext h₂)
    · rintro rfl
      exact ⟨hs, hR⟩

-- The rules of the game for the set `B` of the balloons and the set `I` of the iron balls.
private theorem feasible_draw : DosunFuwariFeasible (draw h w R) ↔
    ∃ B I : ℕ → ℕ → Prop, Placed h w R B ∧ Placed h w R I ∧ (∀ y x, B y x → ¬ I y x) ∧
      (∀ y x, B (y + 1) x → R y x = none ∨ B y x) ∧
      ∀ y x, I y x → y + 1 < h → R (y + 1) x = none ∨ I (y + 1) x := by
  classical
  constructor
  · rintro ⟨S, T, hd, hS, hT, hc, hu, hv⟩
    refine ⟨_, _, placed_of_finset hS fun p hp => ?_, placed_of_finset hT fun p hp => ?_,
      ?_, ?_, ?_⟩
    · convert (hc p hp).1
    · convert (hc p hp).2
    · rintro _ _ ⟨p, hp, rfl, rfl⟩ ⟨q, hq, h₁, h₂⟩
      exact Finset.disjoint_left.mp hd hp (Prod.ext (Fin.ext h₁) (Fin.ext h₂) ▸ hq)
    · rintro y _ ⟨p, hp, h₁, rfl⟩
      rcases hu p hp with h₀ | ⟨q, hq, h₂, h₃⟩
      · omega
      · have hy : (q.1 : ℕ) = y := by omega
        rw [label_draw, entry_eq_zero, hy, h₂] at h₃
        exact h₃.imp_right fun h => ⟨q, h, hy, congrArg Fin.val h₂⟩
    · rintro _ _ ⟨p, hp, rfl, rfl⟩ hy
      rcases hv p hp with h₀ | ⟨q, hq, h₂, h₃⟩
      · exact absurd (h₀.trans rows_draw) hy.ne
      · rw [label_draw, entry_eq_zero, ← hq, h₂] at h₃
        exact h₃.imp_right fun h => ⟨q, h, hq.symm, congrArg Fin.val h₂⟩
  · rintro ⟨B, I, hB, hI, hd, hu, hv⟩
    obtain ⟨S, mS, hS, cS⟩ := finset_of_placed hB
    obtain ⟨T, mT, hT, cT⟩ := finset_of_placed hI
    refine ⟨S, T, Finset.disjoint_left.mpr fun p hp hq => hd _ _ ((mS p).mp hp) ((mT p).mp hq),
      hS, hT, fun p hp => ⟨?_, ?_⟩, fun p hp => ?_, fun p hp => ?_⟩
    · convert cS p hp
    · convert cT p hp
    · rcases Nat.eq_zero_or_pos (p.1 : ℕ) with h₀ | h₀
      · exact .inl h₀
      · refine .inr ⟨(⟨p.1 - 1, by have := p.1.isLt; omega⟩, p.2), by simp only; omega, rfl, ?_⟩
        rw [label_draw, entry_eq_zero, mS]
        refine hu _ _ ?_
        rw [Nat.sub_add_cancel h₀]
        exact (mS p).mp hp
    · by_cases h₀ : (p.1 : ℕ) + 1 < h
      · refine .inr ⟨(⟨p.1 + 1, h₀.trans_eq rows_draw.symm⟩, p.2), rfl, rfl, ?_⟩
        rw [label_draw, entry_eq_zero, mT]
        exact hv _ _ ((mT p).mp hp) h₀
      · have := row_lt p
        exact .inl (Eq.trans (by omega) rows_draw.symm)

end Draw

/-! ### The pattern -/

-- The grid of a matrix `p` with `m` rows and `3 * M` columns has `7 * m + 2` rows and `21 * M + 2`
-- columns. It has a placement exactly when one column can be chosen in every group of columns
-- `3 v`, `3 v + 1`, `3 v + 2` so that every row of `p` has a present entry in a chosen column
-- (`exists_choice` and `feasible_of_choice`).

-- The entries of a tile, seven rows of seven cells. `named` lists the rooms that they stand for.
private def tile : List ℕ :=
  [1, 1, 1, 7, 7, 0, 2,
   4, 4, 3, 3, 3, 3, 3,
   8, 4, 0, 5, 0, 0, 0,
   0, 4, 0, 5, 6, 6, 0,
   0, 4, 0, 5, 5, 6, 0,
   0, 4, 4, 4, 0, 6, 0,
   0, 0, 0, 0, 6, 6, 0]

-- The room that comes down into the tile `(i, j)`: a wire of the tile above it or, in the first
-- band, the room on top of three columns.
private def above : ℕ → ℕ → Room
  | 0, j => .top (j / 3)
  | i + 1, j => .wire i j

-- The room of the tile `(i, j)` with the entry `e`, or `none` for a black cell. The entry `2` is
-- the first cell of the next chain, and the entry `8` is black exactly when `q` holds.
private def named (q : Bool) (i j : ℕ) : ℕ → Option Room
  | 1 => some (.chain i j)
  | 2 => some (.chain i (j + 1))
  | 3 => some (.bar i j)
  | 4 => some (.hook i j)
  | 5 => some (.elbow i j)
  | 6 => some (.wire i j)
  | 7 => some (above i j)
  | 8 => if q then none else some (.hook i j)
  | _ => none

-- The cells of the grid: two rows with the rooms `top`, one for every group of columns, then a band
-- of tiles for every row of `p`, with a tile for every column. Balloons carry the choice of a
-- column through the elbows and wires, and iron balls carry the search of a band for a present
-- entry through the chains, bars and hooks. A last, cut tile without a present entry ends a band.
private def pattern (p : ℕ → ℕ → Bool) : ℕ → ℕ → Option Room
  | 0, x => if 4 ≤ x % 21 ∧ x % 21 ≤ 18 then some (.top (x / 21)) else none
  | 1, x => if x % 7 = 4 then some (.top (x / 21)) else none
  | y + 2, x => named (p (y / 7) (x / 7)) (y / 7) (x / 7) (tile.getD (7 * (y % 7) + x % 7) 0)

section Pattern

variable {p : ℕ → ℕ → Bool} {m M : ℕ}

private theorem pattern_tile (p : ℕ → ℕ → Bool) (i j s c : ℕ) (hs : s < 7 := by decide)
    (hc : c < 7 := by decide) :
    pattern p (7 * i + s + 2) (7 * j + c) = named (p i j) i j (tile.getD (7 * s + c) 0) := by
  change named (p ((7 * i + s) / 7) ((7 * j + c) / 7)) ((7 * i + s) / 7) ((7 * j + c) / 7)
    (tile.getD (7 * ((7 * i + s) % 7) + (7 * j + c) % 7) 0) = _
  rw [show (7 * i + s) / 7 = i by omega, show (7 * j + c) / 7 = j by omega,
    show (7 * i + s) % 7 = s by omega, show (7 * j + c) % 7 = c by omega]

/-! ### The rooms are connected -/

-- A cell of a room to which all its cells are joined.
private def root : Room → ℕ × ℕ
  | .chain i j => (7 * i + 2, 7 * j)
  | .bar i j => (7 * i + 3, 7 * j + 2)
  | .hook i j => (7 * i + 3, 7 * j + 1)
  | .elbow i j => (7 * i + 4, 7 * j + 3)
  | .wire i j => (7 * i + 8, 7 * j + 5)
  | .top v => (0, 21 * v + 4)

private theorem tile_step {h w i j : ℕ} {b : ℕ × ℕ} (s c s' c' : ℕ)
    (hj : Joined h w (pattern p) (7 * i + s' + 2, 7 * j + c') b)
    (hy : 7 * i + s' + 2 < h := by omega) (hx : 7 * j + c' < w := by omega)
    (hn : named (p i j) i j (tile.getD (7 * s + c) 0) =
      named (p i j) i j (tile.getD (7 * s' + c') 0) := by rfl)
    (hs : s < 7 ∧ c < 7 ∧ s' < 7 ∧ c' < 7 := by decide)
    (ha : (s = s' ∧ (c + 1 = c' ∨ c' + 1 = c)) ∨ (c = c' ∧ (s + 1 = s' ∨ s' + 1 = s)) := by
      decide) :
    Joined h w (pattern p) (7 * i + s + 2, 7 * j + c) b :=
  joined_step hy hx (by rw [pattern_tile p i j s c hs.1 hs.2.1,
    pattern_tile p i j s' c' hs.2.2.1 hs.2.2.2, hn]) (by omega) hj

private theorem joined_top {h x : ℕ} (hh : 0 < h) (hx : x < 21 * M + 2)
    (h₄ : 4 ≤ x % 21 ∧ x % 21 ≤ 18) :
    Joined h (21 * M + 2) (pattern p) (0, x) (root (.top (x / 21))) := by
  have along (v : ℕ) (hv : v < M) : ∀ k ≤ 14,
      Joined h (21 * M + 2) (pattern p) (0, 21 * v + 4 + k) (root (.top v)) := by
    intro k
    induction k with
    | zero => exact fun _ => joined_refl _
    | succ k ih =>
      refine fun hk => joined_step (y' := 0) (x' := 21 * v + 4 + k) hh (by omega) ?_ (by omega)
        (ih (by omega))
      simp only [pattern]
      rw [ite_eq_left (by omega), ite_eq_left (by omega)]
      congr 2
      omega
  have := along (x / 21) (by omega) (x % 21 - 4) (by omega)
  rwa [show 21 * (x / 21) + 4 + (x % 21 - 4) = x by omega] at this

private theorem joined_above {i j : ℕ} (hi : i < m) (hj : j < 3 * M) :
    Joined (7 * m + 2) (21 * M + 2) (pattern p) (7 * i + 0 + 2, 7 * j + 4) (root (above i j)) := by
  cases i with
  | zero =>
    have h₀ : pattern p 0 (7 * j + 4) = some (.top (j / 3)) := by
      simp only [pattern]
      rw [ite_eq_left (by omega), show (7 * j + 4) / 21 = j / 3 by omega]
    have h₁ : pattern p 1 (7 * j + 4) = some (.top (j / 3)) := by
      simp only [pattern]
      rw [ite_eq_left (by omega), show (7 * j + 4) / 21 = j / 3 by omega]
    have h := joined_top (h := 7 * m + 2) (p := p) (M := M) (x := 7 * j + 4) (by omega) (by omega)
      (by omega)
    rw [show (7 * j + 4) / 21 = j / 3 by omega] at h
    exact joined_step (y' := 1) (by omega) (by omega) ((pattern_tile p 0 j 0 4).trans h₁.symm)
      (by omega) (joined_step (by omega) (by omega) (h₁.trans h₀.symm) (by omega) h)
  | succ i =>
    exact joined_step (y' := 7 * i + 6 + 2) (by omega) (by omega)
      ((pattern_tile p (i + 1) j 0 4).trans (pattern_tile p i j 6 4).symm) (by omega)
        (tile_step 6 4 6 5 (joined_refl _))

private theorem joined_tile {i j s c : ℕ} (hi : i < m) (hs : s < 7) (hc : c < 7)
    (hx : 7 * j + c < 21 * M + 2) {r : Room}
    (hr : named (p i j) i j (tile.getD (7 * s + c) 0) = some r) :
    (root r).1 < 7 * m + 2 ∧ (root r).2 < 21 * M + 2 ∧
      Joined (7 * m + 2) (21 * M + 2) (pattern p) (7 * i + s + 2, 7 * j + c) (root r) := by
  -- The cells of the tile, each joined to the root of its room through the ones before it.
  let J (s c : ℕ) (r : Room) :=
    Joined (7 * m + 2) (21 * M + 2) (pattern p) (7 * i + s + 2, 7 * j + c) (root r)
  have a₀ : J 0 0 (.chain i j) := joined_refl _
  have a₁ : J 0 1 (.chain i j) := tile_step 0 1 0 0 a₀
  have b₀ : J 1 1 (.hook i j) := joined_refl _
  have b₁ : J 1 0 (.hook i j) := tile_step 1 0 1 1 b₀
  have b₂ : J 2 1 (.hook i j) := tile_step 2 1 1 1 b₀
  have b₃ : J 3 1 (.hook i j) := tile_step 3 1 2 1 b₂
  have b₄ : J 4 1 (.hook i j) := tile_step 4 1 3 1 b₃
  have b₅ : J 5 1 (.hook i j) := tile_step 5 1 4 1 b₄
  -- The cell that is black exactly for a present entry.
  have h₂₀ : s = 2 → c = 0 → (root r).1 < 7 * m + 2 ∧ (root r).2 < 21 * M + 2 ∧
      Joined (7 * m + 2) (21 * M + 2) (pattern p) (7 * i + s + 2, 7 * j + c) (root r) := by
    rintro rfl rfl
    cases hq : p i j with
    | false =>
      rw [hq] at hr
      obtain rfl := Option.some.inj hr
      exact ⟨by simp only [root]; omega, by simp only [root]; omega,
        tile_step 2 0 2 1 b₂ (hn := by simp [tile, named, hq])⟩
    | true =>
      rw [hq] at hr
      exact absurd (show none = some r from hr) (by simp)
  rcases Nat.lt_or_ge j (3 * M) with hj | hj
  · have a₂ : J 0 2 (.chain i j) := tile_step 0 2 0 1 a₁
    have a₃ : J 0 6 (.chain i (j + 1)) :=
      joined_step (y' := 7 * i + 0 + 2) (x' := 7 * (j + 1) + 0) (by omega) (by omega)
        ((pattern_tile p i j 0 6).trans (pattern_tile p i (j + 1) 0 0).symm) (by omega)
          (joined_refl _)
    have b₆ : J 5 2 (.hook i j) := tile_step 5 2 5 1 b₅
    have b₇ : J 5 3 (.hook i j) := tile_step 5 3 5 2 b₆
    have c₀ : J 1 2 (.bar i j) := joined_refl _
    have c₁ : J 1 3 (.bar i j) := tile_step 1 3 1 2 c₀
    have c₂ : J 1 4 (.bar i j) := tile_step 1 4 1 3 c₁
    have c₃ : J 1 5 (.bar i j) := tile_step 1 5 1 4 c₂
    have c₄ : J 1 6 (.bar i j) := tile_step 1 6 1 5 c₃
    have d₀ : J 2 3 (.elbow i j) := joined_refl _
    have d₁ : J 3 3 (.elbow i j) := tile_step 3 3 2 3 d₀
    have d₂ : J 4 3 (.elbow i j) := tile_step 4 3 3 3 d₁
    have d₃ : J 4 4 (.elbow i j) := tile_step 4 4 4 3 d₂
    have e₀ : J 6 5 (.wire i j) := joined_refl _
    have e₁ : J 6 4 (.wire i j) := tile_step 6 4 6 5 e₀
    have e₂ : J 5 5 (.wire i j) := tile_step 5 5 6 5 e₀
    have e₃ : J 4 5 (.wire i j) := tile_step 4 5 5 5 e₂
    have e₄ : J 3 5 (.wire i j) := tile_step 3 5 4 5 e₃
    have e₅ : J 3 4 (.wire i j) := tile_step 3 4 3 5 e₄
    have f₀ : J 0 4 (above i j) := joined_above hi hj
    have f₁ : J 0 3 (above i j) := tile_step 0 3 0 4 f₀
    have hf : (root (above i j)).1 < 7 * m + 2 ∧ (root (above i j)).2 < 21 * M + 2 := by
      cases i <;> simp only [above, root] <;> omega
    interval_cases s <;> interval_cases c <;> first
      | exact absurd (show none = some r from hr) (by simp)
      | exact h₂₀ rfl rfl
      | obtain rfl := Option.some.inj hr
        first
          | exact ⟨hf.1, hf.2, by assumption⟩
          | exact ⟨by simp only [root]; omega, by simp only [root]; omega, by assumption⟩
  · have hc' : c ≤ 1 := by omega
    interval_cases s <;> interval_cases c <;> first
      | exact absurd (show none = some r from hr) (by simp)
      | exact h₂₀ rfl rfl
      | obtain rfl := Option.some.inj hr
        exact ⟨by simp only [root]; omega, by simp only [root]; omega, by assumption⟩

private theorem wellFormed_pattern :
    WellFormed (draw (7 * m + 2) (21 * M + 2) (pattern p)) := by
  refine wellFormed_draw (by omega) (by omega) root fun y hy x hx r hr => ?_
  match y, hy, hr with
  | 0, _, hr =>
    simp only [pattern] at hr
    split at hr
    · obtain rfl := Option.some.inj hr
      exact ⟨by simp only [root]; omega, by simp only [root]; omega,
        joined_top (by omega) hx (by omega)⟩
    · simp at hr
  | 1, _, hr =>
    have hr' := hr
    simp only [pattern] at hr
    split at hr
    · obtain rfl := Option.some.inj hr
      refine ⟨by simp only [root]; omega, by simp only [root]; omega, joined_step (y' := 0)
        (by omega) hx (hr'.trans ?_) (by omega) (joined_top (by omega) hx (by omega))⟩
      simp only [pattern]
      rw [ite_eq_left (by omega)]
    · simp at hr
  | y + 2, hy, hr =>
    have := joined_tile (p := p) (m := m) (M := M) (i := y / 7) (j := x / 7) (s := y % 7)
      (c := x % 7) (by omega) (by omega) (by omega) (by omega) hr
    rwa [show 7 * (y / 7) + y % 7 + 2 = y + 2 by omega, show 7 * (x / 7) + x % 7 = x by omega]
      at this

/-! ### From a placement to a choice of columns -/

private theorem named_eq_some {q : Bool} {i j e : ℕ} {r : Room} (h : named q i j e = some r) :
    (e = 1 ∧ r = .chain i j) ∨ (e = 2 ∧ r = .chain i (j + 1)) ∨ (e = 3 ∧ r = .bar i j) ∨
      ((e = 4 ∨ e = 8) ∧ r = .hook i j) ∨ (e = 5 ∧ r = .elbow i j) ∨ (e = 6 ∧ r = .wire i j) ∨
        (e = 7 ∧ ((i = 0 ∧ r = .top (j / 3)) ∨ ∃ k, i = k + 1 ∧ r = .wire k j)) := by
  unfold named at h
  split at h
  case h_7 => cases i <;> simp_all [above]
  case h_8 => split at h <;> simp_all
  all_goals simp_all

private theorem pattern_eq_some {y x : ℕ} {r : Room} (h : pattern p y x = some r) :
    (∃ v, r = .top v) ∨ ∃ i j, ∃ s c : Fin 7, y = 7 * i + s + 2 ∧ x = 7 * j + c ∧
      named (p i j) i j (tile.getD (7 * s + c) 0) = some r := by
  match y, h with
  | 0, h =>
    simp only [pattern] at h
    split at h
    · exact .inl ⟨_, (Option.some.inj h).symm⟩
    · simp at h
  | 1, h =>
    simp only [pattern] at h
    split at h
    · exact .inl ⟨_, (Option.some.inj h).symm⟩
    · simp at h
  | y + 2, h =>
    exact .inr ⟨y / 7, x / 7, ⟨y % 7, Nat.mod_lt _ (by decide)⟩, ⟨x % 7, Nat.mod_lt _ (by decide)⟩,
      by simp only; omega, by simp only; omega, h⟩

private theorem cells_chain {y x i j : ℕ} (h : pattern p y x = some (.chain i j)) :
    y = 7 * i + 2 ∧ (x + 1 = 7 * j ∨ x = 7 * j ∨ x = 7 * j + 1 ∨ x = 7 * j + 2) := by
  obtain ⟨_, ⟨⟩⟩ | ⟨_, _, s, c, rfl, rfl, h'⟩ := pattern_eq_some h
  have h₁ : ∀ s c : Fin 7, tile.getD (7 * s + c) 0 = 1 → s.val = 0 ∧ c.val ≤ 2 := by decide
  have h₂ : ∀ s c : Fin 7, tile.getD (7 * s + c) 0 = 2 → s.val = 0 ∧ c.val = 6 := by decide
  rcases named_eq_some h' with ⟨he, ⟨⟩⟩ | ⟨he, ⟨⟩⟩ | ⟨-, ⟨⟩⟩ | ⟨-, ⟨⟩⟩ | ⟨-, ⟨⟩⟩ | ⟨-, ⟨⟩⟩ |
    ⟨-, ⟨-, ⟨⟩⟩ | ⟨_, -, ⟨⟩⟩⟩
  · have := h₁ s c he
    omega
  · have := h₂ s c he
    omega

private theorem cells_elbow {y x i j : ℕ} (h : pattern p y x = some (.elbow i j)) :
    (x = 7 * j + 3 ∧ (y = 7 * i + 4 ∨ y = 7 * i + 5 ∨ y = 7 * i + 6)) ∨
      (x = 7 * j + 4 ∧ y = 7 * i + 6) := by
  obtain ⟨_, ⟨⟩⟩ | ⟨_, _, s, c, rfl, rfl, h'⟩ := pattern_eq_some h
  have h₅ : ∀ s c : Fin 7, tile.getD (7 * s + c) 0 = 5 →
      (c.val = 3 ∧ 2 ≤ s.val ∧ s.val ≤ 4) ∨ (c.val = 4 ∧ s.val = 4) := by decide
  rcases named_eq_some h' with ⟨-, ⟨⟩⟩ | ⟨-, ⟨⟩⟩ | ⟨-, ⟨⟩⟩ | ⟨-, ⟨⟩⟩ | ⟨he, ⟨⟩⟩ | ⟨-, ⟨⟩⟩ |
    ⟨-, ⟨-, ⟨⟩⟩ | ⟨_, -, ⟨⟩⟩⟩
  have := h₅ s c he
  omega

private theorem exists_choice (hp : ∀ i j, p i j = true → j < 3 * M)
    (hf : DosunFuwariFeasible (draw (7 * m + 2) (21 * M + 2) (pattern p))) :
    ∃ g : ℕ → Fin 3, ∀ i < m, ∃ j < 3 * M, p i j = true ∧ j % 3 = g (j / 3) := by
  obtain ⟨B, I, hB, hI, hd, hu, hv⟩ := feasible_draw.mp hf
  have P := @pattern_tile p
  have up (y x : ℕ) (r : Room) (h : B (y + 1) x) (e : pattern p y x = some r) : B y x :=
    (hu y x h).resolve_left (by simp [e])
  have down (y x : ℕ) (r : Room) (hy : y + 1 < 7 * m + 2) (h : I y x)
      (e : pattern p (y + 1) x = some r) : I (y + 1) x :=
    (hv y x h hy).resolve_left (by simp [e])
  -- Two cells of one room do not both hold a balloon, nor both an iron ball.
  have uB (y x y' x' : ℕ) (r : Room) (h : B y x) (h' : B y' x') (e : pattern p y x = some r)
      (e' : pattern p y' x' = some r) : y = y' ∧ x = x' := hB.uniq _ _ _ _ h h' (e.trans e'.symm)
  have uI (y x y' x' : ℕ) (r : Room) (h : I y x) (h' : I y' x') (e : pattern p y x = some r)
      (e' : pattern p y' x' = some r) : y = y' ∧ x = x' := hI.uniq _ _ _ _ h h' (e.trans e'.symm)
  -- The balloon of an elbow is in its first or in its last cell.
  have elbow (i j : ℕ) (hi : i < m) (hj : j < 3 * M) :
      B (7 * i + 4) (7 * j + 3) ∨ B (7 * i + 6) (7 * j + 4) := by
    obtain ⟨y, x, hb, he⟩ := hB.exist (7 * i + 2 + 2) (by omega) (7 * j + 3) (by omega)
      (by rw [P i j 2 3]; exact Option.some_ne_none _)
    rcases cells_elbow (he.trans (P i j 2 3)) with ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl hb
    · have := uB _ _ _ _ _ hb (up _ _ _ hb (P i j 2 3)) (P i j 3 3) (P i j 2 3)
      omega
    · have := uB _ _ _ _ _ hb (up _ _ _ hb (P i j 3 3)) (P i j 4 3) (P i j 3 3)
      omega
    · exact .inr hb
  -- A balloon in the first cell of an elbow asks for one above its band, and so on to the top.
  have lift (i j : ℕ) (h : B (7 * i + 4) (7 * j + 3)) : B (7 * i + 2) (7 * j + 3) :=
    up _ _ _ (up _ _ _ h (P i j 1 3)) (P i j 0 3)
  have climb (j : ℕ) (hj : j < 3 * M) : ∀ i < m, B (7 * i + 2) (7 * j + 3) → B 2 (7 * j + 3) := by
    intro i
    induction i with
    | zero => exact fun _ h => h
    | succ i ih =>
      intro hi h
      rcases elbow i j (by omega) hj with h' | h'
      · exact ih (by omega) (lift i j h')
      · have := uB _ _ _ _ _ (up _ _ _ h' (P i j 3 4)) h (P i j 3 4) (P (i + 1) j 0 3)
        omega
  -- When the bar on the left of a chain has its iron ball in its first cell, the iron ball of the
  -- chain is over its hook, next to a present entry, or over the first cell of the next bar.
  have link (i j : ℕ) (hi : i < m) (hj : j ≤ 3 * M)
      (hl : ∀ k, k + 1 = j → I (7 * i + 3) (7 * k + 2)) :
      (p i j = true ∧ I (7 * i + 2) (7 * j)) ∨ I (7 * i + 3) (7 * j + 2) := by
    obtain ⟨y, x, hb, he⟩ := hI.exist (7 * i + 0 + 2) (by omega) (7 * j + 0) (by omega)
      (by rw [P i j 0 0]; exact Option.some_ne_none _)
    obtain ⟨rfl, hx | rfl | rfl | rfl⟩ := cells_chain (he.trans (P i j 0 0))
    · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      obtain rfl : x = 7 * k + 6 := by omega
      have := uI _ _ _ _ _ (hl k rfl) (down _ _ _ (by omega) hb (P i k 1 6)) (P i k 1 2)
        (P i k 1 6)
      omega
    · refine .inl ⟨Bool.not_eq_false _ ▸ fun hq => ?_, hb⟩
      have h₁ := down _ _ _ (by omega) hb (P i j 1 0)
      have e : pattern p (7 * i + 2 + 2) (7 * j + 0) = some (.hook i j) :=
        (P i j 2 0).trans (by rw [hq]; rfl)
      have := uI _ _ _ _ _ h₁ (down _ _ _ (by omega) h₁ e) (P i j 1 0) e
      omega
    · have h₁ := down _ _ _ (by omega) hb (P i j 1 1)
      have := uI _ _ _ _ _ h₁ (down _ _ _ (by omega) h₁ (P i j 2 1)) (P i j 1 1) (P i j 2 1)
      omega
    · exact .inr (down _ _ _ (by omega) hb (P i j 1 2))
  have search (i : ℕ) (hi : i < m) : ∀ j ≤ 3 * M,
      (∃ k < j, p i k = true ∧ I (7 * i + 2) (7 * k)) ∨
        ∀ k, k + 1 = j → I (7 * i + 3) (7 * k + 2) := by
    intro j
    induction j with
    | zero => exact fun _ => .inr fun k hk => absurd hk (by omega)
    | succ j ih =>
      intro hj
      rcases ih (by omega) with ⟨k, hk, h⟩ | h
      · exact .inl ⟨k, by omega, h⟩
      · rcases link i j hi (by omega) h with h | h
        · exact .inl ⟨j, by omega, h⟩
        · refine .inr fun k hk => ?_
          rwa [show k = j by omega]
  have found (i : ℕ) (hi : i < m) : ∃ j < 3 * M, p i j = true ∧ B 2 (7 * j + 3) := by
    obtain ⟨j, hj, hq, h⟩ : ∃ j < 3 * M, p i j = true ∧ I (7 * i + 2) (7 * j) := by
      rcases search i hi _ le_rfl with h | h
      · exact h
      · rcases link i _ hi le_rfl h with ⟨hq, -⟩ | h
        · exact absurd (hp _ _ hq) (by omega)
        · have := (hI.mem _ _ h).2.1
          omega
    -- The hook then has no iron ball below the elbow, whose own one is in its last cell.
    refine ⟨j, hj, hq, climb j hj i hi (lift i j ((elbow i j hi hj).resolve_right fun hb => ?_))⟩
    have h₁ := down _ _ _ (by omega) h (P i j 1 0)
    obtain ⟨y, x, h', he⟩ := hI.exist (7 * i + 2 + 2) (by omega) (7 * j + 3) (by omega)
      (by rw [P i j 2 3]; exact Option.some_ne_none _)
    rcases cells_elbow (he.trans (P i j 2 3)) with ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl⟩
    · have := uI _ _ _ _ _ h' (down _ _ _ (by omega) h' (P i j 3 3)) (P i j 2 3) (P i j 3 3)
      omega
    · have := uI _ _ _ _ _ h' (down _ _ _ (by omega) h' (P i j 4 3)) (P i j 3 3) (P i j 4 3)
      omega
    · have := uI _ _ _ _ _ h₁ (down _ _ _ (by omega) h' (P i j 5 3)) (P i j 1 0) (P i j 5 3)
      omega
    · exact hd _ _ hb h'
  -- The room on top of three columns has one balloon, which picks one of them.
  have pick (v : ℕ) : ∃ t : Fin 3, ∀ s : Fin 3, B 2 (7 * (3 * v + s) + 3) → s = t := by
    by_cases h : ∃ t : Fin 3, B 2 (7 * (3 * v + t) + 3)
    · obtain ⟨t, ht⟩ := h
      have e (s : Fin 3) : pattern p 2 (7 * (3 * v + s) + 3) = some (.top v) :=
        (P 0 _ 0 3).trans (congrArg (fun k => some (Room.top k)) (by have := s.isLt; omega))
      refine ⟨t, fun s hs => Fin.ext ?_⟩
      have := uB _ _ _ _ _ hs ht (e s) (e t)
      omega
    · exact ⟨0, fun s hs => absurd ⟨s, hs⟩ h⟩
  choose g hg using pick
  refine ⟨g, fun i hi => ?_⟩
  obtain ⟨j, hj, hq, h⟩ := found i hi
  exact ⟨j, hj, hq, congrArg Fin.val (hg (j / 3) ⟨j % 3, Nat.mod_lt _ (by decide)⟩
    (by rwa [show 3 * (j / 3) + j % 3 = j by omega]))⟩

/-! ### From a choice of columns to a placement -/

-- A place for every room that occurs in the grid gives a set with one cell in every room.
private theorem placed_of_map {h w : ℕ} {R : ℕ → ℕ → Option Room} (f : Room → ℕ × ℕ)
    (hf : ∀ y < h, ∀ x < w, ∀ r, R y x = some r →
      (f r).1 < h ∧ (f r).2 < w ∧ R (f r).1 (f r).2 = some r) :
    Placed h w R fun y x => ∃ y' < h, ∃ x' < w, ∃ r, R y' x' = some r ∧ f r = (y, x) := by
  refine ⟨?_, fun y hy x hx hR => ?_, ?_⟩
  · rintro y x ⟨y', hy, x', hx, r, hr, e⟩
    have := hf _ hy _ hx r hr
    rw [e] at this
    exact ⟨this.1, this.2.1, by rw [this.2.2]; exact Option.some_ne_none r⟩
  · obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.mp hR
    exact ⟨_, _, ⟨y, hy, x, hx, r, hr, rfl⟩, (hf _ hy _ hx r hr).2.2.trans hr.symm⟩
  · rintro y x y' x' ⟨a, ha, b, hb, r, hr, e⟩ ⟨a', ha', b', hb', r', hr', e'⟩ hR
    have h₁ := (hf _ ha _ hb r hr).2.2
    have h₂ := (hf _ ha' _ hb' r' hr').2.2
    rw [e] at h₁
    rw [e'] at h₂
    obtain rfl : r = r' := Option.some.inj (h₁.symm.trans (hR.trans h₂))
    exact Prod.mk.inj (e.symm.trans e')

private theorem occurs {y x : ℕ} (hy : y < 7 * m + 2) (hx : x < 21 * M + 2) {r : Room}
    (h : pattern p y x = some r) :
    (∃ i j, i < m ∧ j ≤ 3 * M ∧ (r = .chain i j ∨ r = .hook i j)) ∨
      (∃ i j, i < m ∧ j < 3 * M ∧ (r = .bar i j ∨ r = .elbow i j ∨ r = .wire i j)) ∨
        ∃ v < M, r = .top v := by
  match y, hy, h with
  | 0, _, h =>
    simp only [pattern] at h
    split at h
    · exact .inr (.inr ⟨x / 21, by omega, (Option.some.inj h).symm⟩)
    · simp at h
  | 1, _, h =>
    simp only [pattern] at h
    split at h
    · exact .inr (.inr ⟨x / 21, by omega, (Option.some.inj h).symm⟩)
    · simp at h
  | y + 2, hy, h =>
    have hi : y / 7 < m := by omega
    have ht : ∀ s c : Fin 7, tile.getD (7 * s + c) 0 ∈ [2, 3, 5, 6, 7] → 2 ≤ c.val := by decide
    have hj (he : tile.getD (7 * (y % 7) + x % 7) 0 ∈ [2, 3, 5, 6, 7]) : x / 7 < 3 * M := by
      have := ht ⟨y % 7, Nat.mod_lt _ (by decide)⟩ ⟨x % 7, Nat.mod_lt _ (by decide)⟩ he
      simp only at this
      omega
    rcases named_eq_some h with ⟨-, rfl⟩ | ⟨he, rfl⟩ | ⟨he, rfl⟩ | ⟨-, rfl⟩ | ⟨he, rfl⟩ |
      ⟨he, rfl⟩ | ⟨he, ⟨-, rfl⟩ | ⟨k, hk, rfl⟩⟩
    · exact .inl ⟨_, _, hi, by omega, .inl rfl⟩
    · exact .inl ⟨_, _, hi, hj (by rw [he]; decide), .inl rfl⟩
    · exact .inr (.inl ⟨_, _, hi, hj (by rw [he]; decide), .inl rfl⟩)
    · exact .inl ⟨_, _, hi, by omega, .inr rfl⟩
    · exact .inr (.inl ⟨_, _, hi, hj (by rw [he]; decide), .inr (.inl rfl)⟩)
    · exact .inr (.inl ⟨_, _, hi, hj (by rw [he]; decide), .inr (.inr rfl)⟩)
    · have := hj (by rw [he]; decide)
      exact .inr (.inr ⟨_, by omega, rfl⟩)
    · exact .inr (.inl ⟨_, _, by omega, hj (by rw [he]; decide), .inr (.inr rfl)⟩)

-- The column `j` is chosen, or lies outside the matrix.
private abbrev Chosen (M : ℕ) (g : ℕ → Fin 3) (j : ℕ) : Prop := 3 * M ≤ j ∨ j % 3 = g (j / 3)

-- The balloon of a room.
private def balloonOf (m M : ℕ) (g : ℕ → Fin 3) : Room → ℕ × ℕ
  | .chain i j => (7 * i + 2, 7 * j + 1)
  | .bar i j => if Chosen M g j then (7 * i + 3, 7 * j + 3) else (7 * i + 3, 7 * j + 5)
  | .hook i j => (7 * i + 3, 7 * j + 1)
  | .elbow i j => if Chosen M g j then (7 * i + 4, 7 * j + 3) else (7 * i + 6, 7 * j + 4)
  | .wire i j =>
    if Chosen M g j then if i + 1 < m then (7 * i + 9, 7 * j + 3) else (7 * i + 5, 7 * j + 5)
    else (7 * i + 5, 7 * j + 4)
  | .top v => if 0 < m then (2, 7 * (3 * v + g v) + 3) else (0, 21 * v + 4)

-- The iron ball of a room, when the band `i` uses its present entry in the column `f i`.
private def ironOf (M : ℕ) (g : ℕ → Fin 3) (f : ℕ → ℕ) : Room → ℕ × ℕ
  | .chain i j =>
    if j < f i then (7 * i + 2, 7 * j + 2)
    else if j = f i then (7 * i + 2, 7 * j) else (7 * i + 2, 7 * (j - 1) + 6)
  | .bar i j => if j < f i then (7 * i + 3, 7 * j + 2) else (7 * i + 3, 7 * j + 6)
  | .hook i j =>
    if j = f i then (7 * i + 3, 7 * j)
    else if Chosen M g j then (7 * i + 7, 7 * j + 1) else (7 * i + 7, 7 * j + 3)
  | .elbow i j => if Chosen M g j then (7 * i + 6, 7 * j + 4) else (7 * i + 6, 7 * j + 3)
  | .wire i j => (7 * i + 8, 7 * j + 5)
  | .top v => (0, 21 * v + 5)

private theorem pattern_zero {v c : ℕ} (hc : 4 ≤ c ∧ c ≤ 18) :
    pattern p 0 (21 * v + c) = some (.top v) := by
  simp only [pattern]
  rw [ite_eq_left (by omega), show (21 * v + c) / 21 = v by omega]

private theorem balloonOf_mem (g : ℕ → Fin 3) : ∀ y < 7 * m + 2, ∀ x < 21 * M + 2, ∀ r,
    pattern p y x = some r → (balloonOf m M g r).1 < 7 * m + 2 ∧
      (balloonOf m M g r).2 < 21 * M + 2 ∧
        pattern p (balloonOf m M g r).1 (balloonOf m M g r).2 = some r := by
  intro y hy x hx r hr
  have P := @pattern_tile p
  rcases occurs hy hx hr with ⟨i, j, hi, hj, rfl | rfl⟩ | ⟨i, j, hi, hj, rfl | rfl | rfl⟩ |
    ⟨v, hv, rfl⟩ <;> simp only [balloonOf]
  · exact ⟨by omega, by omega, P i j 0 1⟩
  · exact ⟨by omega, by omega, P i j 1 1⟩
  · split
    · exact ⟨by omega, by omega, P i j 1 3⟩
    · exact ⟨by omega, by omega, P i j 1 5⟩
  · split
    · exact ⟨by omega, by omega, P i j 2 3⟩
    · exact ⟨by omega, by omega, P i j 4 4⟩
  · split
    · split
      · exact ⟨by omega, by omega, P (i + 1) j 0 3⟩
      · exact ⟨by omega, by omega, P i j 3 5⟩
    · exact ⟨by omega, by omega, P i j 3 4⟩
  · have := (g v).isLt
    split
    · exact ⟨by omega, by omega, (P 0 _ 0 3).trans (congrArg (fun k => some (Room.top k))
        (by omega))⟩
    · exact ⟨by omega, by omega, pattern_zero (by decide)⟩

private theorem ironOf_mem (g : ℕ → Fin 3) {f : ℕ → ℕ} (hf : ∀ i < m, f i < 3 * M) :
    ∀ y < 7 * m + 2, ∀ x < 21 * M + 2, ∀ r, pattern p y x = some r →
      (ironOf M g f r).1 < 7 * m + 2 ∧ (ironOf M g f r).2 < 21 * M + 2 ∧
        pattern p (ironOf M g f r).1 (ironOf M g f r).2 = some r := by
  intro y hy x hx r hr
  have P := @pattern_tile p
  rcases occurs hy hx hr with ⟨i, j, hi, hj, rfl | rfl⟩ | ⟨i, j, hi, hj, rfl | rfl | rfl⟩ |
    ⟨v, hv, rfl⟩ <;> simp only [ironOf]
  · have := hf i hi
    split
    · exact ⟨by omega, by omega, P i j 0 2⟩
    · split
      · exact ⟨by omega, by omega, P i j 0 0⟩
      · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
        exact ⟨by omega, by omega, P i k 0 6⟩
  · split
    · exact ⟨by omega, by omega, P i j 1 0⟩
    · split
      · exact ⟨by omega, by omega, P i j 5 1⟩
      · rename_i h
        have : j < 3 * M := Nat.lt_of_not_le fun h' => h (.inl h')
        exact ⟨by omega, by omega, P i j 5 3⟩
  · split
    · exact ⟨by omega, by omega, P i j 1 2⟩
    · exact ⟨by omega, by omega, P i j 1 6⟩
  · split
    · exact ⟨by omega, by omega, P i j 4 4⟩
    · exact ⟨by omega, by omega, P i j 4 3⟩
  · exact ⟨by omega, by omega, P i j 6 5⟩
  · exact ⟨by omega, by omega, pattern_zero (by decide)⟩

-- The cells right above the first four columns of a tile are black.
private theorem pattern_above (p : ℕ → ℕ → Bool) (i j : ℕ) {c : ℕ} (hc : c ≤ 3) :
    pattern p (7 * i + 1) (7 * j + c) = none := by
  cases i with
  | zero =>
    simp only [pattern]
    rw [ite_eq_right (by omega)]
  | succ i =>
    refine (pattern_tile p i j 6 c (by decide) (by omega)).trans ?_
    interval_cases c <;> rfl

private theorem feasible_of_choice (g : ℕ → Fin 3)
    (hg : ∀ i < m, ∃ j < 3 * M, p i j = true ∧ j % 3 = g (j / 3)) :
    DosunFuwariFeasible (draw (7 * m + 2) (21 * M + 2) (pattern p)) := by
  choose! f hf hq hv using hg
  have P := @pattern_tile p
  refine feasible_draw.mpr ⟨_, _, placed_of_map (balloonOf m M g) (balloonOf_mem g),
    placed_of_map (ironOf M g f) (ironOf_mem g hf), ?_, ?_, ?_⟩
  · rintro y x ⟨a, ha, b, hb, r, hr, e⟩ ⟨a', ha', b', hb', r', hr', e'⟩
    have h₁ := (balloonOf_mem g _ ha _ hb r hr).2.2
    have h₂ := (ironOf_mem g hf _ ha' _ hb' r' hr').2.2
    rw [e] at h₁
    rw [e'] at h₂
    obtain rfl : r = r' := Option.some.inj (h₁.symm.trans h₂)
    have h := e.trans e'.symm
    rcases occurs ha hb hr with ⟨i, j, hi, hj, rfl | rfl⟩ | ⟨i, j, hi, hj, rfl | rfl | rfl⟩ |
      ⟨v, hv, rfl⟩ <;> simp only [balloonOf, ironOf] at h <;> split_ifs at h <;>
        simp only [Prod.mk.injEq] at h <;> omega
  · rintro y x ⟨a, ha, b, hb, r, hr, e⟩
    have hm := balloonOf_mem g _ ha _ hb r hr
    rw [e] at hm
    -- The cell `(y, x)` is black, or `here` applies to its room.
    have here (r' : Room) (h : pattern p y x = some r') (e : balloonOf m M g r' = (y, x)) :
        pattern p y x = none ∨ ∃ y' < 7 * m + 2, ∃ x' < 21 * M + 2, ∃ r, pattern p y' x' = some r ∧
          balloonOf m M g r = (y, x) := .inr ⟨y, Nat.lt_of_succ_lt hm.1, x, hm.2.1, r', h, e⟩
    rcases occurs ha hb hr with ⟨i, j, hi, hj, rfl | rfl⟩ | ⟨i, j, hi, hj, rfl | rfl | rfl⟩ |
      ⟨v, hv, rfl⟩ <;> simp only [balloonOf] at e
    · obtain ⟨h, rfl⟩ := Prod.mk.inj e
      obtain rfl : y = 7 * i + 1 := by omega
      exact .inl (pattern_above p i j (by decide))
    · obtain ⟨h, rfl⟩ := Prod.mk.inj e
      obtain rfl : y = 7 * i + 0 + 2 := by omega
      exact here _ (P i j 0 1) rfl
    · split at e <;> rename_i hv <;> obtain ⟨h, rfl⟩ := Prod.mk.inj e <;>
        obtain rfl : y = 7 * i + 0 + 2 := by omega
      · refine here _ (P i j 0 3) ?_
        cases i with
        | zero =>
          have := hv.resolve_left (by omega)
          exact (ite_eq_left hi).trans (congrArg (Prod.mk 2) (by omega))
        | succ i => exact (ite_eq_left hv).trans (ite_eq_left hi)
      · exact .inl (P i j 0 5)
    · split at e <;> rename_i hv <;> obtain ⟨h, rfl⟩ := Prod.mk.inj e
      · obtain rfl : y = 7 * i + 1 + 2 := by omega
        exact here _ (P i j 1 3) (ite_eq_left hv)
      · obtain rfl : y = 7 * i + 3 + 2 := by omega
        exact here _ (P i j 3 4) (ite_eq_right hv)
    · split at e
      · split at e <;> obtain ⟨h, rfl⟩ := Prod.mk.inj e
        · obtain rfl : y = 7 * (i + 1) + 1 := by omega
          exact .inl (pattern_above p (i + 1) j (by decide))
        · obtain rfl : y = 7 * i + 2 + 2 := by omega
          exact .inl (P i j 2 5)
      · obtain ⟨h, rfl⟩ := Prod.mk.inj e
        obtain rfl : y = 7 * i + 2 + 2 := by omega
        exact .inl (P i j 2 4)
    · split at e <;> obtain ⟨h, rfl⟩ := Prod.mk.inj e
      · obtain rfl : y = 7 * 0 + 1 := by omega
        exact .inl (pattern_above p 0 _ (by decide))
      · omega
  · rintro y x ⟨a, ha, b, hb, r, hr, e⟩ hy
    have hm := ironOf_mem g hf _ ha _ hb r hr
    rw [e] at hm
    have here (r' : Room) (h : pattern p (y + 1) x = some r')
        (e : ironOf M g f r' = (y + 1, x)) :
        pattern p (y + 1) x = none ∨ ∃ y' < 7 * m + 2, ∃ x' < 21 * M + 2, ∃ r,
          pattern p y' x' = some r ∧ ironOf M g f r = (y + 1, x) :=
      .inr ⟨y + 1, hy, x, hm.2.1, r', h, e⟩
    rcases occurs ha hb hr with ⟨i, j, hi, hj, rfl | rfl⟩ | ⟨i, j, hi, hj, rfl | rfl | rfl⟩ |
      ⟨v, hv, rfl⟩ <;> simp only [ironOf] at e
    · split at e
      · rename_i h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        exact here _ (P i j 1 2) (ite_eq_left h)
      · split at e <;> rename_i h h' <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        · exact here _ (P i j 1 0) (ite_eq_left h')
        · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
          exact here _ (P i k 1 6) (ite_eq_right (by omega))
    · split at e
      · rename_i h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        exact .inl ((P i j 2 0).trans (by rw [h, hq i hi]; rfl))
      · split at e <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        · exact .inl (P i j 6 1)
        · exact .inl (P i j 6 3)
    · split at e <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      · exact .inl (P i j 2 2)
      · exact .inl (P i j 2 6)
    · split at e <;> rename_i h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      · exact .inl (P i j 5 4)
      · exact here _ (P i j 5 3) ((ite_eq_right fun h' : j = f i =>
          h (.inr (h' ▸ hv i hi))).trans (ite_eq_right h))
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact .inl (P (i + 1) j 0 5)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      left
      simp only [pattern]
      rw [ite_eq_right (by omega)]

end Pattern

/-! ### The matrix of a graph -/

-- The row `3 k + t` stands for the edge `k` and the color `t`, and the column `3 v + s` for the
-- vertex `v` and the color `s`. The entry is present when `v` is an end of the edge and `s ≠ t`.
private def matrix (es : List (ℕ × ℕ)) (i j : ℕ) : Bool :=
  decide (0 < (((es.drop (i / 3)).take 1).flatMap fun e =>
    if (decide (j / 3 = e.1) || decide (j / 3 = e.2)) && !decide (j % 3 = i % 3) then [0]
      else []).length)

private theorem matrix_iff {es : List (ℕ × ℕ)} {i j : ℕ} : matrix es i j = true ↔
    ∃ e, es[i / 3]? = some e ∧ (j / 3 = e.1 ∨ j / 3 = e.2) ∧ j % 3 ≠ i % 3 := by
  rw [matrix, List.take_one, List.head?_drop]
  cases es[i / 3]? with
  | none => simp
  | some e =>
    by_cases h₁ : j / 3 = e.1 <;> by_cases h₂ : j / 3 = e.2 <;> by_cases h₃ : j % 3 = i % 3 <;>
      simp [h₁, h₂, h₃]

private def board (M : ℕ) (es : List (ℕ × ℕ)) : DosunFuwariInstance :=
  draw (7 * (3 * es.length) + 2) (21 * M + 2) (pattern (matrix es))

private theorem board_iff {M : ℕ} {es : List (ℕ × ℕ)} (hb : ∀ e ∈ es, e.1 < M ∧ e.2 < M) :
    WellFormed (board M es) ∧ DosunFuwariFeasible (board M es) ↔ ∃ c, ColProper c es := by
  have hp (i j : ℕ) (h : matrix es i j = true) : j < 3 * M := by
    obtain ⟨e, he, h, -⟩ := matrix_iff.mp h
    have := hb e (List.mem_of_getElem? he)
    omega
  refine (and_iff_right wellFormed_pattern).trans ⟨fun h => ?_, fun ⟨c, hc⟩ => ?_⟩
  · obtain ⟨g, hg⟩ := exists_choice hp h
    refine ⟨g, fun e he heq => ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
    have ht := (g es[k].1).isLt
    obtain ⟨j, -, hj, hc⟩ := hg (3 * k + g es[k].1) (by omega)
    obtain ⟨e, he, h, hne⟩ := matrix_iff.mp hj
    rw [show (3 * k + (g es[k].1 : ℕ)) / 3 = k by omega, List.getElem?_eq_getElem hk] at he
    obtain rfl := Option.some.inj he
    rcases h with h | h
    · rw [h] at hc
      omega
    · rw [h, ← heq] at hc
      omega
  · refine feasible_of_choice c fun i hi => ?_
    have hk : i / 3 < es.length := by omega
    have hm := hb _ (List.getElem_mem hk)
    -- One of the two ends of the edge has a color other than `i % 3`.
    have use (v : ℕ) (hv : v = es[i / 3].1 ∨ v = es[i / 3].2) (h : (c v : ℕ) ≠ i % 3) :
        ∃ j < 3 * M, matrix es i j = true ∧ j % 3 = c (j / 3) := by
      have := (c v).isLt
      have e : (3 * v + (c v : ℕ)) / 3 = v := by omega
      exact ⟨3 * v + c v, by omega, matrix_iff.mpr ⟨_, List.getElem?_eq_getElem hk, by rwa [e],
        by omega⟩, by rw [e]; omega⟩
    by_cases h : (c es[i / 3].1 : ℕ) = i % 3
    · exact use _ (.inr rfl) fun h' => hc _ (List.getElem_mem hk) (Fin.ext (h.trans h'.symm))
    · exact use _ (.inl rfl) h

/-! ### The reduction -/

section Poly

variable {α : Type} [BitstringEncoding α]

private theorem poly_if {β : Type} [BitstringEncoding β] {f g : α → ℕ} {a b : α → β}
    (hf : PolyRaw f) (hg : PolyRaw g) (ha : PolyRaw a) (hb : PolyRaw b) :
    PolyRaw fun x => if f x = g x then a x else b x :=
  (PolyRaw.ite ((hf.pair hg).comp PolyRaw.natEq) ha hb).congr fun x => by simp

private theorem poly_div {f : α → ℕ} (hf : PolyRaw f) (n : ℕ) : PolyRaw fun x => f x / n :=
  PolyRaw.natDiv hf (PolyRaw.const n)

private theorem poly_mod {f : α → ℕ} (hf : PolyRaw f) (n : ℕ) : PolyRaw fun x => f x % n :=
  (hf.pair (PolyRaw.const n)).comp BinaryNatArith.natMod_raw

private theorem poly_number (k : ℕ) {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun x => decodeNat (bitEncode (k, f x, g x) ++ [true]) :=
  ((PolyRaw.const k).pair (hf.pair hg)).comp (g := fun c => decodeNat (bitEncode c ++ [true]))
    ⟨fun x => x ++ [true], StreamScan.polyAppend polyId (polyConst _),
      fun c => (encode_number c).symm⟩

private theorem poly_tile : PolyRaw fun k : ℕ => tile.getD k 0 := by
  generalize tile = l
  induction l with
  | nil => exact (PolyRaw.const 0).congr fun _ => by simp
  | cons a l ih =>
    refine (poly_if PolyRaw.id (PolyRaw.const 0) (PolyRaw.const a)
      ((PolyRaw.natSub PolyRaw.id (PolyRaw.const 1)).comp ih)).congr fun k => ?_
    cases k <;> simp

private theorem poly_matrix {es : α → List (ℕ × ℕ)} {i j : α → ℕ} (hes : PolyRaw es)
    (hi : PolyRaw i) (hj : PolyRaw j) : PolyRaw fun x => matrix (es x) (i x) (j x) := by
  have hv : PolyRaw fun q : α × (ℕ × ℕ) => j q.1 / 3 := PolyRaw.fst.comp (poly_div hj 3)
  have hc : PolyRaw fun q : α × (ℕ × ℕ) => decide (j q.1 % 3 = i q.1 % 3) :=
    PolyRaw.fst.comp (((poly_mod hj 3).pair (poly_mod hi 3)).comp PolyRaw.natEq)
  have hf := PolyRaw.ite (PolyRaw.boolOp (fun a b => a && !b) (PolyRaw.boolOp (· || ·)
    ((hv.pair PolyRaw.snd_fst).comp PolyRaw.natEq)
    ((hv.pair PolyRaw.snd_snd).comp PolyRaw.natEq)) hc) (PolyRaw.const [0]) (PolyRaw.const [])
  exact ((PolyRaw.const 0).pair ((PolyRaw.listFlatMap (f := fun x e =>
    if (decide (j x / 3 = e.1) || decide (j x / 3 = e.2)) && !decide (j x % 3 = i x % 3) then [0]
      else []) ((hes.pair (poly_div hi 3)).comp PolyRaw.dropTakeOne) hf).comp
        PolyRaw.length)).comp PolyRaw.natLt

private theorem entry_named (q : Bool) (i j e : ℕ) : entry (named q i j e) =
    if e = 1 then (Room.chain i j).number else if e = 2 then (Room.chain i (j + 1)).number
    else if e = 3 then (Room.bar i j).number else if e = 4 then (Room.hook i j).number
    else if e = 5 then (Room.elbow i j).number else if e = 6 then (Room.wire i j).number
    else if e = 7 then if i = 0 then (Room.top (j / 3)).number else (Room.wire (i - 1) j).number
    else if e = 8 then if q then 0 else (Room.hook i j).number else 0 := by
  unfold named
  split
  case h_7 => cases i <;> simp [entry, above]
  case h_8 => cases q <;> simp [entry]
  all_goals simp_all [entry]

private theorem poly_named {q : α → Bool} {i j e : α → ℕ} (hq : PolyRaw q) (hi : PolyRaw i)
    (hj : PolyRaw j) (he : PolyRaw e) :
    PolyRaw fun x => entry (named (q x) (i x) (j x) (e x)) := by
  have c (n : ℕ) : PolyRaw fun _ : α => n := PolyRaw.const n
  have h (k : ℕ) := poly_number k hi hj
  refine (poly_if he (c 1) (h 0) <| poly_if he (c 2) (poly_number 0 hi (hj.natAdd (c 1))) <|
    poly_if he (c 3) (h 1) <| poly_if he (c 4) (h 2) <| poly_if he (c 5) (h 3) <|
    poly_if he (c 6) (h 4) <| poly_if he (c 7) (poly_if hi (c 0) (poly_number 5 (poly_div hj 3)
      (c 0)) (poly_number 4 (hi.natSub (c 1)) hj)) <|
    poly_if he (c 8) (PolyRaw.ite hq (c 0) (h 2)) (c 0)).congr fun x => ?_
  exact (entry_named _ _ _ _).symm

private theorem entry_pattern (p : ℕ → ℕ → Bool) (y x : ℕ) : entry (pattern p y x) =
    if y = 0 then if decide (3 < x % 21) && decide (x % 21 < 19) then (Room.top (x / 21)).number
      else 0
    else if y = 1 then if x % 7 = 4 then (Room.top (x / 21)).number else 0
    else entry (named (p ((y - 2) / 7) (x / 7)) ((y - 2) / 7) (x / 7)
      (tile.getD (7 * ((y - 2) % 7) + x % 7) 0)) := by
  match y with
  | 0 =>
    simp only [pattern, ↓reduceIte]
    split <;> rename_i h <;> simp only [Bool.and_eq_true, decide_eq_true_eq]
    · rw [ite_eq_left (by omega)]; rfl
    · rw [ite_eq_right (by omega)]; rfl
  | 1 =>
    simp only [pattern, ↓reduceIte, one_ne_zero]
    split <;> rfl
  | y + 2 => simp [pattern]

private theorem poly_cell {es : α → List (ℕ × ℕ)} {y x : α → ℕ} (hes : PolyRaw es)
    (hy : PolyRaw y) (hx : PolyRaw x) :
    PolyRaw fun a => entry (pattern (matrix (es a)) (y a) (x a)) := by
  have c (n : ℕ) : PolyRaw fun _ : α => n := PolyRaw.const n
  have hi := poly_div (hy.natSub (c 2)) 7
  have hj := poly_div hx 7
  have hr := ((c 7).natMul (poly_mod (hy.natSub (c 2)) 7)).natAdd (poly_mod hx 7)
  have hx' := poly_mod hx 21
  have hv := poly_number 5 (poly_div hx 21) (c 0)
  have h₀ := PolyRaw.ite (PolyRaw.boolOp (· && ·) (((c 3).pair hx').comp PolyRaw.natLt)
    ((hx'.pair (c 19)).comp PolyRaw.natLt)) hv (c 0)
  have h₁ := poly_if (poly_mod hx 7) (c 4) hv (c 0)
  exact (poly_if hy (c 0) h₀ (poly_if hy (c 1) h₁
    (poly_named (poly_matrix hes hi hj) hi hj (hr.comp poly_tile)))).congr
      fun a => (entry_pattern _ _ _).symm

private theorem poly_range {f : α → ℕ} (hf : PolyRaw f) (n : ℕ)
    (hb : ∀ a, f a ≤ n * (bitEncode a).length) : PolyRaw fun a => List.range (f a + 2) :=
  PolyRaw.range (hf.natAdd (PolyRaw.const 2)) (Polynomial.C n * Polynomial.X + 2) fun a => by
    simpa using hb a

end Poly

private theorem poly_board :
    PolyRaw fun q : List Bool × List (ℕ × ℕ) => board q.1.length q.2 := by
  have len (q : List Bool × List (ℕ × ℕ)) :
      q.1.length + q.2.length ≤ (bitEncode q).length := by
    have h₁ := PolyRaw.length_le_encode_list q.1
    have h₂ := PolyRaw.length_le_encode_list q.2
    rw [PolyRaw.encode_prod, List.length_append, length_delimit]
    omega
  have hrows : PolyRaw fun q : List Bool × List (ℕ × ℕ) =>
      List.range (7 * (3 * q.2.length) + 2) :=
    poly_range ((PolyRaw.const 7).natMul ((PolyRaw.const 3).natMul
      (PolyRaw.snd.comp PolyRaw.length))) 21 fun q => by have := len q; omega
  have hcols : PolyRaw fun q : List Bool × List (ℕ × ℕ) => List.range (21 * q.1.length + 2) :=
    poly_range ((PolyRaw.const 21).natMul (PolyRaw.fst.comp PolyRaw.length)) 21
      fun q => by have := len q; omega
  have hrow : PolyRaw fun z : (List Bool × List (ℕ × ℕ)) × ℕ =>
      (List.range (21 * z.1.1.length + 2)).map fun x => entry (pattern (matrix z.1.2) z.2 x) :=
    PolyRaw.listMap (h := fun z : (List Bool × List (ℕ × ℕ)) × ℕ =>
      List.range (21 * z.1.1.length + 2)) (f := fun z x => entry (pattern (matrix z.1.2) z.2 x))
        (PolyRaw.fst.comp hcols) (poly_cell (PolyRaw.fst.comp (PolyRaw.fst.comp PolyRaw.snd))
          (PolyRaw.fst.comp PolyRaw.snd) PolyRaw.snd)
  exact PolyRaw.listMap (h := fun q : List Bool × List (ℕ × ℕ) =>
    List.range (7 * (3 * q.2.length) + 2)) (f := fun q y => (List.range (21 * q.1.length + 2)).map
      fun x => entry (pattern (matrix q.2) y x)) hrows hrow

/-- **SAT reduces to DOSUN-FUWARI.** The reduction is polynomial-time and preserves the decision
on every bit string.

For the underlying NP-hardness result: Iwamoto and Ibusuki (2018). -/
public theorem satDec_polyManyOneRed_dosunFuwari :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec dosunFuwariDec := by
  obtain ⟨write, hw, hwrite⟩ :
      PolyRaw fun q : List Bool × GraphColoring.GraphColoringInstance =>
        board q.1.length q.2.2.1 :=
    (PolyRaw.fst.pair (PolyRaw.snd.comp PolyRaw.snd_fst)).comp poly_board
  -- The code of a graph, written twice, is longer than its number of vertices, also after
  -- `convF` adds three vertices for every edge.
  let pack (x : List Bool) := delimit (bitEncode (x ++ x)) ++ convF x
  have hpack : IsPolyTime pack := StreamScan.polyAppend (((StreamScan.polyAppend polyId polyId).comp
    polyEncode).comp StreamScan.polyDelimit) isPolyTime_convF
  refine ⟨fun x => write (pack (reduceCol x)), (isPolyTime_reduceCol.comp hpack).comp hw,
    fun x => ?_⟩
  obtain ⟨n, es, he, hb⟩ := reduceCol_range x
  have hb' : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e h => ⟨(hb e h).1, (hb e h).2.1⟩
  have hg := (gad_good n es n le_rfl hb').2
  have hl : n + 3 * es.length ≤ (encodeE n es ++ encodeE n es).length := by
    have : 2 * es.length ≤ (es.flatMap fun e => List.replicate e.1 true ++
        false :: (List.replicate e.2 true ++ [false])).length := by
      rw [List.length_flatMap]
      calc 2 * es.length = (es.map fun _ => 2).sum := by simp [Nat.mul_comm]
        _ ≤ _ := List.sum_le_sum fun e _ => by simp; omega
    simp only [encodeE, List.length_append, List.length_replicate, List.length_cons]
    omega
  change Cslib.CookLevin.satDec x = dosunFuwariDec (write (pack (reduceCol x)))
  rw [satDec_eq_col3Dec_reduceCol, he]
  simp only [pack]
  rw [convF_encodeE, ← PolyRaw.encode_pair, hwrite, Bool.eq_iff_iff, col3Dec_encodeE_eq_true,
    and_iff_right hb', ← colorable_target_iff hb, dosunFuwariDec, bitDecode_bitEncode]
  simp only [decide_eq_true_eq]
  exact (colorable_iff_exists_colProper fun e h => ⟨(hg e h).2.1, (hg e h).2.2.1,
    (hg e h).2.2.2.1⟩).trans (board_iff fun e h => ⟨(hg e h).2.1.trans_le hl,
      (hg e h).2.2.1.trans_le hl⟩).symm

end MetaMathlibExt.Complexity.NPComplete.DosunFuwari
