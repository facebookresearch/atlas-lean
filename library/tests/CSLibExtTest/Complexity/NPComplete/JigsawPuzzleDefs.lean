/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.JigsawPuzzleDefs
import CSLibExt.Complexity.NPComplete.Internal.JigsawPuzzleGadget

/-! Tests for `JigsawPuzzleDefs` and `Internal.JigsawPuzzleGadget`:
1. Truncated bitstring `[true]` is rejected by `jigsawPuzzleDec`.
2. Empty box (`h = 0`) is malformed and rejected by `jigsawPuzzleDec`.
3. A single flat piece fills a `1 × 1` box (`jigsawPuzzleDec` accepts).
4. Two pieces with matching tab and pocket fit a `1 × 2` box after rotating the second piece.
5. Two pieces with a tab on each and no pocket do not fill a `1 × 2` box.
6. Type check of `Internal.wellFormed_buildJigsaw` and `Internal.buildJigsaw_feasible_iff`.
7. Separation of the two contracts on the empty graph (`n = 0, es = []`): the raw feasibility
   equivalence holds (`JigsawPuzzleFeasible (Internal.buildJigsaw 0 [])` is true), while
   `WellFormed (Internal.buildJigsaw 0 [])` fails (box height `0`), so `jigsawPuzzleDec` rejects. -/

namespace MetaMathlibExt.Complexity.NPComplete.JigsawPuzzle

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

private theorem accepts_encoding (i : JigsawPuzzleInstance) :
    jigsawPuzzleDec (bitEncode i) = true ↔ WellFormed i ∧ JigsawPuzzleFeasible i := by
  simp [jigsawPuzzleDec, bitDecode_bitEncode]

-- 1. A lone continuation bit is undecodable and therefore rejected.
example : jigsawPuzzleDec [true] = false := by
  have h : bitDecode (α := JigsawPuzzleInstance) [true] = none := rfl
  simp [jigsawPuzzleDec, h]

-- 2. A box with height 0 fails `WellFormed` and is rejected.
example : jigsawPuzzleDec (bitEncode (([] : List Piece), 0, 1)) = false := by
  have hwf : ¬ WellFormed (([] : List Piece), 0, 1) := by simp [WellFormed]
  simp [jigsawPuzzleDec, bitDecode_bitEncode, hwf]

-- 3. A single flat piece fills a 1 × 1 box.
private abbrev flatPiece : Piece := ((0, 0), (0, 0), (0, 0), (0, 0))

example : jigsawPuzzleDec (bitEncode ([flatPiece], 1, 1)) = true := by
  refine (accepts_encoding _).2 ⟨by simp [WellFormed, flatPiece], ?_⟩
  refine ⟨fun _ => ⟨0, by decide⟩, ⟨fun a b _ => by fin_cases a; fin_cases b; rfl,
    fun y => ⟨(⟨0, by decide⟩, ⟨0, by decide⟩), by fin_cases y; rfl⟩⟩, fun _ => 0, ?_, ?_, ?_⟩
  · intro _ x x' h; fin_cases x; fin_cases x'; simp at h
  · intro y y' _ h; fin_cases y; fin_cases y'; simp at h
  · intro q; fin_cases q; simp [placed, flatPiece]

-- 4. Two pieces with matching tab/pocket fit a 1 × 2 box after rotating the second piece.
private abbrev tabPiece : Piece := ((0, 0), (1, 7), (0, 0), (0, 0))
private abbrev pktTopPiece : Piece := ((2, 7), (0, 0), (0, 0), (0, 0))

example : jigsawPuzzleDec (bitEncode ([tabPiece, pktTopPiece], 1, 2)) = true := by
  refine (accepts_encoding _).2 ⟨by simp [WellFormed, tabPiece, pktTopPiece], ?_⟩
  let place : Fin 1 × Fin 2 → Fin 2 := fun q => q.2
  have hbij : Function.Bijective place :=
    ⟨fun a b h => by fin_cases a <;> fin_cases b <;> simp_all [place],
     fun y => ⟨(0, y), rfl⟩⟩
  let turns : Fin 1 × Fin 2 → Fin 4 := fun q => if q.2.val = 0 then 0 else 3
  refine ⟨place, hbij, turns, ?_, ?_, ?_⟩
  · intro y x x' h
    fin_cases y; fin_cases x <;> fin_cases x' <;> simp_all [placed, place, turns, rotate,
      tabPiece, pktTopPiece, Fits]
  · intro y y' _ h; fin_cases y; fin_cases y'; simp at h
  · intro q
    fin_cases q <;> simp [placed, place, turns, rotate, tabPiece, pktTopPiece]

-- 5. Two pieces carrying only tabs cannot fill a 1 × 2 box.
example : jigsawPuzzleDec (bitEncode ([tabPiece, tabPiece], 1, 2)) = false := by
  apply Bool.eq_false_iff.2
  intro h
  obtain ⟨_, place, _, turns, hhor, _, hbd⟩ := (accepts_encoding _).1 h
  have hp0 : (placed ([tabPiece, tabPiece], 1, 2) place turns (0, 0)) =
      rotate^[turns (0, 0)] tabPiece := by
    simp only [placed, List.get_eq_getElem]
    have hlt : (place (0, 0)).val < 2 := (place (0, 0)).isLt
    have hidx : (place (0, 0)).val = 0 ∨ (place (0, 0)).val = 1 := by omega
    rcases hidx with h | h <;> simp [h]
  have hp1 : (placed ([tabPiece, tabPiece], 1, 2) place turns (0, 1)) =
      rotate^[turns (0, 1)] tabPiece := by
    simp only [placed, List.get_eq_getElem]
    have hlt : (place (0, 1)).val < 2 := (place (0, 1)).isLt
    have hidx : (place (0, 1)).val = 0 ∨ (place (0, 1)).val = 1 := by omega
    rcases hidx with h | h <;> simp [h]
  have hfit := hhor 0 0 1 rfl
  have hb0 := hbd (0, 0)
  have hb1 := hbd (0, 1)
  rw [hp0, hp1] at hfit
  rw [hp0] at hb0
  rw [hp1] at hb1
  generalize turns (0, 0) = t0 at hfit hb0
  generalize turns (0, 1) = t1 at hfit hb1
  fin_cases t0 <;> fin_cases t1 <;>
    simp [rotate, tabPiece, Fits] at hfit hb0 hb1

-- 6. Check exported gadget theorem signatures.
example {n : ℕ} (hn : 0 < n) (es : List (ℕ × ℕ)) :
    WellFormed (Internal.buildJigsaw n es) :=
  Internal.wellFormed_buildJigsaw hn es

example {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    JigsawPuzzleFeasible (Internal.buildJigsaw n es) ↔
      ∃ col : ℕ → Fin 3, Cslib.Complexity.Karp.ColProper col es :=
  Internal.buildJigsaw_feasible_iff hb

-- 7. On the empty graph (`n = 0, es = []`), `buildJigsaw_feasible_iff` holds and the raw
-- puzzle is feasible, while `WellFormed` fails because the box height is `0`.
example :
    JigsawPuzzleFeasible (Internal.buildJigsaw 0 []) ∧
      ¬ WellFormed (Internal.buildJigsaw 0 []) ∧
      jigsawPuzzleDec (bitEncode (Internal.buildJigsaw 0 [])) = false := by
  have hfeas : JigsawPuzzleFeasible (Internal.buildJigsaw 0 []) :=
    (Internal.buildJigsaw_feasible_iff (n := 0) (es := []) (by simp)).2
      ⟨fun _ => 0, by simp [Cslib.Complexity.Karp.ColProper]⟩
  have hwf : ¬ WellFormed (Internal.buildJigsaw 0 []) := by
    simp [WellFormed, Internal.buildJigsaw, Internal.paramH]
  refine ⟨hfeas, hwf, ?_⟩
  simp [jigsawPuzzleDec, bitDecode_bitEncode, hwf]

end MetaMathlibExt.Complexity.NPComplete.JigsawPuzzle
