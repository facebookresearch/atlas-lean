/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EdgeMatchingPuzzleDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.IntervalCases

/-!
# EDGE-MATCHING PUZZLE belongs to NP

This module proves `edgeMatchingPuzzle_mem_NP`. A certificate for an instance `(T, h, w)` is a
grid of `h` rows of `w` entries `(j, t)`: the tile `j` of `T`, turned `t` quarter turns, at that
position. The check `check` asks that there are `h` rows of `w` entries with `t < 4`, that
horizontally and vertically adjacent sides have the same color, and that the tile indices are
below the number of tiles, pairwise different and as many as the tiles, so that the placement is a
bijection (`check_sound`). The grid of a solution passes, and it is short, since it has one entry
for each tile (`check_complete`, `length_encode_grid_le`).

`checkRaw` reads the check on the raw input with the loops over frames of
`Cslib.Complexity.PolynomialEncoding.FrameLoop`. A neighbor check pairs each frame of a list with
the next one: it runs in lockstep over the list and over its tail closed by an empty frame
(`all2_tail_frames`). A finite-state scan writes the canonical binary code of the tile index of
each entry in a frame of its own (`idxCodes`), and `FrameCount.countCheck` tests that no code
occurs twice; the codes are made canonical first, since the decoder reads a missing leading bit as
`1`, so that one index has several codes.

Source: derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.EdgeMatchingPuzzle

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
  (scan polyScan polyCombinePair polyPair polyAppend unframeBits polyBlocks blocks_frame)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### The check on decoded instances -/

-- An entry of the grid: the index of a tile and its number of quarter turns.
public abbrev Entry := ℕ × ℕ

-- The certificate: the rows of the grid, from the top, each from the left.
public abbrev Certificate := List (List Entry)

-- The tile `a` turned `t` quarter turns; a number of turns of at least `3` counts as `3`.
private def rot (t : ℕ) (a : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  if t = 0 then a else if t = 1 then rotate a else if t = 2 then rotate (rotate a)
    else rotate (rotate (rotate a))

private theorem rot_eq {t : ℕ} (ht : t < 4) (a : ℕ × ℕ × ℕ × ℕ) : rot t a = rotate^[t] a := by
  interval_cases t <;> rfl

-- The tile of the entry `e`: the tile `e.1` of `T`, or the tile with all colors `0` when there is
-- none, turned `e.2` quarter turns.
private def tileAt (T : List (ℕ × ℕ × ℕ × ℕ)) (e : Entry) : ℕ × ℕ × ℕ × ℕ :=
  rot e.2 (T.getD e.1 (0, 0, 0, 0))

-- The right side of the tile of `e` has the color of the left side of the tile of `e'`.
private def hOk (T : List (ℕ × ℕ × ℕ × ℕ)) (e e' : Entry) : Bool :=
  decide ((tileAt T e).2.1 = (tileAt T e').2.2.2)

-- The bottom side of the tile of `e` has the color of the top side of the tile of `e'`.
private def vOk (T : List (ℕ × ℕ × ℕ × ℕ)) (e e' : Entry) : Bool :=
  decide ((tileAt T e).2.2.1 = (tileAt T e').1)

-- A row: `w` entries with fewer than four turns each, horizontal neighbors that match, and at
-- least one entry.
private def rowOk (T : List (ℕ × ℕ × ℕ × ℕ)) (w : ℕ) (r : List Entry) : Bool :=
  decide (r.length = w) && r.all (fun e => decide (e.2 < 4)) &&
    (decide (r ≠ []) && (r.zip r.tail).all fun q => hOk T q.1 q.2)

-- A row `r` above a row `r'`: `r'` is empty, or the rows are as long and their entries match
-- vertically.
private def rowsOk (T : List (ℕ × ℕ × ℕ × ℕ)) (r r' : List Entry) : Bool :=
  decide (r' = []) || (decide (r.length = r'.length) && (r.zip r').all fun q => vOk T q.1 q.2)

-- The tile indices of a grid, row by row.
@[expose] public def indices (G : Certificate) : List ℕ := G.flatten.map Prod.fst

-- The check of a grid `G` against a decoded instance `(T, h, w)`.
private def check (i : EdgeMatchingPuzzleInstance) (G : Certificate) : Bool :=
  decide (i.2.1 ≠ 0) && decide (i.2.2 ≠ 0) && decide (G.length = i.2.1) &&
    G.all (rowOk i.1 i.2.2) &&
    (decide (G ≠ []) && (G.zip G.tail).all fun q => rowsOk i.1 q.1 q.2) &&
    (indices G).all (fun j => decide (j < i.1.length)) &&
    (indices G).all (fun j => decide (¬ 2 ≤ (indices G).count j)) &&
    decide ((indices G).length = i.1.length)

/-! ### Grids of maps on positions -/

-- The grid of a map on positions.
private def grid {h w : ℕ} (f : Fin h → Fin w → Entry) : Certificate :=
  List.ofFn fun y => List.ofFn (f y)

private theorem all_zip_ofFn {α β : Type} {n : ℕ} (f : Fin n → α) (g : Fin n → β)
    (R : α → β → Bool) :
    ((List.ofFn f).zip (List.ofFn g)).all (fun q => R q.1 q.2) = true ↔
      ∀ x, R (f x) (g x) = true := by
  rw [List.all_eq_true]
  constructor
  · intro h x
    have hx : (x : ℕ) < ((List.ofFn f).zip (List.ofFn g)).length := by simp
    simpa using h _ (List.getElem_mem hx)
  · intro h q hq
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hq
    simp only [List.length_zip, List.length_ofFn, min_self] at hk
    simpa using h ⟨k, hk⟩

private theorem all_zip_tail_ofFn {α : Type} {n : ℕ} (f : Fin n → α) (R : α → α → Bool) :
    ((List.ofFn f).zip (List.ofFn f).tail).all (fun q => R q.1 q.2) = true ↔
      ∀ x x' : Fin n, (x' : ℕ) = x + 1 → R (f x) (f x') = true := by
  rw [List.all_eq_true]
  constructor
  · intro h x x' hx
    have hk : (x : ℕ) < ((List.ofFn f).zip (List.ofFn f).tail).length := by
      simp only [List.length_zip, List.length_tail, List.length_ofFn]
      omega
    have hx1 : (x : ℕ) + 1 < n := by omega
    obtain rfl : x' = ⟨x + 1, hx1⟩ := Fin.ext hx
    simpa using h _ (List.getElem_mem hk)
  · intro h q hq
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hq
    simp only [List.length_zip, List.length_tail, List.length_ofFn] at hk
    simpa using h ⟨k, by omega⟩ ⟨k + 1, by omega⟩ rfl

-- The entries of a grid are pairwise different exactly when the map is injective.
private theorem nodup_grid_iff {h w : ℕ} (f : Fin h → Fin w → ℕ) :
    (List.ofFn fun y => List.ofFn (f y)).flatten.Nodup ↔
      Function.Injective fun p : Fin h × Fin w => f p.1 p.2 := by
  rw [List.nodup_flatten, List.pairwise_ofFn]
  constructor
  · rintro ⟨hrow, hdis⟩ ⟨y, x⟩ ⟨y', x'⟩ he
    simp only at he
    rcases lt_trichotomy y y' with hy | rfl | hy
    · exact (hdis hy (List.mem_ofFn.2 ⟨x, rfl⟩) (List.mem_ofFn.2 ⟨x', he.symm⟩)).elim
    · have hn := hrow _ (List.mem_ofFn.2 ⟨y, rfl⟩)
      rw [List.nodup_ofFn] at hn
      rw [hn he]
    · exact (hdis hy (List.mem_ofFn.2 ⟨x', rfl⟩) (List.mem_ofFn.2 ⟨x, he⟩)).elim
  · intro hinj
    refine ⟨fun l hl => ?_, fun y y' hy a ha ha' => ?_⟩
    · obtain ⟨y, rfl⟩ := List.mem_ofFn.1 hl
      rw [List.nodup_ofFn]
      intro x x' he
      exact congrArg Prod.snd (hinj (a₁ := (y, x)) (a₂ := (y, x')) he)
    · obtain ⟨x, rfl⟩ := List.mem_ofFn.1 ha
      obtain ⟨x', hx'⟩ := List.mem_ofFn.1 ha'
      have := congrArg Prod.fst (hinj (a₁ := (y', x')) (a₂ := (y, x)) hx')
      exact absurd this (ne_of_gt hy)

private theorem indices_grid {h w : ℕ} (f : Fin h → Fin w → Entry) :
    indices (grid f) = (List.ofFn fun y => List.ofFn fun x => (f y x).1).flatten := by
  simp [indices, grid, List.map_flatten, List.map_ofFn, Function.comp_def]

private theorem length_flatten_grid {h w : ℕ} (f : Fin h → Fin w → ℕ) :
    (List.ofFn fun y => List.ofFn (f y)).flatten.length = h * w := by
  simp [List.length_flatten, List.map_ofFn, Function.comp_def]

private theorem mem_flatten_grid {h w : ℕ} {f : Fin h → Fin w → ℕ} {j : ℕ} :
    j ∈ (List.ofFn fun y => List.ofFn (f y)).flatten ↔ ∃ y x, f y x = j := by
  simp [List.mem_flatten, List.mem_ofFn]

/-! ### Soundness and completeness of the check -/

-- The tile of an entry with an index of a tile and fewer than four turns.
private theorem tileAt_eq {T : List (ℕ × ℕ × ℕ × ℕ)} {e : Entry} (hj : e.1 < T.length)
    (ht : e.2 < 4) : tileAt T e = rotate^[e.2] T[e.1] := by
  rw [tileAt, rot_eq ht, List.getD_eq_getElem _ _ hj]

/-- **Soundness.** A passing grid gives a well-formed and feasible instance. -/
private theorem check_sound {i : EdgeMatchingPuzzleInstance} {G : Certificate}
    (hc : check i G = true) : WellFormed i ∧ EdgeMatchingPuzzleFeasible i := by
  obtain ⟨T, h, w⟩ := i
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨hh, hw⟩, hG⟩, hrows⟩, -, hvert⟩, hlt⟩, hcount⟩, hlen⟩ := hc
  have hrow : ∀ r ∈ G, r.length = w ∧ (r.all fun e => decide (e.2 < 4)) = true ∧
      ((r.zip r.tail).all fun q => hOk T q.1 q.2) = true := by
    intro r hr
    have := List.all_eq_true.1 hrows r hr
    simp only [rowOk, Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨this.1.1, this.1.2, this.2.2⟩
  -- The grid as a map on positions.
  let e : Fin h → Fin w → Entry := fun y x => (G.getD y []).getD x (0, 0)
  have hGe : G = grid e := by
    apply List.ext_getElem (by simp [grid, hG])
    intro y hy hy'
    have hr := (hrow _ (List.getElem_mem hy)).1
    simp only [grid, List.getElem_ofFn]
    apply List.ext_getElem (by simp [hr])
    intro x hx hx'
    simp only [List.getElem_ofFn, e]
    rw [List.getD_eq_getElem _ _ hy, List.getD_eq_getElem _ _ hx]
  rw [hGe] at hrows hvert hlt hcount hlen
  have hrow' : ∀ y, ((List.ofFn (e y)).all fun e => decide (e.2 < 4)) = true ∧
      (((List.ofFn (e y)).zip (List.ofFn (e y)).tail).all fun q => hOk T q.1 q.2) = true := by
    intro y
    have := List.all_eq_true.1 hrows _ (List.mem_ofFn.2 ⟨y, rfl⟩)
    simp only [rowOk, Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨this.1.2, this.2.2⟩
  have h4 : ∀ y x, (e y x).2 < 4 := fun y x => by
    simpa using List.all_eq_true.1 (hrow' y).1 _ (List.mem_ofFn.2 ⟨x, rfl⟩)
  rw [indices_grid] at hlt hcount hlen
  have hT : ∀ y x, (e y x).1 < T.length := fun y x => by
    simpa using List.all_eq_true.1 hlt _ (mem_flatten_grid.2 ⟨y, x, rfl⟩)
  have hnd : (List.ofFn fun y => List.ofFn fun x => (e y x).1).flatten.Nodup := by
    rw [List.nodup_iff_count_le_one]
    intro j
    by_cases hj : j ∈ (List.ofFn fun y => List.ofFn fun x => (e y x).1).flatten
    · have := List.all_eq_true.1 hcount j hj
      simp only [decide_eq_true_eq] at this
      omega
    · rw [List.count_eq_zero_of_not_mem hj]
      omega
  have hinj := (nodup_grid_iff _).1 hnd
  rw [length_flatten_grid] at hlen
  let place : Fin h × Fin w → Fin T.length := fun p => ⟨(e p.1 p.2).1, hT p.1 p.2⟩
  let turns : Fin h × Fin w → Fin 4 := fun p => ⟨(e p.1 p.2).2, h4 p.1 p.2⟩
  have hplaced : ∀ p, placed (T, h, w) place turns p = tileAt T (e p.1 p.2) := fun p => by
    rw [tileAt_eq (hT p.1 p.2) (h4 p.1 p.2)]
    rfl
  refine ⟨⟨Nat.pos_of_ne_zero hh, Nat.pos_of_ne_zero hw⟩, place, ?_, turns, ?_, ?_⟩
  · refine (Fintype.bijective_iff_injective_and_card place).2 ⟨fun p p' hp => ?_, ?_⟩
    · exact hinj (congrArg Fin.val hp)
    · simp [hlen]
  · intro y x x' hx
    rw [hplaced, hplaced]
    have := (all_zip_tail_ofFn (e y) (hOk T)).1 (hrow' y).2 x x' hx
    simpa [hOk] using this
  · intro y y' x hy
    rw [hplaced, hplaced]
    have hv := (all_zip_tail_ofFn (fun y => List.ofFn (e y)) (rowsOk T)).1 hvert y y' hy
    have hne : List.ofFn (e y') ≠ [] := by simp [List.ofFn_eq_nil_iff, hw]
    simp only [rowsOk, hne, decide_false, Bool.false_or, Bool.and_eq_true] at hv
    have := (all_zip_ofFn (e y) (e y') (vOk T)).1 hv.2 x
    simpa [vOk] using this

/-- **Completeness.** A solution gives a passing grid of `h` rows of `w` entries, each with the
index of a tile and fewer than four turns, with as many entries as tiles. -/
private theorem check_complete {i : EdgeMatchingPuzzleInstance} (hw : WellFormed i)
    (hf : EdgeMatchingPuzzleFeasible i) :
    ∃ G : Certificate, check i G = true ∧ G.length = i.2.1 ∧ (∀ r ∈ G, r.length = i.2.2) ∧
      (∀ r ∈ G, ∀ e ∈ r, e.1 < i.1.length ∧ e.2 < 4) ∧ i.2.1 * i.2.2 = i.1.length := by
  obtain ⟨T, h, w⟩ := i
  obtain ⟨hh, hw⟩ := hw
  obtain ⟨place, hbij, turns, hH, hV⟩ := hf
  let e : Fin h → Fin w → Entry := fun y x => ((place (y, x) : ℕ), (turns (y, x) : ℕ))
  have hplaced : ∀ y x, tileAt T (e y x) = placed (T, h, w) place turns (y, x) := fun y x => by
    rw [tileAt_eq (place (y, x)).isLt (turns (y, x)).isLt]
    rfl
  have hcard : h * w = T.length := by
    simpa using Fintype.card_of_bijective hbij
  have hinj : Function.Injective fun p : Fin h × Fin w => (e p.1 p.2).1 :=
    fun p p' hp => hbij.1 (Fin.ext hp)
  have hnd := (nodup_grid_iff fun y x => (e y x).1).2 hinj
  refine ⟨grid e, ?_, by simp [grid], ?_, ?_, hcard⟩
  · simp only [check, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨⟨⟨⟨hh.ne', hw.ne'⟩, by simp [grid]⟩, ?_⟩, ?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [List.all_eq_true]
      intro r hr
      obtain ⟨y, rfl⟩ := List.mem_ofFn.1 hr
      simp only [rowOk, Bool.and_eq_true, decide_eq_true_eq, List.length_ofFn, true_and]
      refine ⟨List.all_eq_true.2 fun a ha => ?_, by simp [List.ofFn_eq_nil_iff, hw.ne'], ?_⟩
      · obtain ⟨x, rfl⟩ := List.mem_ofFn.1 ha
        simp [e]
      · refine (all_zip_tail_ofFn (e y) (hOk T)).2 fun x x' hx => ?_
        simpa [hOk, hplaced] using hH y x x' hx
    · simp [grid, List.ofFn_eq_nil_iff, hh.ne']
    · refine (all_zip_tail_ofFn (fun y => List.ofFn (e y)) (rowsOk T)).2 fun y y' hy => ?_
      simp only [rowsOk, List.length_ofFn, decide_true, Bool.true_and, Bool.or_eq_true]
      refine Or.inr ((all_zip_ofFn (e y) (e y') (vOk T)).2 fun x => ?_)
      simpa [vOk, hplaced] using hV y y' x hy
    · rw [indices_grid, List.all_eq_true]
      intro j hj
      obtain ⟨y, x, rfl⟩ := mem_flatten_grid.1 hj
      simp [e]
    · rw [indices_grid, List.all_eq_true]
      intro j _
      have := List.nodup_iff_count_le_one.1 hnd j
      simp only [decide_eq_true_eq]
      omega
    · rw [indices_grid, length_flatten_grid, hcard]
  · intro r hr
    obtain ⟨y, rfl⟩ := List.mem_ofFn.1 hr
    simp
  · intro r hr a ha
    obtain ⟨y, rfl⟩ := List.mem_ofFn.1 hr
    obtain ⟨x, rfl⟩ := List.mem_ofFn.1 ha
    exact ⟨(place (y, x)).isLt, (turns (y, x)).isLt⟩

/-! ### Raw tiles -/

/-- The colors of a raw tile `δ(top) δ(right) δ(bottom) left`, as natural numbers.

Source: derived here. -/
public def sidesOf (a : List Bool) : ℕ × ℕ × ℕ × ℕ :=
  (decodeNat (firstFrame a), decodeNat (firstFrame (afterFrame a)),
    decodeNat (firstFrame (afterFrame (afterFrame a))),
    decodeNat (afterFrame (afterFrame (afterFrame a))))

-- Unfolds `sidesOf`.
public theorem sidesOf_def (a : List Bool) :
    sidesOf a = (decodeNat (firstFrame a), decodeNat (firstFrame (afterFrame a)),
      decodeNat (firstFrame (afterFrame (afterFrame a))),
      decodeNat (afterFrame (afterFrame (afterFrame a)))) := by
  rw [sidesOf]

public theorem sidesOf_decode {a : List Bool} {t : ℕ × ℕ × ℕ × ℕ}
    (h : bitDecode a = some t) : sidesOf a = t := by
  obtain ⟨c₁, c₂, c₃, c₄⟩ := t
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h
  obtain ⟨h₂, h₃⟩ := decode_pair_fields h₂
  obtain ⟨h₃, h₄⟩ := decode_pair_fields h₃
  simp only [sidesOf, Option.some.inj h₁, Option.some.inj h₂, Option.some.inj h₃,
    Option.some.inj h₄]

-- A raw tile turned a quarter turn.
@[expose] public def rotateRaw (a : List Bool) : List Bool :=
  delimit (afterFrame (afterFrame (afterFrame a))) ++ (delimit (firstFrame a) ++
    (delimit (firstFrame (afterFrame a)) ++ firstFrame (afterFrame (afterFrame a))))

private theorem sidesOf_rotateRaw (a : List Bool) :
    sidesOf (rotateRaw a) = rotate (sidesOf a) := by
  simp [sidesOf, rotateRaw, rotate]

-- Two raw natural numbers with the same value.
@[expose] public def natEqB (a b : List Bool) : Bool := decide (decodeNat a = decodeNat b)

-- A raw tile turned by the value `t` of a raw number of quarter turns; a value of at least `3`
-- counts as `3`.
@[expose] public def rotRaw (t a : List Bool) : List Bool :=
  if natEqB t [] then a else if natEqB t [true] then rotateRaw a
    else if natEqB t [false, true] then rotateRaw (rotateRaw a)
      else rotateRaw (rotateRaw (rotateRaw a))

private theorem sidesOf_rotRaw (t a : List Bool) :
    sidesOf (rotRaw t a) = rot (decodeNat t) (sidesOf a) := by
  have h₀ : decodeNat ([] : List Bool) = 0 := rfl
  have h₁ : decodeNat [true] = 1 := rfl
  have h₂ : decodeNat [false, true] = 2 := rfl
  simp only [rotRaw, natEqB, h₀, h₁, h₂, rot, decide_eq_true_eq]
  split_ifs <;> simp [sidesOf_rotateRaw]

-- A raw list that decodes is the concatenation of the frames of raw payloads, one for each
-- element.
public theorem list_parts {α : Type} [BitstringEncoding α] {r : List Bool} {as : List α}
    (h : bitDecode r = some as) :
    ∃ ps : List (List Bool), r = (ps.map delimit).flatten ∧
      List.Forall₂ (fun p a => bitDecode p = some a) ps as := by
  change (undelimitBlocks r).bind (List.mapM bitDecode) = some as at h
  obtain ⟨ps, hps, hm⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨ps, blocks_decode_sound hps, List.mapM_eq_some_iff_forall₂.mp hm⟩

public theorem sidesOf_frameAt {T : List Bool} {ts : List (ℕ × ℕ × ℕ × ℕ)}
    (hT : bitDecode T = some ts) (j : List Bool) :
    sidesOf (frameAt j T) = ts.getD (decodeNat j) (0, 0, 0, 0) := by
  by_cases hj : decodeNat j < ts.length
  · rw [sidesOf_decode (frameAt_decode hT hj), List.getD_eq_getElem _ _ hj]
  · rw [List.getD_eq_default _ _ (by omega)]
    obtain ⟨ps, rfl, hps⟩ := list_parts hT
    have hl := hps.length_eq
    have he : frameAt j (ps.map delimit).flatten = [] := by
      simp only [frameAt, undelimitBlocks_flatten_delimit]
      exact List.getD_eq_default _ _ (by omega)
    rw [he]
    rfl

-- The raw tile of a raw entry `e = δ(j) t`: the frame `j` of the raw tiles `T`, turned by the
-- value of `t`.
@[expose] public def tileRaw (T e : List Bool) : List Bool :=
  rotRaw (afterFrame e) (frameAt (firstFrame e) T)

private theorem sidesOf_tileRaw {T e : List Bool} {ts : List (ℕ × ℕ × ℕ × ℕ)} {a : Entry}
    (hT : bitDecode T = some ts) (he : bitDecode e = some a) :
    sidesOf (tileRaw T e) = tileAt ts a := by
  obtain ⟨j, t⟩ := a
  obtain ⟨hj, ht⟩ := decode_pair_fields he
  rw [tileRaw, sidesOf_rotRaw, sidesOf_frameAt hT, Option.some.inj hj, Option.some.inj ht]
  rfl

/-! ### The check on raw bit strings -/

-- Horizontal neighbors `e` and `e'` whose sides match, or an empty `e'`, the frame that closes a
-- row; read on `δ(T) δ(e) e'`.
private def hRaw (T e e' : List Bool) : Bool :=
  e'.isEmpty || natEqB (firstFrame (afterFrame (tileRaw T e)))
    (afterFrame (afterFrame (afterFrame (tileRaw T e'))))

-- Vertical neighbors `e` above `e'` whose sides match, read on `δ(T) δ(e) e'`.
private def vRaw (T e e' : List Bool) : Bool :=
  natEqB (firstFrame (afterFrame (afterFrame (tileRaw T e)))) (firstFrame (tileRaw T e'))

-- The raw number `4`.
private def four : List Bool := [false, false, true]

-- A raw entry `e = δ(j) t` with fewer than four turns.
private def turnRaw (_ e : List Bool) : Bool := decide (decodeNat (afterFrame e) < decodeNat four)

-- A raw row `r`, read on `δ(δ(w) T) r`: `w` entries with fewer than four turns each and matching
-- horizontal neighbors, the last one paired with an empty frame.
private def rowRaw (c r : List Bool) : Bool :=
  frameCountEq (firstFrame c) r && allF turnRaw [] r &&
    all2 hRaw (afterFrame c) r (afterFrame r ++ [false])

-- Raw rows `r` above `r'`, read on `δ(T) δ(r) r'`: `r'` is empty, the frame that closes the grid,
-- or the rows are as long and their entries match vertically.
private def rowsRaw (T r r' : List Bool) : Bool := r'.isEmpty || all2 vRaw T r r'

-- One step of the scan of a raw entry `δ(j) t`: it copies the payload `j` of the first frame and
-- ignores what follows. The state records whether the frame is over, whether a payload bit is
-- due, and the last payload bit read.
private def idxStep : Bool × Bool × Option Bool → Bool → (Bool × Bool × Option Bool) × List Bool
  | (true, s), _ => ((true, s), [])
  | (false, true, _), b => ((false, false, some b), [b])
  | (false, false, l), true => ((false, true, l), [])
  | (false, false, l), false => ((true, false, l), [])

-- At the end of the scan, `true` is appended to a copied payload that ends with `false`, which
-- makes the code canonical.
private def idxFinish : Bool × Bool × Option Bool → List Bool
  | (_, _, l) => if l = some false then [true] else []

-- The canonical codes of the tile indices of a raw grid, one frame each, row by row.
public def idxCodes (g : List Bool) : List Bool :=
  FrameMap.frameMap idxStep idxFinish (false, false, none) (unframeBits g)

-- The check on a raw instance `x` and a raw grid `g`.
private def checkRaw (x g : List Bool) : Bool :=
  !(firstFrame (afterFrame x)).isEmpty && !(afterFrame (afterFrame x)).isEmpty &&
    frameCountEq (firstFrame (afterFrame x)) g &&
    allF rowRaw (delimit (afterFrame (afterFrame x)) ++ firstFrame x) g &&
    all2 rowsRaw (firstFrame x) g (afterFrame g ++ [false]) &&
    allF (fun T j => frameLt j T) (firstFrame x) (idxCodes g) &&
    FrameCount.countCheck false (idxCodes g) [true, true] &&
    all2 (fun _ _ _ => true) [] (idxCodes g) (firstFrame x)

/-! ### The raw check reads the decoded instance -/

private theorem isEmpty_of_decode {α : Type} [BitstringEncoding α] {b : List Bool} {a : α × ℕ}
    (h : bitDecode b = some a) : b.isEmpty = false := by
  obtain ⟨p, r, rfl, -, -⟩ := decoded_pair_parts h
  cases p <;> simp [delimit]

private theorem hRaw_eq {T e e' : List Bool} {ts : List (ℕ × ℕ × ℕ × ℕ)} {a a' : Entry}
    (hT : bitDecode T = some ts) (he : bitDecode e = some a) (he' : bitDecode e' = some a') :
    hRaw T e e' = hOk ts a a' := by
  rw [hOk, ← sidesOf_tileRaw hT he, ← sidesOf_tileRaw hT he']
  simp only [hRaw, isEmpty_of_decode he', Bool.false_or]
  rfl

private theorem vRaw_eq {T e e' : List Bool} {ts : List (ℕ × ℕ × ℕ × ℕ)} {a a' : Entry}
    (hT : bitDecode T = some ts) (he : bitDecode e = some a) (he' : bitDecode e' = some a') :
    vRaw T e e' = vOk ts a a' := by
  rw [vOk, ← sidesOf_tileRaw hT he, ← sidesOf_tileRaw hT he']
  rfl

private theorem zip_append_nil (f : List Bool × List Bool → Bool) (hf : ∀ p, f (p, []) = true) :
    ∀ (p : List Bool) (ps : List (List Bool)),
      ((p :: ps).zip (ps ++ [[]])).all f = ((p :: ps).zip ps).all f
  | p, [] => by simp [hf]
  | p, q :: ps => by
    rw [List.cons_append, List.zip_cons_cons, List.zip_cons_cons, List.all_cons, List.all_cons,
      zip_append_nil f hf q ps]

-- The lockstep check of a list of frames against its tail closed by an empty frame checks each
-- frame with the next one, when the check passes against the empty frame.
private theorem all2_tail_frames (P : List Bool → List Bool → List Bool → Bool) (c : List Bool)
    (hP : ∀ p, P c p [] = true) (ps : List (List Bool)) :
    all2 P c (ps.map delimit).flatten (afterFrame (ps.map delimit).flatten ++ [false]) =
      (decide (ps ≠ []) && (ps.zip ps.tail).all fun q => P c q.1 q.2) := by
  cases ps with
  | nil =>
    have h := all2_frames P c [] [[]]
    have hd : delimit [] = [false] := rfl
    simp only [List.map_nil, List.flatten_nil, List.map_cons, List.flatten_cons,
      List.append_nil, hd] at h
    simp only [List.map_nil, List.flatten_nil]
    rw [show afterFrame [] = [] from rfl, List.nil_append, h]
    simp
  | cons p ps =>
    have hA : afterFrame ((p :: ps).map delimit).flatten ++ [false] =
        ((ps ++ [[]]).map delimit).flatten := by
      simp [delimit]
    rw [hA, all2_frames, zip_append_nil _ (fun q => hP q)]
    simp

private theorem all_zip_tail_forall₂ {α : Type} [BitstringEncoding α]
    {P : List Bool → List Bool → Bool} {Q : α → α → Bool}
    (hPQ : ∀ b b' a a', bitDecode b = some a → bitDecode b' = some a' → P b b' = Q a a') :
    ∀ {ps : List (List Bool)} {as : List α},
      List.Forall₂ (fun p a => bitDecode p = some a) ps as →
        ((ps.zip ps.tail).all fun q => P q.1 q.2) = ((as.zip as.tail).all fun q => Q q.1 q.2)
  | [], [], .nil => rfl
  | [_], [_], .cons _ .nil => rfl
  | _ :: _ :: _, _ :: _ :: _, .cons hpa (.cons hqb h) => by
    have ih := all_zip_tail_forall₂ hPQ (.cons hqb h)
    simp only [List.tail_cons] at ih
    simp only [List.tail_cons, List.zip_cons_cons, List.all_cons]
    rw [hPQ _ _ _ _ hpa hqb, ih]

private theorem rowRaw_eq {T W b : List Bool} {ts : List (ℕ × ℕ × ℕ × ℕ)} {w : ℕ}
    {r : List Entry} (hT : bitDecode T = some ts) (hW : decodeNat W = w)
    (hb : bitDecode b = some r) :
    rowRaw (delimit W ++ T) b = rowOk ts w r := by
  have hturn : ∀ (e : List Bool) (a : Entry), bitDecode e = some a →
      turnRaw [] e = decide (a.2 < 4) := by
    intro e a he
    obtain ⟨j, t⟩ := a
    rw [turnRaw, Option.some.inj (decode_pair_fields he).2]
    rfl
  obtain ⟨ps, rfl, hps⟩ := list_parts hb
  simp only [rowRaw, rowOk, firstFrame_delimit, afterFrame_delimit]
  rw [frameCountEq_decode hb, hW, allF_decode hb hturn,
    all2_tail_frames _ _ (fun p => by simp [hRaw]) ps,
    all_zip_tail_forall₂ (fun e e' a a' he he' => hRaw_eq hT he he') hps]
  have hl := hps.length_eq
  simp only [ne_eq, ← List.length_eq_zero_iff, hl]

private theorem rowsRaw_eq {T b b' : List Bool} {ts : List (ℕ × ℕ × ℕ × ℕ)}
    {r r' : List Entry} (hT : bitDecode T = some ts) (hb : bitDecode b = some r)
    (hb' : bitDecode b' = some r') :
    rowsRaw T b b' = rowsOk ts r r' := by
  rw [rowsRaw, rowsOk, all2_decode hb hb' (fun e e' a a' he he' => vRaw_eq hT he he')]
  congr 1
  obtain ⟨ps, rfl, hps⟩ := list_parts hb'
  cases hps with
  | nil => rfl
  | @cons p a ps as _ _ =>
    have hne : (delimit p ++ (ps.map delimit).flatten).isEmpty = false := by cases p <;> rfl
    rw [List.map_cons, List.flatten_cons, hne]
    simp

-- Removing one level of frames from a sequence of frames concatenates their payloads.
private theorem unframeBits_frames (ps : List (List Bool)) :
    unframeBits (ps.map delimit).flatten = ps.flatten := by
  induction ps with
  | nil => simp [unframeBits]
  | cons p ps ih =>
    simp only [List.map_cons, List.flatten_cons]
    unfold unframeBits at ih ⊢
    rw [blocks_frame, ih]
    simp

-- The raw rows of a decoded grid, with their frames removed, are the frames of its raw entries.
private theorem unframe_grid {g : List Bool} {G : Certificate} (h : bitDecode g = some G) :
    ∃ L : List (List Bool), unframeBits g = (L.map delimit).flatten ∧
      List.Forall₂ (fun p a => bitDecode (α := Entry) p = some a) L G.flatten := by
  obtain ⟨rs, rfl, hrs⟩ := list_parts h
  rw [unframeBits_frames]
  clear h
  induction hrs with
  | nil => exact ⟨[], rfl, List.Forall₂.nil⟩
  | @cons r row rs G' hr _ ih =>
    obtain ⟨ls, rfl, hls⟩ := list_parts hr
    obtain ⟨L, hL, hf⟩ := ih
    refine ⟨ls ++ L, ?_, ?_⟩
    · simp [hL]
    · rw [List.flatten_cons]
      exact List.rel_append hls hf

-- Once the frame is over, the scan reads the rest of the input without output.
private theorem scan_idxStep_done (s : Bool × Option Bool) :
    ∀ rest, scan idxStep idxFinish (true, s) rest = idxFinish (true, s)
  | [] => rfl
  | _ :: rest => by simpa [scan, idxStep] using scan_idxStep_done s rest

-- On a complete frame, the scan copies its payload and remembers its last bit.
private theorem scan_idxStep_frame (q rest : List Bool) (l : Option Bool) :
    scan idxStep idxFinish (false, false, l) (delimit q ++ rest) =
      q ++ scan idxStep idxFinish (true, false, q.getLast?.or l) rest := by
  induction q generalizing l with
  | nil => simp [delimit, scan, idxStep]
  | cons e q ih =>
    simp only [delimit, List.cons_append, scan, idxStep, List.nil_append, ih]
    cases q with
    | nil => simp
    | cons c cs =>
      cases hz : (c :: cs).getLast? with
      | none => simp at hz
      | some z => simp [List.getLast?_cons_cons, hz]

-- The scan sends a raw entry to the canonical code of its tile index.
private theorem scan_idxStep_entry {p : List Bool} {a : Entry} (h : bitDecode p = some a) :
    scan idxStep idxFinish (false, false, none) p = encodeNat a.1 := by
  obtain ⟨v, b⟩ := a
  obtain ⟨q, rest, rfl, hq, -⟩ := decoded_pair_parts h
  have hv : decodeNat q = v := Option.some.inj hq
  rw [scan_idxStep_frame, scan_idxStep_done, ← hv, ← FramedCNF.normalizeNat_eq_encode_decode]
  cases hl : q.getLast? with
  | none => simp [idxFinish, FramedCNF.normalizeNat, hl]
  | some c => cases c <;> simp [idxFinish, FramedCNF.normalizeNat, hl]

public theorem idxCodes_eq {g : List Bool} {G : Certificate} (h : bitDecode g = some G) :
    idxCodes g = bitEncode (indices G) := by
  obtain ⟨L, hL, hf⟩ := unframe_grid h
  rw [idxCodes, hL, FrameMap.frameMap_frames]
  change _ = (((G.flatten.map Prod.fst).map encodeNat).map delimit).flatten
  clear hL h
  generalize G.flatten = es at hf
  induction hf with
  | nil => rfl
  | cons ha _ ih => simp [scan_idxStep_entry ha, ih]

public theorem countCheck_codes (js : List ℕ) :
    FrameCount.countCheck false (bitEncode js) [true, true] =
      js.all fun j => decide (¬ 2 ≤ js.count j) := by
  have hinj : Function.Injective encodeNat := Function.LeftInverse.injective decode_encodeNat
  change FrameCount.countCheck false ((js.map encodeNat).map delimit).flatten [true, true] = _
  rw [FrameCount.countCheck, undelimitBlocks_flatten_delimit]
  simp only [List.all_map, Function.comp_def, List.count_map_of_injective _ _ hinj,
    List.length_cons, List.length_nil]
  congr 1

private theorem not_isEmpty_eq {p : List Bool} {n : ℕ} (h : decodeNat p = n) :
    (!p.isEmpty) = decide (n ≠ 0) := by
  subst h
  simp only [ne_eq, decodeNat_eq_zero_iff]
  cases p <;> rfl

/-- On a decoded instance and grid, the raw check is the check. -/
private theorem checkRaw_eq {x g : List Bool} {i : EdgeMatchingPuzzleInstance} {G : Certificate}
    (hx : bitDecode x = some i) (hg : bitDecode g = some G) : checkRaw x g = check i G := by
  obtain ⟨ts, h, w⟩ := i
  obtain ⟨hT, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hH, hW⟩ := decode_pair_fields hx₁
  have eh : decodeNat (firstFrame (afterFrame x)) = h := Option.some.inj hH
  have ew : decodeNat (afterFrame (afterFrame x)) = w := Option.some.inj hW
  have hidx := idxCodes_eq hg
  have hrows : allF rowRaw (delimit (afterFrame (afterFrame x)) ++ firstFrame x) g =
      G.all (rowOk ts w) :=
    allF_decode hg fun b r hb => rowRaw_eq hT ew hb
  have hvert : all2 rowsRaw (firstFrame x) g (afterFrame g ++ [false]) =
      (decide (G ≠ []) && (G.zip G.tail).all fun q => rowsOk ts q.1 q.2) := by
    obtain ⟨qs, rfl, hqs⟩ := list_parts hg
    rw [all2_tail_frames _ _ (fun p => by simp [rowsRaw]) qs,
      all_zip_tail_forall₂ (fun b b' r r' hb hb' => rowsRaw_eq hT hb hb') hqs]
    have hl := hqs.length_eq
    simp only [ne_eq, ← List.length_eq_zero_iff, hl]
  have hlt : allF (fun T j => frameLt j T) (firstFrame x) (idxCodes g) =
      (indices G).all fun j => decide (j < ts.length) := by
    rw [hidx]
    exact allF_decode (bitDecode_bitEncode _) fun b a hb => by
      rw [frameLt_decode hT, Option.some.inj hb]
  have hcc : FrameCount.countCheck false (idxCodes g) [true, true] =
      (indices G).all fun j => decide (¬ 2 ≤ (indices G).count j) := by
    rw [hidx, countCheck_codes]
  have hcnt : all2 (fun _ _ _ => true) [] (idxCodes g) (firstFrame x) =
      decide ((indices G).length = ts.length) := by
    rw [hidx, all2_decode (bitDecode_bitEncode _) hT (Q := fun _ _ => true)
      fun _ _ _ _ _ _ => rfl]
    simp
  simp only [checkRaw, check, not_isEmpty_eq eh, not_isEmpty_eq ew, frameCountEq_decode hg, eh,
    hrows, hvert, hlt, hcc, hcnt]

/-! ### The verifier is polynomial-time -/

private theorem polyRotateRaw {f : List Bool → List Bool} (hf : IsPolyTime f) :
    IsPolyTime fun s => rotateRaw (f s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  exact polyPack (((hf.comp hA).comp hA).comp hA) (polyPack (hf.comp hF)
    (polyPack ((hf.comp hA).comp hF) (((hf.comp hA).comp hA).comp hF)))

private theorem polyRotRaw {t a : List Bool → List Bool} (ht : IsPolyTime t)
    (ha : IsPolyTime a) : IsPolyTime fun s => rotRaw (t s) (a s) :=
  polyIte (polyNatEq ht (polyConst [])) ha
    (polyIte (polyNatEq ht (polyConst [true])) (polyRotateRaw ha)
      (polyIte (polyNatEq ht (polyConst [false, true])) (polyRotateRaw (polyRotateRaw ha))
        (polyRotateRaw (polyRotateRaw (polyRotateRaw ha)))))

public theorem polyTileRaw {T e : List Bool → List Bool} (hT : IsPolyTime T)
    (he : IsPolyTime e) : IsPolyTime fun s => tileRaw (T s) (e s) :=
  polyRotRaw (he.comp polyAfterFrame) (polyFrameAt (he.comp polyFirstFrame) hT)

public theorem polyIdxCodes : IsPolyTime idxCodes :=
  (polyBlocks _ _ _).comp (FrameMap.polyFrameMap _ _ _)

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  -- On `δ(T) δ(e) e'`: the raw tiles, the entry and its neighbor.
  have hT := hF
  have hE := hA.comp hF
  have hE' := hA.comp hA
  have hH : IsPolyTime fun s => hRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.or (hE'.comp polyIsEmpty)
      (polyNatEq (((polyTileRaw hT hE).comp hA).comp hF)
        ((((polyTileRaw hT hE').comp hA).comp hA).comp hA))
  have hV : IsPolyTime fun s => vRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyNatEq ((((polyTileRaw hT hE).comp hA).comp hA).comp hF) ((polyTileRaw hT hE').comp hF)
  have hTurn : IsPolyTime fun s => turnRaw (firstFrame s) (afterFrame s) :=
    polyNatLt (hA.comp hA) (polyConst four)
  have hRow : IsPolyTime fun s => rowRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (polyFrameCountEq (hF.comp hF) hA)
      (polyAllF hTurn (polyConst []) hA))
      (polyAll2 hH (hF.comp hA) hA (polyAppend (hA.comp hA) (polyConst [false])))
  have hRows : IsPolyTime fun s => rowsRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.or (hE'.comp polyIsEmpty) (polyAll2 hV hF (hA.comp hF) (hA.comp hA))
  have hLt : IsPolyTime fun s => (fun T j => frameLt j T) (firstFrame s) (afterFrame s) :=
    polyFrameLt hA hF
  have hTrue : IsPolyTime fun s => (fun _ _ _ => true : List Bool → List Bool → List Bool → Bool)
      (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    combine (fun _ _ => true) polyIsEmpty polyIsEmpty
  have hTs := hX.comp hF
  have hHt := (hX.comp hA).comp hF
  have hWd := (hX.comp hA).comp hA
  have hIdx := hW.comp polyIdxCodes
  have hcount : IsPolyTime fun s => FrameCount.countCheck false (idxCodes (W s)) [true, true] :=
    (polyPair hIdx (polyConst [true, true])).comp (FrameCount.isPolyTime_countCheck false)
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and
      (polyNotB (hHt.comp polyIsEmpty)) (polyNotB (hWd.comp polyIsEmpty)))
      (polyFrameCountEq hHt hW))
      (polyAllF hRow (polyPack hWd hTs) hW))
      (polyAll2 hRows hTs hW (polyAppend (hW.comp hA) (polyConst [false]))))
      (polyAllF hLt hTs hIdx))
      hcount)
    (polyAll2 hTrue (polyConst []) hIdx hTs)

-- The verifier: the instance and the grid decode, and the raw check passes.
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := EdgeMatchingPuzzleInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable EdgeMatchingPuzzleInstance :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
        polyDecodable_nat))))
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hcert : PolyDecodable Certificate :=
    polyDecodable_list (polyDecodable_list (polyDecodable_prod polyDecodable_nat
      polyDecodable_nat))
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-! ### The certificate is short -/

public theorem length_encode_list_le {α : Type} [BitstringEncoding α] (l : List α) (M : ℕ)
    (h : ∀ a ∈ l, (bitEncode a).length ≤ M) : (bitEncode l).length ≤ l.length * (2 * M + 1) := by
  induction l with
  | nil => change (0 : ℕ) ≤ _; exact Nat.zero_le _
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih fun b hb => h b (by simp [hb])
    change (delimit (bitEncode a) ++ bitEncode l).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- **The certificate is short.** For positive width `w`, a grid of `h` rows of `w` entries, each
with the index of a tile and fewer than four turns, with as many entries as tiles, is at most
`16 (|x| + 1)²` bits long on an encoding `x` of the instance. -/
private theorem length_encode_grid_le {x : List Bool} {i : EdgeMatchingPuzzleInstance}
    (hx : bitDecode x = some i) (hw : 0 < i.2.2) {G : Certificate} (hG : G.length = i.2.1)
    (hr : ∀ r ∈ G, r.length = i.2.2) (he : ∀ r ∈ G, ∀ e ∈ r, e.1 < i.1.length ∧ e.2 < 4)
    (hc : i.2.1 * i.2.2 = i.1.length) :
    (bitEncode G).length ≤ 16 * (x.length + 1) ^ 2 := by
  obtain ⟨T, h, w⟩ := i
  dsimp only at hw hG hr he hc
  have hT : T.length ≤ x.length := Cslib.Complexity.PolynomialEncoding.decoded_fst_list_length_le hx
  have hent : ∀ r ∈ G, ∀ e ∈ r, (bitEncode e).length ≤ 2 * x.length + 3 := by
    intro r hr' e he'
    obtain ⟨hj, ht⟩ := he r hr' e he'
    have h₁ : e.1.size ≤ x.length := (Nat.size_le.2 (Nat.lt_two_pow_self.trans_le'
      (le_refl _))).trans (by omega)
    have h₂ : e.2.size ≤ 2 := Nat.size_le.2 (by omega)
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    omega
  have hrow : ∀ r ∈ G, (bitEncode r).length ≤ w * (2 * (2 * x.length + 3) + 1) := by
    intro r hr'
    have := length_encode_list_le r _ (hent r hr')
    rwa [hr r hr'] at this
  have hg := length_encode_list_le G _ hrow
  rw [hG] at hg
  have hhw : h ≤ h * w := Nat.le_mul_of_pos_right h hw
  have h₃ : h * (2 * (w * (2 * (2 * x.length + 3) + 1)) + 1) =
      2 * (h * w) * (4 * x.length + 7) + h := by ring
  rw [h₃] at hg
  have h₄ : 2 * (h * w) * (4 * x.length + 7) ≤ 2 * x.length * (4 * x.length + 7) :=
    Nat.mul_le_mul_right _ (by omega)
  nlinarith

/-- **EDGE-MATCHING PUZZLE belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem edgeMatchingPuzzle_mem_NP :
    edgeMatchingPuzzleDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 16 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := EdgeMatchingPuzzleInstance) x with
  | none =>
    simp [edgeMatchingPuzzleDec, hx, verify]
  | some i =>
    simp only [edgeMatchingPuzzleDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨G, hG, hlen, hr, he, hc⟩ := check_complete hw hf
      refine ⟨bitEncode G, ?_, ?_⟩
      · simpa using length_encode_grid_le hx hw.2 hlen hr he hc
      · simp [verify, hx, checkRaw_eq hx (bitDecode_bitEncode G), hG]
    · rintro ⟨w, -, hv⟩
      simp only [verify, Bool.and_eq_true] at hv
      obtain ⟨⟨-, hwd⟩, hc⟩ := hv
      obtain ⟨G, hG⟩ := Option.isSome_iff_exists.1 hwd
      rw [checkRaw_eq hx hG] at hc
      exact check_sound hc

end MetaMathlibExt.Complexity.NPComplete.EdgeMatchingPuzzle
