/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.OneByNEdgeMatchingPuzzleDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Tactic.Linarith

/-!
# 1 × n EDGE-MATCHING PUZZLE belongs to NP

A certificate is a list of records `(j, k)`, one per cell of the `1 × n` strip, from left to right:
the cell holds tile `j`, turned `k` quarter turns clockwise. The check `check i T` asks that there
are as many records as tiles, that every record has `j < n` and `k < 4`, that the tile numbers of
the records are pairwise distinct, that there is a record, and that for every two adjacent cells
the right color of the turned tile on the left equals the left color of the turned tile on the
right. `rightColor k q` and `leftColor k q` are these colors of a tile `q` turned `k` quarter turns
when `k < 4` (`rightColor_eq`, `leftColor_eq`); a tile number past the last tile reads the tile
`(0, 0, 0, 0)`.

* `check_sound`, `check_complete`: a passing certificate gives a nonempty instance and an assembly
  of its tiles into the strip, with the tile and the turns of each cell read off its record; an
  assembly of the tiles of a nonempty instance passes the certificate that records the tile and
  the turns of each cell. On an encoding `x` of the instance, this certificate has at most
  `5 (|x| + 1)²` bits (`length_certificateOf_le`).
* `checkRaw`: the check on bit strings: the checks are read on the raw input with the
  polynomial-time loops over frames of
  `Cslib.Complexity.PolynomialEncoding.FrameLoop` (`polyCheckRaw`); `checkRaw_eq`
  relates it to `check`. Adjacent cells are read by pairing every frame of the certificate with the
  frame after it, and the last one with an empty frame (`chainRaw_eq`). The tile numbers are
  distinct exactly when no frame occurs twice among their canonical binary codes
  (`Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck`); the codes are made canonical
  first, because a raw certificate may write one number in several ways (`idxCodes`, which keeps
  the first field of every record with the scan `fieldStep` and then normalizes it). The raw check
  also asks that the instance and the certificate decode.
* `oneByNEdgeMatchingPuzzle_mem_NP`: 1 × n EDGE-MATCHING PUZZLE belongs to NP.

The layout of the proof (a decoded check with `check_sound` and `check_complete`, a raw check with
`checkRaw_eq` and `polyCheckRaw`, and the section titles) follows
`CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`, `length_certificateOf_le` follows
its `length_certificateOf_le_of_decode`, and the proof of `oneByNEdgeMatchingPuzzle_mem_NP`, its
polynomial-time part included, follows those of its `polyVerify` and
`conjunctiveBooleanQuery_mem_NP`. The helpers adapted from other modules are gathered in the first
section, each with a comment naming its source: the scan helpers of
`CSLibExt.Complexity.NPComplete.KAnonymityMemNP`, the private `blocks_of_decode` of
`CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop` (with the proof of the private
`list_frames` of `CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP` and other
modules). Outside that section, the count argument of `countCheck_idx` adapts the second half of
the private `canon_iff` of `KAnonymityMemNP`, and the scan `fieldStep` has the transition table of
the scan that defines `firstFrame`, with its states renumbered.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OneByNEdgeMatchingPuzzle

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (scan polyAppend polyPair polyBlocks unframeBits
  unframeBits_encode)
open Cslib.Complexity.PolynomialEncoding.FrameMap (frameMap frameMap_frames polyFrameMap)
open Cslib.Complexity.PolynomialEncoding.FrameCount (countCheck isPolyTime_countCheck)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode)
open MetaMathlibExt.Complexity.NPComplete.EdgeMatchingPuzzle (rotate placed
  EdgeMatchingPuzzleFeasible)

/-! ### Helpers adapted from other modules

Each declaration of this section copies or adapts a declaration of another module, named in the
comment above it. The four scan helpers copied from `KAnonymityMemNP.lean` also occur, under these
or other names, among the private helpers of `DirectedTwoDisjointConnectingPathsMemNP.lean`,
`MatchingWithConflictPairsMemNP.lean` and `TwoDimensionalConsecutiveSetsMemNP.lean`. -/

-- Copy of the private `natStep` of `KAnonymityMemNP.lean`: with `natFinish`, the scan that writes
-- a payload in canonical binary.
private def natStep (_ : Option Bool) (b : Bool) : Option Bool × List Bool := (some b, [b])

-- Copy of the private `natFinish` of `KAnonymityMemNP.lean`.
private def natFinish (q : Option Bool) : List Bool := if q = some false then [true] else []

-- Copy of the private `scan_nat_aux` of `KAnonymityMemNP.lean`.
private theorem scan_nat_aux (p : List Bool) (q : Option Bool) :
    scan natStep natFinish q p = p ++ natFinish (p.getLast?.or q) := by
  induction p generalizing q with
  | nil => rfl
  | cons b p ih =>
    simp only [scan, natStep, ih, List.cons_append]
    cases p <;> simp [List.getLast?_cons]

-- Copy of the private `scan_nat` of `KAnonymityMemNP.lean`.
private theorem scan_nat (p : List Bool) : scan natStep natFinish none p = normalizeNat p := by
  rw [scan_nat_aux, normalizeNat]
  cases h : p.getLast? with
  | none => simp [natFinish]
  | some b => cases b <;> simp [natFinish]

-- The private `blocks_of_decode` of `FrameLoop.lean`, followed by the public `blocks_decode_sound`;
-- the same proof as the private `list_frames` of `MinimumEquivalentDigraphMemNP.lean` and
-- `NoWaitFlowShopSchedulingMemNP.lean`, `list_parts` of `EdgeMatchingPuzzle.lean` and
-- `BoundedOccurrenceThreeSat.lean`, `blocks_of_decode` of `ResourceConstrainedSchedulingMemNP.lean`
-- and `frames_of_decode` of `MaximumWeightConnectedSubgraphMemNP.lean`.
private theorem list_parts {α : Type} [BitstringEncoding α] {r : List Bool} {as : List α}
    (h : bitDecode (α := List α) r = some as) :
    ∃ ps : List (List Bool), r = (ps.map delimit).flatten ∧
      List.Forall₂ (fun p a => bitDecode (α := α) p = some a) ps as := by
  change (undelimitBlocks r).bind (List.mapM bitDecode) = some as at h
  obtain ⟨ps, hps, hm⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨ps, Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hps,
    List.mapM_eq_some_iff_forall₂.mp hm⟩

/-! ### Colors of a turned tile -/

/-- The right color of the tile `q = (t, r, b, l)` turned `k` quarter turns clockwise, for
`k < 4`: `r`, `t`, `l` or `b`. -/
private def rightColor (k : ℕ) (q : ℕ × ℕ × ℕ × ℕ) : ℕ :=
  if k = 0 then q.2.1 else if k = 1 then q.1 else if k = 2 then q.2.2.2 else q.2.2.1

/-- The left color of the tile `q = (t, r, b, l)` turned `k` quarter turns clockwise, for
`k < 4`: `l`, `b`, `r` or `t`. -/
private def leftColor (k : ℕ) (q : ℕ × ℕ × ℕ × ℕ) : ℕ :=
  if k = 0 then q.2.2.2 else if k = 1 then q.2.2.1 else if k = 2 then q.2.1 else q.1

private theorem rightColor_eq {k : ℕ} (hk : k < 4) (q : ℕ × ℕ × ℕ × ℕ) :
    rightColor k q = (rotate^[k] q).2.1 := by
  obtain ⟨t, r, b, l⟩ := q
  match k, hk with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | _ + 4, h => omega

private theorem leftColor_eq {k : ℕ} (hk : k < 4) (q : ℕ × ℕ × ℕ × ℕ) :
    leftColor k q = (rotate^[k] q).2.2.2 := by
  obtain ⟨t, r, b, l⟩ := q
  match k, hk with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | _ + 4, h => omega

/-! ### The check on decoded instances -/

/-- A record names one of the `n` tiles and turns it fewer than four times. -/
private def recOk (n : ℕ) (R : ℕ × ℕ) : Bool :=
  decide (R.1 < n) && decide (R.2 < 4)

/-- The tile of a record: tile number `j` of the instance, or `(0, 0, 0, 0)` past the last tile. -/
private def tileOf (i : OneByNEdgeMatchingPuzzleInstance) (R : ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  i.getD R.1 (0, 0, 0, 0)

/-- The records of two adjacent cells match: the right color of the turned tile of the first is
the left color of the turned tile of the second. -/
private abbrev Matches (i : OneByNEdgeMatchingPuzzleInstance) (R R' : ℕ × ℕ) : Prop :=
  rightColor R.2 (tileOf i R) = leftColor R'.2 (tileOf i R')

/-- The check of a certificate against a decoded instance. -/
private def check (i : OneByNEdgeMatchingPuzzleInstance) (T : List (ℕ × ℕ)) : Bool :=
  (decide (i.length = T.length) && (i.zip T).all fun p => recOk i.length p.2) &&
    decide (T.map Prod.fst).Nodup && (!T.isEmpty && decide (T.IsChain (Matches i)))

/-- **Soundness.** A passing certificate gives a nonempty instance and an assembly of its tiles
into the strip. -/
private theorem check_sound {i : OneByNEdgeMatchingPuzzleInstance} {T : List (ℕ × ℕ)}
    (h : check i T = true) : WellFormed i ∧ EdgeMatchingPuzzleFeasible (strip i) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true']
    at h
  obtain ⟨⟨⟨hlen, hrec⟩, hnd⟩, hne, hch⟩ := h
  -- The record of cell `x`.
  have hrec' : ∀ x (hx : x < T.length), T[x].1 < i.length ∧ T[x].2 < 4 := by
    intro x hx
    have hx' : x < i.length := hlen ▸ hx
    have hz : x < (i.zip T).length := by simp [hx, hx']
    have := hrec _ (List.getElem_mem hz)
    simpa [List.getElem_zip, recOk] using this
  have hT : T ≠ [] := by
    rintro rfl
    simp at hne
  refine ⟨?_, ?_⟩
  · change i ≠ []
    rintro rfl
    exact hT (List.eq_nil_of_length_eq_zero (by simpa using hlen.symm))
  have hx : ∀ x : Fin i.length, (x : ℕ) < T.length := fun x => x.2.trans_eq hlen
  -- Cell `x` holds tile `T[x].1`, turned `T[x].2` quarter turns.
  let place : Fin 1 × Fin i.length → Fin i.length := fun p =>
    ⟨(T[(p.2 : ℕ)]'(hx p.2)).1, (hrec' p.2 (hx p.2)).1⟩
  let turns : Fin 1 × Fin i.length → Fin 4 := fun p =>
    ⟨(T[(p.2 : ℕ)]'(hx p.2)).2, (hrec' p.2 (hx p.2)).2⟩
  have hinj : Function.Injective place := by
    rintro ⟨y, x⟩ ⟨y', x'⟩ he
    have he' : (T.map Prod.fst)[(x : ℕ)]'(by simpa using hx x) =
        (T.map Prod.fst)[(x' : ℕ)]'(by simpa using hx x') := by
      simpa [place] using congrArg Fin.val he
    exact Prod.ext (Subsingleton.elim y y') (Fin.ext (hnd.getElem_inj_iff.mp he'))
  refine ⟨place, (Fintype.bijective_iff_injective_and_card place).mpr ⟨hinj, by simp⟩, turns,
    ?_, ?_⟩
  · rintro y x ⟨x', hx'⟩ hxx'
    simp only at hxx'
    subst hxx'
    have hx1 : (x : ℕ) + 1 < T.length := hx'.trans_eq hlen
    have hm := List.isChain_iff_getElem.mp hch x hx1
    simp only [Matches, tileOf, List.getD_eq_getElem _ _ (hrec' x (hx x)).1,
      List.getD_eq_getElem _ _ (hrec' _ hx1).1, rightColor_eq (hrec' x (hx x)).2,
      leftColor_eq (hrec' _ hx1).2] at hm
    exact hm
  · rintro ⟨y, hy⟩ ⟨y', hy'⟩ x hyy'
    simp only [strip] at hy hy' hyy'
    omega

/-- The certificate of an assembly: the record of cell `x` holds its tile number and its number of
quarter turns. -/
private def certificateOf {n : ℕ} (place : Fin 1 × Fin n → Fin n)
    (turns : Fin 1 × Fin n → Fin 4) : List (ℕ × ℕ) :=
  List.ofFn fun x : Fin n => ((place (0, x) : ℕ), (turns (0, x) : ℕ))

/-- **Completeness.** An assembly of the tiles of a nonempty instance passes its certificate. -/
private theorem check_complete {i : OneByNEdgeMatchingPuzzleInstance} (hw : WellFormed i)
    {place : Fin 1 × Fin i.length → Fin i.length} (hinj : Function.Injective place)
    {turns : Fin 1 × Fin i.length → Fin 4}
    (hh : ∀ (y : Fin 1) (x x' : Fin i.length), (x' : ℕ) = (x : ℕ) + 1 →
      (placed (strip i) place turns (y, x)).2.1 = (placed (strip i) place turns (y, x')).2.2.2) :
    check i (certificateOf place turns) = true := by
  have hlen : (certificateOf place turns).length = i.length := List.length_ofFn
  have hpos : 0 < i.length := List.length_pos_iff.mpr hw
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true']
  refine ⟨⟨⟨hlen.symm, fun p hp => ?_⟩, ?_⟩, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := List.mem_ofFn.mp (List.of_mem_zip hp).2
    rw [← hx]
    simp [recOk]
  · rw [certificateOf, List.map_ofFn]
    refine List.nodup_ofFn.mpr fun a b h => ?_
    have := hinj (Fin.ext (by simpa using h) : place (0, a) = place (0, b))
    simpa using congrArg Prod.snd this
  · rw [List.isEmpty_eq_false_iff_exists_mem]
    exact ⟨_, List.getElem_mem (hlen ▸ hpos)⟩
  · rw [List.isChain_iff_getElem]
    intro x hx
    rw [hlen] at hx
    simp only [certificateOf, List.getElem_ofFn, Matches, tileOf,
      List.getD_eq_getElem _ _ (place _).isLt, rightColor_eq (turns _).isLt,
      leftColor_eq (turns _).isLt]
    exact hh 0 ⟨x, by omega⟩ ⟨x + 1, hx⟩ rfl

/-! ### The check on raw bit strings -/

/-- `rightColor`, read on a raw number of turns `k` and a raw tile `q`. -/
private def rightColorRaw (k q : List Bool) : List Bool :=
  if k.isEmpty then firstFrame (afterFrame q)
  else if decide (decodeNat k = 1) then firstFrame q
  else if decide (decodeNat k = 2) then afterFrame (afterFrame (afterFrame q))
  else firstFrame (afterFrame (afterFrame q))

/-- `leftColor`, read on a raw number of turns `k` and a raw tile `q`. -/
private def leftColorRaw (k q : List Bool) : List Bool :=
  if k.isEmpty then afterFrame (afterFrame (afterFrame q))
  else if decide (decodeNat k = 1) then firstFrame (afterFrame (afterFrame q))
  else if decide (decodeNat k = 2) then firstFrame (afterFrame q)
  else firstFrame q

/-- `recOk`, read on the raw instance `X`, a raw tile, which it does not read, and a raw record
`R`. -/
private def recOkRaw (X _q R : List Bool) : Bool :=
  frameLt (firstFrame R) X && decide (decodeNat (afterFrame R) < 4)

/-- `Matches`, read on the raw instance `X` and raw records `R` and `R'`; an empty `R'`, which
follows the last record, matches. -/
private def matchesRaw (X R R' : List Bool) : Bool :=
  R'.isEmpty || decide (decodeNat (rightColorRaw (afterFrame R) (frameAt (firstFrame R) X)) =
    decodeNat (leftColorRaw (afterFrame R') (frameAt (firstFrame R') X)))

-- The step of the scan that defines the public `FrameLoop.firstFrame`, with states renumbered.
/-- The scan that keeps the first field `j` of a raw record `delimit j ++ k`: state `0` reads a
marker bit, state `1` reads a payload bit of `j` and writes it, and state `2` has passed the end of
`j`. -/
private def fieldStep (q : Fin 3) (b : Bool) : Fin 3 × List Bool :=
  if q = 1 then (0, [b]) else if q = 0 ∧ b then (1, []) else (2, [])

/-- The frames of the canonical codes of the tile numbers of the records of a raw certificate. -/
private def idxCodes (w : List Bool) : List Bool :=
  frameMap natStep natFinish none (frameMap fieldStep (fun _ => []) 0 w)

/-- The check on a raw instance `x` and a raw certificate `w`: the checks of the records, of the
tile numbers and of adjacent cells pass, and both decode. -/
private def checkRaw (x w : List Bool) : Bool :=
  all2 recOkRaw x x w && countCheck false (idxCodes w) [true, true] &&
    all2 matchesRaw x w (afterFrame w ++ delimit []) &&
      (bitDecode (α := List (ℕ × ℕ)) w).isSome &&
        (bitDecode (α := OneByNEdgeMatchingPuzzleInstance) x).isSome

/-! ### The raw check reads the decoded instance -/

-- The colors of a decoded raw tile.
private theorem rightColorRaw_eq (k : List Bool) {q : List Bool} {tile : ℕ × ℕ × ℕ × ℕ}
    (hq : bitDecode q = some tile) :
    decodeNat (rightColorRaw k q) = rightColor (decodeNat k) tile := by
  obtain ⟨t, r, b, l⟩ := tile
  obtain ⟨ht, hq₁⟩ := decode_pair_fields hq
  obtain ⟨hr, hq₂⟩ := decode_pair_fields hq₁
  obtain ⟨hb, hl⟩ := decode_pair_fields hq₂
  have h0 : k.isEmpty = decide (decodeNat k = 0) := by
    cases k with
    | nil => rfl
    | cons b k => simp [decodeNat_eq_zero_iff]
  simp only [rightColorRaw, rightColor, h0, decide_eq_true_eq]
  split_ifs <;> simp [Option.some.inj ht, Option.some.inj hr, Option.some.inj hb,
    Option.some.inj hl]

private theorem leftColorRaw_eq (k : List Bool) {q : List Bool} {tile : ℕ × ℕ × ℕ × ℕ}
    (hq : bitDecode q = some tile) :
    decodeNat (leftColorRaw k q) = leftColor (decodeNat k) tile := by
  obtain ⟨t, r, b, l⟩ := tile
  obtain ⟨ht, hq₁⟩ := decode_pair_fields hq
  obtain ⟨hr, hq₂⟩ := decode_pair_fields hq₁
  obtain ⟨hb, hl⟩ := decode_pair_fields hq₂
  have h0 : k.isEmpty = decide (decodeNat k = 0) := by
    cases k with
    | nil => rfl
    | cons b k => simp [decodeNat_eq_zero_iff]
  simp only [leftColorRaw, leftColor, h0, decide_eq_true_eq]
  split_ifs <;> simp [Option.some.inj ht, Option.some.inj hr, Option.some.inj hb,
    Option.some.inj hl]

-- The colors of the turned tile of a record `delimit j ++ k`, read in the raw instance `X`. A tile
-- number past the last tile reads the empty frame, all of whose fields are `0`, as `tileOf` reads
-- the tile `(0, 0, 0, 0)` there.
private theorem colorsRaw_tile {X : List Bool} {i : OneByNEdgeMatchingPuzzleInstance}
    (hX : bitDecode X = some i) (j k : List Bool) :
    decodeNat (rightColorRaw k (frameAt j X)) =
        rightColor (decodeNat k) (i.getD (decodeNat j) (0, 0, 0, 0)) ∧
      decodeNat (leftColorRaw k (frameAt j X)) =
        leftColor (decodeNat k) (i.getD (decodeNat j) (0, 0, 0, 0)) := by
  by_cases hj : decodeNat j < i.length
  · rw [List.getD_eq_getElem _ _ hj]
    exact ⟨rightColorRaw_eq k (frameAt_decode hX hj), leftColorRaw_eq k (frameAt_decode hX hj)⟩
  -- The blocks of `X` decode one by one to the tiles, so `X` has no block at index `j`.
  change (undelimitBlocks X).bind (List.mapM bitDecode) = some i at hX
  obtain ⟨bs, hbs, hm⟩ := Option.bind_eq_some_iff.mp hX
  have hlen : bs.length ≤ decodeNat j :=
    (List.mapM_eq_some_iff_forall₂.mp hm).length_eq ▸ not_lt.mp hj
  have hnil : frameAt j X = [] := by
    simp only [frameAt, hbs]
    exact List.getD_eq_default _ _ hlen
  rw [hnil, List.getD_eq_default _ _ (not_lt.mp hj)]
  constructor
  · simp only [rightColorRaw, rightColor]
    split_ifs <;> rfl
  · simp only [leftColorRaw, leftColor]
    split_ifs <;> rfl

private theorem recOkRaw_eq {X : List Bool} {i : OneByNEdgeMatchingPuzzleInstance}
    (hX : bitDecode X = some i) (q : List Bool) {R : List Bool} {r : ℕ × ℕ}
    (hR : bitDecode R = some r) : recOkRaw X q R = recOk i.length r := by
  have h₁ : decodeNat (firstFrame R) = r.1 := Option.some.inj (decode_pair_fields hR).1
  have h₂ : decodeNat (afterFrame R) = r.2 := Option.some.inj (decode_pair_fields hR).2
  rw [recOkRaw, recOk, frameLt_decode hX, h₁, h₂]

private theorem matchesRaw_eq {X R R' : List Bool} {i : OneByNEdgeMatchingPuzzleInstance}
    {r r' : ℕ × ℕ} (hX : bitDecode X = some i) (hR : bitDecode R = some r)
    (hR' : bitDecode R' = some r') : matchesRaw X R R' = decide (Matches i r r') := by
  obtain ⟨j, k⟩ := r
  obtain ⟨j', k'⟩ := r'
  obtain ⟨hj, hk⟩ := decode_pair_fields hR
  obtain ⟨hj', hk'⟩ := decode_pair_fields hR'
  have hne : R'.isEmpty = false := by
    obtain ⟨p, s, rfl, -, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hR'
    cases p <;> rfl
  simp only [matchesRaw, hne, Bool.false_or, (colorsRaw_tile hX (firstFrame R) (afterFrame R)).1,
    (colorsRaw_tile hX (firstFrame R') (afterFrame R')).2,
    Option.some.inj hj, Option.some.inj hk, Option.some.inj hj', Option.some.inj hk', Matches,
    tileOf]
  exact decide_eq_decide.mpr Iff.rfl

-- On a decoded certificate, pairing every frame with the frame after it, and the last one with an
-- empty frame, reads that there is a record and that the records of adjacent cells match.
private theorem chainRaw_eq {X w : List Bool} {i : OneByNEdgeMatchingPuzzleInstance}
    {T : List (ℕ × ℕ)} (hX : bitDecode X = some i) (hw : bitDecode w = some T) :
    all2 matchesRaw X w (afterFrame w ++ delimit []) =
      (!T.isEmpty && decide (T.IsChain (Matches i))) := by
  obtain ⟨ps, rfl, hf⟩ := list_parts hw
  clear hw
  cases hf with
  | nil =>
    have he : afterFrame (([] : List (List Bool)).map delimit).flatten ++ delimit [] =
        (([[]] : List (List Bool)).map delimit).flatten := rfl
    rw [he, all2_frames]
    rfl
  | @cons p r ps' T' hp hf =>
    have he : afterFrame ((p :: ps').map delimit).flatten ++ delimit [] =
        ((ps' ++ [[]]).map delimit).flatten := by
      simp
    rw [he, all2_frames, List.length_cons, List.length_append, List.length_singleton,
      decide_eq_true rfl, Bool.true_and, List.isEmpty_cons, Bool.not_false, Bool.true_and]
    clear he
    induction hf generalizing p r with
    | nil => simp [matchesRaw]
    | @cons p' r' ps'' T'' hp' _ ih =>
      rw [List.cons_append, List.zip_cons_cons, List.all_cons, ih hp',
        matchesRaw_eq hX hp hp']
      simp only [List.isChain_cons_cons, Bool.decide_and]

-- On a raw record `delimit j ++ k`, the scan `fieldStep` writes `j`.
private theorem scan_fieldStep (j k : List Bool) :
    scan fieldStep (fun _ => []) 0 (delimit j ++ k) = j := by
  induction j with
  | nil =>
    simp only [delimit, List.cons_append, List.nil_append, scan]
    simp only [fieldStep, Fin.reduceEq, Bool.false_eq_true, and_false, ↓reduceIte, List.nil_append]
    -- Past the end of `j`, the scan stays in state `2` and writes nothing.
    induction k with
    | nil => rfl
    | cons b k ih => simpa [scan, fieldStep] using ih
  | cons b j ih => simpa [delimit, scan, fieldStep] using ih

-- On a decoded certificate, the codes are the canonical codes of the tile numbers.
private theorem idxCodes_eq {w : List Bool} {T : List (ℕ × ℕ)} (h : bitDecode w = some T) :
    idxCodes w = (T.map fun r => delimit (encodeNat r.1)).flatten := by
  obtain ⟨ps, rfl, hf⟩ := list_parts h
  have hmap : (ps.map fun p => delimit (scan fieldStep (fun _ => []) 0 p)) =
      (ps.map (scan fieldStep (fun _ => []) 0)).map delimit := by simp
  rw [idxCodes, frameMap_frames, hmap, frameMap_frames]
  simp only [List.map_map, Function.comp_def, scan_nat, normalizeNat_eq_encode_decode]
  congr 1
  clear h hmap
  induction hf with
  | nil => rfl
  | @cons p r ps T hp _ ih =>
    obtain ⟨j, k⟩ := r
    obtain ⟨q, s, rfl, hq, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hp
    simp only [List.map_cons, ih, scan_fieldStep, Option.some.inj hq]

-- On the canonical codes of the tile numbers, the multiplicity check with the bound `2` says that
-- the tile numbers are pairwise distinct. The count argument adapts the second half of the private
-- `canon_iff` of `KAnonymityMemNP.lean`.
private theorem countCheck_idx (T : List (ℕ × ℕ)) :
    countCheck false (T.map fun r => delimit (encodeNat r.1)).flatten [true, true] =
      decide (T.map Prod.fst).Nodup := by
  have hm : (T.map fun r => delimit (encodeNat r.1)) =
      ((T.map Prod.fst).map encodeNat).map delimit := by
    simp [List.map_map, Function.comp_def]
  have hinj : Function.Injective encodeNat := encodingNatBool.encode_injective
  rw [hm]
  simp only [countCheck, undelimitBlocks_flatten_delimit]
  rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff, List.nodup_iff_count_le_one,
    List.forall_mem_map]
  simp only [List.count_map_of_injective _ _ hinj, List.length_cons, List.length_nil]
  constructor
  · intro h a
    by_cases ha : a ∈ T.map Prod.fst
    · have := h a ha
      simp only [beq_false, Bool.not_eq_true', decide_eq_false_iff_not] at this
      omega
    · rw [List.count_eq_zero_of_not_mem ha]
      omega
  · intro h a _
    have := h a
    simp only [beq_false, Bool.not_eq_true', decide_eq_false_iff_not]
    omega

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : OneByNEdgeMatchingPuzzleInstance}
    {T : List (ℕ × ℕ)} (hx : bitDecode x = some i) (hw : bitDecode w = some T) :
    checkRaw x w = check i T := by
  simp only [checkRaw, check, hx, hw, Option.isSome_some, Bool.and_true]
  rw [all2_decode hx hw (Q := fun _ r => recOk i.length r)
      (fun q R _ r _ hR => recOkRaw_eq hx q hR),
    idxCodes_eq hw, countCheck_idx, chainRaw_eq hx hw]

/-! ### The verifier is polynomial-time -/

private theorem polyRightColorRaw {K Q : List Bool → List Bool} (hK : IsPolyTime K)
    (hQ : IsPolyTime Q) : IsPolyTime fun s => rightColorRaw (K s) (Q s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have h1 := polyNatEq hK (polyConst (encodeNat 1))
  have h2 := polyNatEq hK (polyConst (encodeNat 2))
  simp only [decode_encodeNat] at h1 h2
  exact polyIte (hK.comp polyIsEmpty) (hQ.comp (hA.comp hF))
    (polyIte h1 (hQ.comp hF)
      (polyIte h2 (hQ.comp ((hA.comp hA).comp hA)) (hQ.comp ((hA.comp hA).comp hF))))

private theorem polyLeftColorRaw {K Q : List Bool → List Bool} (hK : IsPolyTime K)
    (hQ : IsPolyTime Q) : IsPolyTime fun s => leftColorRaw (K s) (Q s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have h1 := polyNatEq hK (polyConst (encodeNat 1))
  have h2 := polyNatEq hK (polyConst (encodeNat 2))
  simp only [decode_encodeNat] at h1 h2
  exact polyIte (hK.comp polyIsEmpty) (hQ.comp ((hA.comp hA).comp hA))
    (polyIte h1 (hQ.comp ((hA.comp hA).comp hF))
      (polyIte h2 (hQ.comp (hA.comp hF)) (hQ.comp hF)))

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  -- On `delimit X ++ delimit q ++ R`: the instance, a tile and a record.
  have h4 := polyNatLt ((hA.comp hA).comp hA) (polyConst (encodeNat 4))
  simp only [decode_encodeNat] at h4
  have hRecOk : IsPolyTime fun s => recOkRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.and (polyFrameLt ((hA.comp hA).comp hF) hF) h4
  -- On `delimit X ++ delimit R ++ R'`: the instance and two records.
  have hTile := polyFrameAt ((hA.comp hF).comp hF) hF
  have hTile' := polyFrameAt ((hA.comp hA).comp hF) hF
  have hMatch : IsPolyTime fun s => matchesRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.or ((hA.comp hA).comp polyIsEmpty)
      (polyNatEq (polyRightColorRaw ((hA.comp hF).comp hA) hTile)
        (polyLeftColorRaw ((hA.comp hA).comp hA) hTile'))
  have hIdx : IsPolyTime fun s => idxCodes (W s) :=
    hW.comp ((polyFrameMap fieldStep (fun _ => []) 0).comp (polyFrameMap natStep natFinish none))
  have h₁ := polyAll2 hRecOk hX hX hW
  have h₂ := (polyPair hIdx (polyConst [true, true])).comp (isPolyTime_countCheck false)
  have h₃ := polyAll2 hMatch hX hW (polyAppend (hW.comp hA) (polyConst (delimit [])))
  -- Decoding the tiles and the records.
  have hN := polyDecodable_nat
  have hDx : IsPolyTime fun s => (bitDecode (α := OneByNEdgeMatchingPuzzleInstance) (X s)).isSome :=
    polyDecodable_list (polyDecodable_prod hN (polyDecodable_prod hN (polyDecodable_prod hN hN))) _
      hX
  have hDw : IsPolyTime fun s => (bitDecode (α := List (ℕ × ℕ)) (W s)).isSome :=
    polyDecodable_list (polyDecodable_prod hN hN) _ hW
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and h₁ h₂) h₃) hDw) hDx

/-! ### The certificate is short -/

/-- **The certificate is short.** On an encoding `x` of an instance, the certificate of an
assembly of its tiles is at most `5 (|x| + 1)²` bits long. -/
private theorem length_certificateOf_le {x : List Bool} {i : OneByNEdgeMatchingPuzzleInstance}
    (hx : bitDecode x = some i) (place : Fin 1 × Fin i.length → Fin i.length)
    (turns : Fin 1 × Fin i.length → Fin 4) :
    (bitEncode (certificateOf place turns)).length ≤ 5 * (x.length + 1) ^ 2 := by
  have hn : i.length ≤ x.length := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hx
  -- The record of cell `y` is a tile number below `n ≤ |x|` and a number of turns below `4`, so
  -- its frame has at most `4 |x| + 7` bits.
  have hcell : ∀ y : Fin i.length,
      (delimit (bitEncode ((place (0, y) : ℕ), (turns (0, y) : ℕ)))).length ≤
        4 * x.length + 7 := by
    intro y
    have hj : (place (0, y) : ℕ).size ≤ x.length :=
      Nat.size_le.mpr (((place (0, y)).isLt.trans_le hn).trans Nat.lt_two_pow_self)
    have hk : (turns (0, y) : ℕ).size ≤ 2 :=
      Nat.size_le.mpr (lt_of_lt_of_le (turns (0, y)).isLt (by norm_num))
    simp only [length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length]
    omega
  rw [certificateOf, Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap,
    List.length_flatMap, List.map_ofFn, List.sum_ofFn]
  calc ∑ y : Fin i.length, (delimit (bitEncode ((place (0, y) : ℕ), (turns (0, y) : ℕ)))).length
      ≤ ∑ _y : Fin i.length, (4 * x.length + 7) := Finset.sum_le_sum fun y _ => hcell y
    _ = i.length * (4 * x.length + 7) := by simp
    _ ≤ x.length * (4 * x.length + 7) := Nat.mul_le_mul_right _ hn
    _ ≤ 5 * (x.length + 1) ^ 2 := by nlinarith

/-- **1 × n EDGE-MATCHING PUZZLE belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem oneByNEdgeMatchingPuzzle_mem_NP :
    oneByNEdgeMatchingPuzzleDec ∈ Cslib.Complexity.NP := by
  classical
  -- The verifier runs the raw check on the two halves of a pair. On the encoding
  -- `delimit (bitEncode x) ++ bitEncode w` of a pair `(x, w)`, the first frame and the bits after
  -- it give back `x` and `w` through `unframeBits`.
  have hu : IsPolyTime unframeBits := polyBlocks [] (fun b => [b]) (fun _ => [])
  have hV : IsPolyTime fun q : List Bool × List Bool => checkRaw q.1 q.2 := by
    refine polyFromRaw (polyCheckRaw (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)) ?_
    rintro ⟨x, w⟩
    change checkRaw (unframeBits (firstFrame (delimit (bitEncode x) ++ bitEncode w)))
      (unframeBits (afterFrame (delimit (bitEncode x) ++ bitEncode w))) = checkRaw x w
    rw [firstFrame_delimit, afterFrame_delimit, unframeBits_encode, unframeBits_encode]
  refine ⟨Polynomial.C 5 * (Polynomial.X + 1) ^ 2, fun q => checkRaw q.1 q.2, hV, fun x => ?_⟩
  cases hx : bitDecode (α := OneByNEdgeMatchingPuzzleInstance) x with
  | none =>
    simp [oneByNEdgeMatchingPuzzleDec, hx, checkRaw]
  | some i =>
    simp only [oneByNEdgeMatchingPuzzleDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, place, hbij, turns, hh, -⟩
      refine ⟨bitEncode (certificateOf place turns), ?_, ?_⟩
      · refine (length_certificateOf_le hx place turns).trans (le_of_eq ?_)
        simp
      · rw [checkRaw_eq hx (bitDecode_bitEncode _)]
        exact check_complete hw hbij.1 hh
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := List (ℕ × ℕ)) w with
      | none => simp [checkRaw, hw] at hv
      | some T =>
        rw [checkRaw_eq hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.OneByNEdgeMatchingPuzzle
