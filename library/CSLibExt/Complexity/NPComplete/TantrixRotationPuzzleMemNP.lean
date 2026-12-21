/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.TantrixRotationPuzzleDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.ClosestBinarySucc
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Tactic.IntervalCases

/-!
# TANTRIX ROTATION PUZZLE belongs to NP

A certificate is a list of natural numbers, one rotation per tile, in the order of the tiles; a
rotation above `5` is read as `5`. The check `check i T` asks that the positions of the tiles are
distinct, that every tile is a Tantrix tile, that `T` has one entry per tile, and that for all
tiles `j` and `k` and every edge `e < 6`, if tile `k` is the neighbour of tile `j` across edge
`e`, the colors at edge `e` of tile `j` and at edge `e + 3 (mod 6)` of tile `k` agree under the
rotations of `T`.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance with a
  solution, and a well-formed instance with a solution passes the certificate of the rotations of
  the solution reduced modulo `6`, which has at most `7 |x|` bits on an encoding `x`.
* `verify`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` (`polyVerify`); `checkRaw_eq` relates
  it to `check`. The input may write a natural number in more than one way (the decoder reads a
  missing leading bit as `1`), so positions and colors are compared through their values: the
  multiplicity checks of `Cslib.Complexity.PolynomialEncoding.FrameCount` read them written
  canonically, and a coordinate `b = a + 1` is checked against the successor of `a`.
* `tantrixRotationPuzzle_mem_NP`: TANTRIX ROTATION PUZZLE belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TantrixRotationPuzzle

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan Cslib.Complexity.PolynomialEncoding.FrameMap
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode)

/-! ### The check on decoded instances -/

/-- The certificate: one rotation per tile, in the order of the tiles. -/
private abbrev Certificate := List ℕ

-- Tile `k` at `q` is the neighbour of tile `j` at `p` across edge `e`: `q = p + edgeDir e`, with
-- the negative offsets moved to the other side.
private def adj (e : ℕ) (p q : ℕ × ℕ) : Bool :=
  match e with
  | 0 => decide (q.1 = p.1 + 1) && decide (q.2 = p.2 + 1)
  | 1 => decide (q.1 = p.1 + 1) && decide (p.2 = q.2)
  | 2 => decide (p.1 = q.1) && decide (p.2 = q.2 + 1)
  | 3 => decide (p.1 = q.1 + 1) && decide (p.2 = q.2 + 1)
  | 4 => decide (p.1 = q.1 + 1) && decide (p.2 = q.2)
  | _ => decide (p.1 = q.1) && decide (q.2 = p.2 + 1)

private theorem adj_iff {e : ℕ} (he : e < 6) (p q : ℕ × ℕ) :
    adj e p q = true ↔
      ((q.1 : ℤ) = p.1 + (edgeDir e).1 ∧ (q.2 : ℤ) = p.2 + (edgeDir e).2) := by
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  interval_cases e <;> simp only [adj, edgeDir, Bool.and_eq_true, decide_eq_true_eq] <;> omega

-- Edge `e` of tile `tj` under rotation `rj` against tile `tk` under rotation `rk`; rotations are
-- read as at most `5`.
private def edgeOk (e : ℕ) (tj : (ℕ × ℕ) × List ℕ) (rj : ℕ) (tk : (ℕ × ℕ) × List ℕ) (rk : ℕ) :
    Bool :=
  !adj e tj.1 tk.1 ||
    decide (colorAt tj.2 (min rj 5) e = colorAt tk.2 (min rk 5) ((e + 3) % 6))

private def pairOk (tj : (ℕ × ℕ) × List ℕ) (rj : ℕ) (tk : (ℕ × ℕ) × List ℕ) (rk : ℕ) : Bool :=
  (List.range 6).all fun e => edgeOk e tj rj tk rk

private def rowOk (i : TantrixRotationPuzzleInstance) (T : Certificate)
    (tj : (ℕ × ℕ) × List ℕ) (rj : ℕ) : Bool :=
  decide (i.length = T.length) && (i.zip T).all fun q => pairOk tj rj q.1 q.2

private def tileOk (s : List ℕ) : Bool :=
  decide (s.length = 6) && s.all (fun c => decide (c < 4)) &&
    s.all (fun c => decide (2 ≤ s.count c)) && s.all (fun c => !decide (3 ≤ s.count c)) &&
    !decide (s.getD 0 0 = s.getD 3 0 ∧ s.getD 1 0 = s.getD 4 0 ∧ s.getD 2 0 = s.getD 5 0)

/-- The check of a certificate against a decoded instance. -/
private def check (i : TantrixRotationPuzzleInstance) (T : Certificate) : Bool :=
  decide (i.map Prod.fst).Nodup && i.all (fun t => tileOk t.2) &&
    (decide (i.length = T.length) && (i.zip T).all fun p => rowOk i T p.1 p.2)

private theorem tileOk_iff (s : List ℕ) : tileOk s = true ↔ IsTantrixTile s := by
  simp only [tileOk, IsTantrixTile, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · rintro ⟨⟨⟨⟨hl, h4⟩, h2⟩, h3⟩, hs⟩
    exact ⟨hl, fun c hc => ⟨h4 c hc, by have := h2 c hc; have := h3 c hc; omega⟩, hs⟩
  · rintro ⟨hl, hc, hs⟩
    exact ⟨⟨⟨⟨hl, fun c h => (hc c h).1⟩, fun c h => by rw [(hc c h).2]⟩,
      fun c h => by rw [(hc c h).2]; omega⟩, hs⟩

private theorem mem_zip_getElem {α β : Type} {l₁ : List α} {l₂ : List β} {p : α × β}
    (h : p ∈ l₁.zip l₂) :
    ∃ j, ∃ (h₁ : j < l₁.length) (h₂ : j < l₂.length), p = (l₁[j], l₂[j]) := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h
  have hj' : j < l₁.length ∧ j < l₂.length := by simpa using hj
  exact ⟨j, hj'.1, hj'.2, List.getElem_zip⟩

private theorem getElem_mem_zip {α β : Type} {l₁ : List α} {l₂ : List β} {j : ℕ}
    (h₁ : j < l₁.length) (h₂ : j < l₂.length) : (l₁[j], l₂[j]) ∈ l₁.zip l₂ := by
  have hj : j < (l₁.zip l₂).length := by simp [h₁, h₂]
  have h := List.getElem_mem hj
  rwa [List.getElem_zip] at h

/-- **Soundness.** A passing certificate gives a well-formed instance with a solution. -/
private theorem check_sound {i : TantrixRotationPuzzleInstance} {T : Certificate}
    (h : check i T = true) : WellFormed i ∧ TantrixRotationPuzzleFeasible i := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hnd, htile⟩, hlen, hrows⟩ := h
  refine ⟨⟨hnd, fun t ht => (tileOk_iff t.2).mp (htile t ht)⟩, fun j => min (T.getD j 0) 5, ?_⟩
  intro j hj k hk e he hx hy
  have hjT : j < T.length := hlen ▸ hj
  have hkT : k < T.length := hlen ▸ hk
  have hrow := hrows _ (getElem_mem_zip hj hjT)
  simp only [rowOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hrow
  have hpair := hrow.2 _ (getElem_mem_zip hk hkT)
  simp only [pairOk, List.all_eq_true, List.mem_range] at hpair
  have hedge := hpair e he
  simp only [edgeOk, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hedge
  rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hk] at hx hy ⊢
  simp only [List.getD_eq_getElem _ _ hjT, List.getD_eq_getElem _ _ hkT]
  rcases hedge with hadj | hcol
  · have ha := (adj_iff he _ _).mpr ⟨hx, hy⟩
    rw [hadj] at ha
    exact absurd ha (by decide)
  · exact hcol

/-- **Completeness.** A well-formed instance with a solution passes the certificate of the
rotations of the solution reduced modulo `6`. -/
private theorem check_complete {i : TantrixRotationPuzzleInstance} (hw : WellFormed i)
    (hf : TantrixRotationPuzzleFeasible i) :
    ∃ T : Certificate, T.length = i.length ∧ (∀ r ∈ T, r < 6) ∧ check i T = true := by
  obtain ⟨rot, hrot⟩ := hf
  refine ⟨(List.range i.length).map fun j => rot j % 6, by simp, ?_, ?_⟩
  · intro r hr
    simp only [List.mem_map, List.mem_range] at hr
    obtain ⟨j, -, rfl⟩ := hr
    exact Nat.mod_lt _ (by decide)
  · set T := (List.range i.length).map fun j => rot j % 6 with hT
    have hlen : i.length = T.length := by simp [T]
    have hTj : ∀ j (h : j < T.length), T[j] = rot j % 6 := by intro j h; simp [T]
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨hw.1, fun t ht => (tileOk_iff t.2).mpr (hw.2 t ht)⟩, hlen, ?_⟩
    intro p hp
    obtain ⟨j, hj, hjT, rfl⟩ := mem_zip_getElem hp
    simp only [rowOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨hlen, fun q hq => ?_⟩
    obtain ⟨k, hk, hkT, rfl⟩ := mem_zip_getElem hq
    simp only [pairOk, List.all_eq_true, List.mem_range]
    intro e he
    simp only [edgeOk, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    by_cases hadj : adj e i[j].1 i[k].1 = true
    · right
      obtain ⟨hx, hy⟩ := (adj_iff he _ _).mp hadj
      have hc := hrot j hj k hk e he (by rwa [List.getD_eq_getElem _ _ hj,
        List.getD_eq_getElem _ _ hk]) (by rwa [List.getD_eq_getElem _ _ hj,
        List.getD_eq_getElem _ _ hk])
      rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hk] at hc
      have h6 (r : ℕ) : min (r % 6) 5 = r % 6 := by omega
      rw [hTj, hTj, h6, h6]
      simpa only [colorAt, Nat.add_mod_mod] using hc
    · left
      simpa using hadj

/-! ### The check on raw bit strings -/

-- Equality of the values of two raw binary naturals.
private def natEq (a b : List Bool) : Bool := decide (decodeNat a = decodeNat b)

-- The successor of the value of a raw binary natural, written canonically.
private def succBits (a : List Bool) : List Bool :=
  Cslib.Complexity.ClosestBinarySucc.incBits (normalizeNat a)

-- The value of `b` is one more than that of `a`.
private def succEq (a b : List Bool) : Bool := natEq b (succBits a)

-- `adj` on the raw coordinates `(X, Y)` of `p` and `(X', Y')` of `q`.
private def adjRaw (e : ℕ) (X Y X' Y' : List Bool) : Bool :=
  match e with
  | 0 => succEq X X' && succEq Y Y'
  | 1 => succEq X X' && natEq Y Y'
  | 2 => natEq X X' && succEq Y' Y
  | 3 => succEq X' X && succEq Y' Y
  | 4 => succEq X' X && natEq Y Y'
  | _ => natEq X X' && succEq Y Y'

-- The raw color at edge `e` of a tile with raw colors `S` under the raw rotation `ρ`, read as at
-- most `5`.
private def colorRaw (S ρ : List Bool) (e : ℕ) : List Bool :=
  frameAt (encodeNat ((e + min (decodeNat ρ) 5) % 6)) S

-- `edgeOk` on the raw tiles `tj`, `tk` and the raw rotations `rj`, `rk`. A raw tile is
-- `delimit (delimit X ++ Y) ++ S`: its coordinates `X`, `Y` and its colors `S`.
private def edgeRaw (e : ℕ) (tj rj tk rk : List Bool) : Bool :=
  !adjRaw e (firstFrame (firstFrame tj)) (afterFrame (firstFrame tj))
      (firstFrame (firstFrame tk)) (afterFrame (firstFrame tk)) ||
    natEq (colorRaw (afterFrame tj) rj e) (colorRaw (afterFrame tk) rk ((e + 3) % 6))

-- `pairOk`, read on `delimit (delimit tj ++ rj) ++ delimit tk ++ rk`.
private def pairRaw (c tk rk : List Bool) : Bool :=
  (List.range 6).all fun e => edgeRaw e (firstFrame c) (afterFrame c) tk rk

-- `rowOk`, read on `delimit (delimit x ++ w) ++ delimit tj ++ rj`.
private def rowRaw (c tj rj : List Bool) : Bool :=
  all2 pairRaw (delimit tj ++ rj) (firstFrame c) (afterFrame c)

-- The raw colors `S` of a tile with every color written canonically.
private def normColors : List Bool → List Bool :=
  blocks [] (fun b => [true, b]) fun l => if l = some false then [true, true, false] else [false]

-- `tileOk` on the raw colors `S`.
private def tileRaw (S : List Bool) : Bool :=
  frameCountEq (encodeNat 6) S && allF (fun _ c => decide (decodeNat c < 4)) [] S &&
    FrameCount.countCheck true (normColors S) [true, true] &&
    FrameCount.countCheck false (normColors S) [true, true, true] &&
    !(natEq (frameAt (encodeNat 0) S) (frameAt (encodeNat 3) S) &&
      natEq (frameAt (encodeNat 1) S) (frameAt (encodeNat 4) S) &&
      natEq (frameAt (encodeNat 2) S) (frameAt (encodeNat 5) S))

-- One step of the scan that writes a raw position `delimit X ++ Y` canonically. In a state
-- `(false, d, l)` it reads the frame of `X` (`d`: a payload bit is due; `l`: the last one), and in
-- a state `(true, _, l)` it reads `Y` (`l`: its last bit).
private def pairStep :
    Bool × Bool × Option Bool → Bool → (Bool × Bool × Option Bool) × List Bool
  | (false, false, l), true => ((false, true, l), [])
  | (false, false, l), false =>
    ((true, false, none), if l = some false then [true, true, false] else [false])
  | (false, true, _), b => ((false, false, some b), [true, b])
  | (true, d, _), b => ((true, d, some b), [b])

private def pairFinish : Bool × Bool × Option Bool → List Bool
  | (true, _, l) => if l = some false then [true] else []
  | (false, _, _) => []

-- One step of the scan of a raw tile `delimit P ++ S`: it feeds the payload `P` of the first frame
-- to `pairStep` and ignores `S`. In a state `(true, _, _)` that frame is over; in a state
-- `(false, d, q)` it is not (`d`: a payload bit is due; `q`: the state of `pairStep`).
private def tileStep :
    Bool × Bool × (Bool × Bool × Option Bool) → Bool →
      (Bool × Bool × (Bool × Bool × Option Bool)) × List Bool
  | (true, d, q), _ => ((true, d, q), [])
  | (false, false, q), true => ((false, true, q), [])
  | (false, false, q), false => ((true, false, q), pairFinish q)
  | (false, true, q), b => ((false, false, (pairStep q b).1), (pairStep q b).2)

-- The frames of the canonical codes of the positions of the raw tiles of `x`.
private def posCodes : List Bool → List Bool :=
  frameMap tileStep (fun _ => []) (false, false, (false, false, none))

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  FrameCount.countCheck false (posCodes x) [true, true] &&
    allF (fun _ t => tileRaw (afterFrame t)) [] x && all2 rowRaw (delimit x ++ w) x w

/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := TantrixRotationPuzzleInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

private theorem decodeNat_of_decode {p : List Bool} {n : ℕ} (h : bitDecode (α := ℕ) p = some n) :
    decodeNat p = n :=
  Option.some.inj h

-- A decoded list is the sequence of the frames of raw payloads, each decoding to its element.
private theorem list_parts {α : Type} [BitstringEncoding α] {x : List Bool} {as : List α}
    (h : bitDecode (α := List α) x = some as) :
    ∃ ps : List (List Bool), x = (ps.map delimit).flatten ∧
      List.Forall₂ (fun p a => bitDecode (α := α) p = some a) ps as := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at h
  obtain ⟨ps, hps, hm⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨ps, blocks_decode_sound hps, List.mapM_eq_some_iff_forall₂.mp hm⟩

private theorem decodeNat_frameAt {S : List Bool} {s : List ℕ} (h : bitDecode S = some s)
    (j : List Bool) : decodeNat (frameAt j S) = s.getD (decodeNat j) 0 := by
  rw [decode_list_nat] at h
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp h
  simp only [frameAt, hb]
  rw [← (decodeNat_eq_zero_iff []).mpr rfl, List.getD_map]

private theorem decodeNat_succBits (a : List Bool) : decodeNat (succBits a) = decodeNat a + 1 := by
  rw [succBits, normalizeNat_eq_encode_decode,
    Cslib.Complexity.ClosestBinarySucc.incBits_encodeNat, decode_encodeNat]

private theorem delimit_normalizeNat (X : List Bool) :
    delimit (normalizeNat X) = X.flatMap (fun b => [true, b]) ++
      if X.getLast? = some false then [true, true, false] else [false] := by
  unfold normalizeNat
  split_ifs
  · rw [delimit_append]
    rfl
  · have h := delimit_append X []
    rw [List.append_nil] at h
    rw [h]
    rfl

private theorem getLast?_cons_or (b : Bool) (Y : List Bool) (l : Option Bool) :
    (b :: Y).getLast?.or l = Y.getLast?.or (some b) := by
  cases Y <;> simp [List.getLast?_cons]

private theorem scan_pairStep_snd (Y : List Bool) (d : Bool) (l : Option Bool) :
    scan pairStep pairFinish (true, d, l) Y =
      Y ++ if Y.getLast?.or l = some false then [true] else [] := by
  induction Y generalizing l with
  | nil => by_cases hl : l = some false <;> simp [scan, pairFinish, hl]
  | cons b Y ih => simp [scan, pairStep, ih, getLast?_cons_or]

private theorem scan_pairStep_fst (X R : List Bool) (l : Option Bool) :
    scan pairStep pairFinish (false, false, l) (delimit X ++ R) =
      X.flatMap (fun b => [true, b]) ++
        (if X.getLast?.or l = some false then [true, true, false] else [false]) ++
          scan pairStep pairFinish (true, false, none) R := by
  induction X generalizing l with
  | nil => by_cases hl : l = some false <;> simp [delimit, scan, pairStep, hl]
  | cons b X ih => simp [delimit, scan, pairStep, ih, getLast?_cons_or]

-- The scan writes a raw position canonically.
private theorem scan_pairStep (X Y : List Bool) :
    scan pairStep pairFinish (false, false, none) (delimit X ++ Y) =
      delimit (normalizeNat X) ++ normalizeNat Y := by
  rw [scan_pairStep_fst, scan_pairStep_snd, delimit_normalizeNat]
  simp only [Option.or_none, List.append_assoc]
  unfold normalizeNat
  split_ifs <;> simp

private theorem scan_tileStep_done (d : Bool) (q : Bool × Bool × Option Bool) (R : List Bool) :
    scan tileStep (fun _ => []) (true, d, q) R = [] := by
  induction R with
  | nil => rfl
  | cons b R ih => simpa [scan, tileStep] using ih

private theorem scan_tileStep (P R : List Bool) (q : Bool × Bool × Option Bool) :
    scan tileStep (fun _ => []) (false, false, q) (delimit P ++ R) =
      scan pairStep pairFinish q P := by
  induction P generalizing q with
  | nil => simp [delimit, scan, tileStep, scan_tileStep_done]
  | cons b P ih => simp [delimit, scan, tileStep, ih]

private theorem posCodes_eq {x : List Bool} {i : TantrixRotationPuzzleInstance}
    (hx : bitDecode x = some i) :
    posCodes x = (((i.map Prod.fst).map bitEncode).map delimit).flatten := by
  obtain ⟨ps, rfl, hps⟩ := list_parts hx
  rw [posCodes, frameMap_frames]
  clear hx
  induction hps with
  | nil => rfl
  | @cons p t ps ts hp _ ih =>
    obtain ⟨⟨a, b⟩, s⟩ := t
    obtain ⟨P, S, rfl, hP, -⟩ := decoded_pair_parts hp
    obtain ⟨X, Y, rfl, hX, hY⟩ := decoded_pair_parts hP
    simp only [List.map_cons, List.flatten_cons, ih, scan_tileStep, scan_pairStep,
      normalizeNat_eq_encode_decode, decodeNat_of_decode hX, decodeNat_of_decode hY]
    rfl

private theorem countCheck_pos (i : TantrixRotationPuzzleInstance) :
    FrameCount.countCheck false (((i.map Prod.fst).map bitEncode).map delimit).flatten
        [true, true] = decide (i.map Prod.fst).Nodup := by
  have hinj : Function.Injective (bitEncode (α := ℕ × ℕ)) := fun a b h =>
    Option.some.inj (by rw [← bitDecode_bitEncode a, h, bitDecode_bitEncode])
  generalize i.map Prod.fst = l
  rw [FrameCount.countCheck, undelimitBlocks_flatten_delimit]
  simp only [List.all_map, Function.comp_def, List.count_map_of_injective _ _ hinj]
  rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff, List.nodup_iff_count_le_one]
  constructor
  · intro h a
    by_cases ha : a ∈ l
    · have := h a ha
      simp at this
      omega
    · rw [List.count_eq_zero_of_not_mem ha]
      omega
  · intro h a _
    have := h a
    simp
    omega

private theorem normColors_frames (cs : List (List Bool)) :
    normColors (cs.map delimit).flatten = ((cs.map normalizeNat).map delimit).flatten := by
  induction cs with
  | nil => simp [normColors]
  | cons c cs ih =>
    simp only [List.map_cons, List.flatten_cons]
    rw [normColors, blocks_frame, ← normColors, ih, delimit_normalizeNat]
    simp

private theorem tileRaw_eq {S : List Bool} {s : List ℕ} (h : bitDecode S = some s) :
    tileRaw S = tileOk s := by
  have hn : normColors S = ((s.map encodeNat).map delimit).flatten := by
    obtain ⟨cs, rfl, hcs⟩ := list_parts h
    rw [normColors_frames]
    congr 2
    clear h
    induction hcs with
    | nil => rfl
    | cons hc _ ih => simp [normalizeNat_eq_encode_decode, decodeNat_of_decode hc, ih]
  have hinj : Function.Injective encodeNat := Function.LeftInverse.injective decode_encodeNat
  have hlt : allF (fun _ c => decide (decodeNat c < 4)) [] S = s.all fun c => decide (c < 4) :=
    allF_decode h fun c v hc => by rw [decodeNat_of_decode hc]
  simp only [tileRaw, tileOk, frameCountEq_decode h, hlt, hn, FrameCount.countCheck,
    undelimitBlocks_flatten_delimit, natEq, decodeNat_frameAt h, decode_encodeNat, List.all_map,
    Function.comp_def, List.count_map_of_injective _ _ hinj, List.length_cons, List.length_nil,
    Bool.decide_and]
  simp [Bool.or_assoc]

private theorem edgeRaw_eq (e : ℕ) {tjb rjb tkb rkb : List Bool} {tj tk : (ℕ × ℕ) × List ℕ}
    {rj rk : ℕ} (htj : bitDecode tjb = some tj) (hrj : bitDecode rjb = some rj)
    (htk : bitDecode tkb = some tk) (hrk : bitDecode rkb = some rk) :
    edgeRaw e tjb rjb tkb rkb = edgeOk e tj rj tk rk := by
  obtain ⟨⟨a, b⟩, s⟩ := tj
  obtain ⟨⟨c, d⟩, s'⟩ := tk
  obtain ⟨hP, hS⟩ := decode_pair_fields htj
  obtain ⟨hX, hY⟩ := decode_pair_fields hP
  obtain ⟨hP', hS'⟩ := decode_pair_fields htk
  obtain ⟨hX', hY'⟩ := decode_pair_fields hP'
  have hadj : adjRaw e (firstFrame (firstFrame tjb)) (afterFrame (firstFrame tjb))
      (firstFrame (firstFrame tkb)) (afterFrame (firstFrame tkb)) = adj e (a, b) (c, d) := by
    rcases e with _ | _ | _ | _ | _ | _ | e <;>
      simp only [adjRaw, adj, succEq, natEq, decodeNat_succBits, decodeNat_of_decode hX,
        decodeNat_of_decode hY, decodeNat_of_decode hX', decodeNat_of_decode hY']
  simp only [edgeRaw, edgeOk, hadj, natEq, colorRaw, decodeNat_frameAt hS, decodeNat_frameAt hS',
    decode_encodeNat, decodeNat_of_decode hrj, decodeNat_of_decode hrk, colorAt]
  rfl

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : TantrixRotationPuzzleInstance}
    {T : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some T) :
    checkRaw x w = check i T := by
  have htiles : allF (fun _ t => tileRaw (afterFrame t)) [] x = i.all fun t => tileOk t.2 :=
    allF_decode hx fun b t hb => by
      obtain ⟨p, s⟩ := t
      exact tileRaw_eq (decode_pair_fields hb).2
  have hrows : all2 rowRaw (delimit x ++ w) x w =
      (decide (i.length = T.length) && (i.zip T).all fun p => rowOk i T p.1 p.2) := by
    refine all2_decode hx hw fun tjb rjb tj rj htj hrj => ?_
    simp only [rowRaw, firstFrame_delimit, afterFrame_delimit, rowOk]
    refine all2_decode hx hw fun tkb rkb tk rk htk hrk => ?_
    simp only [pairRaw, firstFrame_delimit, afterFrame_delimit, pairOk]
    congr 1
    funext e
    exact edgeRaw_eq e htj hrj htk hrk
  simp only [checkRaw, check, posCodes_eq hx, countCheck_pos, htiles, hrows]

private theorem verify_of_decode {x w : List Bool} {i : TantrixRotationPuzzleInstance}
    {T : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some T) :
    verify (x, w) = check i T := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

/-! ### The verifier is polynomial-time -/

private def incStep : Bool → Bool → Bool × List Bool
  | true, true => (true, [false])
  | true, false => (false, [true])
  | false, b => (false, [b])

private def incFinish : Bool → List Bool
  | true => [true]
  | false => []

private theorem scan_incStep_false (c : List Bool) : scan incStep incFinish false c = c := by
  induction c with
  | nil => rfl
  | cons b c ih => simp [scan, incStep, ih]

private theorem scan_incStep (c : List Bool) :
    scan incStep incFinish true c = Cslib.Complexity.ClosestBinarySucc.incBits c := by
  induction c with
  | nil => rfl
  | cons b c ih =>
    cases b <;> simp [scan, incStep, Cslib.Complexity.ClosestBinarySucc.incBits, ih,
      scan_incStep_false]

private theorem polySuccBits : IsPolyTime succBits := by
  have h := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat.comp
    (polyScan incStep incFinish true)
  convert h using 1
  funext a
  simp [succBits, scan_incStep]

private theorem polySuccEq {a b : List Bool → List Bool} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => succEq (a s) (b s) :=
  polyNatEq hb (ha.comp polySuccBits)

private theorem polyAdjRaw (e : ℕ) {X Y X' Y' : List Bool → List Bool} (hX : IsPolyTime X)
    (hY : IsPolyTime Y) (hX' : IsPolyTime X') (hY' : IsPolyTime Y') :
    IsPolyTime fun s => adjRaw e (X s) (Y s) (X' s) (Y' s) := by
  rcases e with _ | _ | _ | _ | _ | _ | e
  · exact combine Bool.and (polySuccEq hX hX') (polySuccEq hY hY')
  · exact combine Bool.and (polySuccEq hX hX') (polyNatEq hY hY')
  · exact combine Bool.and (polyNatEq hX hX') (polySuccEq hY' hY)
  · exact combine Bool.and (polySuccEq hX' hX) (polySuccEq hY' hY)
  · exact combine Bool.and (polySuccEq hX' hX) (polyNatEq hY hY')
  · exact combine Bool.and (polyNatEq hX hX') (polySuccEq hY hY')
  · exact combine Bool.and (polyNatEq hX hX') (polySuccEq hY hY')

-- A table of finitely many raw outputs, indexed by the value of a raw natural read as at most `m`.
private theorem polyMinLookup (g : ℕ → List Bool) {R : List Bool → List Bool}
    (hR : IsPolyTime R) : ∀ m, IsPolyTime fun s => g (min (decodeNat (R s)) m)
  | 0 => by simpa using polyConst (g 0)
  | m + 1 => by
    have h := polyIte (polyNatLt hR (polyConst (encodeNat (m + 1)))) (polyMinLookup g hR m)
      (polyConst (g (m + 1)))
    convert h using 2 with s
    simp only [decode_encodeNat, decide_eq_true_eq]
    split_ifs with hlt
    · rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]
    · rw [Nat.min_eq_right (by omega)]

private theorem polyColorRaw (e : ℕ) {S R : List Bool → List Bool} (hS : IsPolyTime S)
    (hR : IsPolyTime R) : IsPolyTime fun s => colorRaw (S s) (R s) e :=
  polyFrameAt (polyMinLookup (fun r => encodeNat ((e + r) % 6)) hR 5) hS

private theorem polyEdgeRaw (e : ℕ) {tj rj tk rk : List Bool → List Bool} (htj : IsPolyTime tj)
    (hrj : IsPolyTime rj) (htk : IsPolyTime tk) (hrk : IsPolyTime rk) :
    IsPolyTime fun s => edgeRaw e (tj s) (rj s) (tk s) (rk s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  exact combine Bool.or (polyNotB (polyAdjRaw e ((htj.comp hF).comp hF) ((htj.comp hF).comp hA)
    ((htk.comp hF).comp hF) ((htk.comp hF).comp hA)))
    (polyNatEq (polyColorRaw e (htj.comp hA) hrj) (polyColorRaw _ (htk.comp hA) hrk))

-- A conjunction of finitely many polynomial-time tests is polynomial-time.
private theorem polyAllRange {f : ℕ → List Bool → Bool} (hf : ∀ e, IsPolyTime (f e)) :
    ∀ n, IsPolyTime fun s => (List.range n).all fun e => f e s
  | 0 => by simpa using polyHead (polyConst [true])
  | n + 1 => by
    have h := combine Bool.and (polyAllRange hf n) (hf n)
    convert h using 2 with s
    simp [List.range_succ, List.all_append]

private theorem polyTileRaw {S : List Bool → List Bool} (hS : IsPolyTime S) :
    IsPolyTime fun s => tileRaw (S s) := by
  have hN : IsPolyTime fun s => normColors (S s) := hS.comp (polyBlocks _ _ _)
  have hc (dir : Bool) (u : List Bool) :
      IsPolyTime fun s => FrameCount.countCheck dir (normColors (S s)) u :=
    (polyPair hN (polyConst u)).comp (FrameCount.isPolyTime_countCheck dir)
  have hat (k : ℕ) : IsPolyTime fun s => frameAt (encodeNat k) (S s) :=
    polyFrameAt (polyConst _) hS
  have hlt : IsPolyTime fun s => decide (decodeNat (afterFrame s) < 4) := by
    simpa using polyNatLt polyAfterFrame (polyConst (encodeNat 4))
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (polyFrameCountEq (polyConst _) hS) (polyAllF hlt (polyConst []) hS)) (hc true _))
      (hc false _))
    (polyNotB (combine Bool.and (combine Bool.and (polyNatEq (hat 0) (hat 3))
      (polyNatEq (hat 1) (hat 4))) (polyNatEq (hat 2) (hat 5))))

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hpos : IsPolyTime fun s => FrameCount.countCheck false (posCodes (X s)) [true, true] :=
    (polyPair (hX.comp (polyFrameMap _ _ _)) (polyConst _)).comp
      (FrameCount.isPolyTime_countCheck false)
  have htiles : IsPolyTime fun s => allF (fun _ t => tileRaw (afterFrame t)) [] (X s) :=
    polyAllF (polyTileRaw (hA.comp hA)) (polyConst []) hX
  have hpair : IsPolyTime fun s =>
      pairRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyAllRange (fun e => polyEdgeRaw e (hF.comp hF) (hF.comp hA) (hA.comp hF) (hA.comp hA)) 6
  have hrow : IsPolyTime fun s =>
      rowRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyAll2 hpair (polyPack (hA.comp hF) (hA.comp hA)) (hF.comp hF) (hF.comp hA)
  exact combine Bool.and (combine Bool.and hpos htiles) (polyAll2 hrow (polyPack hX hW) hX hW)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable TantrixRotationPuzzleInstance :=
    polyDecodable_list (polyDecodable_prod (polyDecodable_prod polyDecodable_nat
      polyDecodable_nat) (polyDecodable_list polyDecodable_nat))
  have hcert : PolyDecodable Certificate := polyDecodable_list polyDecodable_nat
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

/-! ### Membership -/

/-- **TANTRIX ROTATION PUZZLE belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem tantrixRotationPuzzle_mem_NP :
    tantrixRotationPuzzleDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 7 * Polynomial.X, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := TantrixRotationPuzzleInstance) x with
  | none => simp [tantrixRotationPuzzleDec, hx, verify]
  | some i =>
    simp only [tantrixRotationPuzzleDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨T, hTl, hT6, hc⟩ := check_complete hw hf
      refine ⟨bitEncode T, ?_, by rw [verify_of_decode hx (bitDecode_bitEncode T)]; exact hc⟩
      have h₁ := list_nat_encode_length_le T 3 fun a ha =>
        Nat.size_le.mpr (lt_of_lt_of_le (hT6 a ha) (by decide))
      have h₂ := decoded_list_length_le hx
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      rw [hTl] at h₁
      omega
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some T =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.TantrixRotationPuzzle
