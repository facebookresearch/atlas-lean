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
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Logic.Equiv.Basic
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Perm.Subperm
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-!
# NP membership for the shortest sliding-puzzle problem

`MetaMathlibExt.Complexity.NPComplete.NPuzzleShortestSolution.nPuzzleShortestSolution_mem_NP`
uses a certificate that records the hole, the neighboring tile and the resulting board for each
slide. The verifier checks each move and both endpoints. To bound certificate length for a binary
move budget, the proof decomposes an even permutation fixing a corner into three-cycles. Tracking
the hole and three marked cells bounds the walk needed to realize each cycle.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.NPuzzleShortestSolution

/-- An instance: the board side `n`, two lists of rows of naturals, read as the start
configuration `s` and the target configuration `t` (row by row, `0` for the hole), and the
move bound `k`. The configurations are raw: they need not have `n` rows of length `n` or list
each label `0, …, n² − 1` exactly once, so a raw board may have no hole or several; `n ≥ 1`,
the shapes and the labels belong to `WellFormed`. -/
abbrev NPuzzleShortestSolutionInstance := ℕ × List (List ℕ) × List (List ℕ) × ℕ

/-- Well-formedness: `n ≥ 1`, both configurations have `n` rows of length `n`, and each lists
every label `0, …, n² − 1` exactly once. -/
def WellFormed (i : NPuzzleShortestSolutionInstance) : Prop :=
  1 ≤ i.1 ∧ i.2.1.length = i.1 ∧ (∀ row ∈ i.2.1, row.length = i.1) ∧
    i.2.1.flatten.Perm (List.range (i.1 * i.1)) ∧ i.2.2.1.length = i.1 ∧
    (∀ row ∈ i.2.2.1, row.length = i.1) ∧ i.2.2.1.flatten.Perm (List.range (i.1 * i.1))

/-- The configuration given row by row, as a labelling of the cells `Fin n × Fin n`. -/
def config (n : ℕ) (rows : List (List ℕ)) : Fin n × Fin n → ℕ :=
  fun x => (rows.getD x.1 []).getD x.2 0

/-- One move takes the labelling `a` to `b`: some cell `x` with `a x = 0` and a cell `y` that
shares a side with `x` exchange their labels. The move requires neither a unique zero cell nor a
nonzero label at `y`, so any zero cell may move; boards with `n < 2` have no two side-adjacent
cells and so no move. On configurations with one hole, a move slides a square into the
hole. -/
def Move (n : ℕ) (a b : Fin n × Fin n → ℕ) : Prop :=
  ∃ x y : Fin n × Fin n, (SimpleGraph.pathGraph n □ SimpleGraph.pathGraph n).Adj x y ∧
    a x = 0 ∧ b = a ∘ Equiv.swap x y

/-- Some sequence of at most `k` moves converts `s` into `t`. -/
def NPuzzleShortestSolutionFeasible (i : NPuzzleShortestSolutionInstance) : Prop :=
  ∃ m ≤ i.2.2.2, ∃ f : ℕ → Fin i.1 × Fin i.1 → ℕ,
    f 0 = config i.1 i.2.1 ∧ f m = config i.1 i.2.2.1 ∧ ∀ j < m, Move i.1 (f j) (f (j + 1))

open Classical in
/-- (n²−1)-PUZZLE SHORTEST SOLUTION as a decision problem over bitstrings. -/
noncomputable def nPuzzleShortestSolutionDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := NPuzzleShortestSolutionInstance) x with
  | some i => decide (WellFormed i ∧ NPuzzleShortestSolutionFeasible i)
  | none => false

open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyFromRaw)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.FramedCNF (normalizeNat)

private theorem decoded_empty {s : Bits} {α : Type} [BitstringEncoding α]
    (h : bitDecode (α := List α) s = some []) : s = [] := by
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  have hl := length_eq_of_mapM_eq_some bitDecode hm
  have he : bs = [] := List.length_eq_zero_iff.mp (by simpa using hl.symm)
  rw [blocks_decode_sound hb, he]
  rfl

private theorem decoded_cons {s : Bits} {α : Type} [BitstringEncoding α] {a : α} {as : List α}
    (h : bitDecode s = some (a :: as)) :
    ∃ p r, s = delimit p ++ r ∧ bitDecode p = some a ∧ bitDecode r = some as := by
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  cases bs with
  | nil => simp at hm
  | cons p ps =>
    let r := (ps.map delimit).flatten
    have hs : s = delimit p ++ r := blocks_decode_sound hb
    rw [hs, decode_list_delimit] at h
    obtain ⟨b, hb, hm⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨bs, ht, he⟩ := Option.map_eq_some_iff.mp hm
    obtain ⟨rfl, rfl⟩ := List.cons.inj he
    exact ⟨p, r, hs, hb, ht⟩

private theorem decode_concat {α : Type} [BitstringEncoding α]
    {p q : Bits} {a b : List α} (hp : bitDecode p = some a) (hq : bitDecode q = some b) :
    bitDecode (p ++ q) = some (a ++ b) := by
  induction a generalizing p with
  | nil => simpa [decoded_empty hp] using hq
  | cons x xs ih =>
    obtain ⟨r, t, rfl, hr, ht⟩ := decoded_cons hp
    simp [List.append_assoc, decode_list_delimit, hr, ih ht]

/-- Removing the row frames concatenates the encodings of the rows. -/
private theorem decode_flat {b : Bits} {rows : List (List ℕ)} (h : bitDecode b = some rows) :
    bitDecode (unframeBits b) = some rows.flatten := by
  induction rows generalizing b with
  | nil =>
    rw [decoded_empty h, unframeBits, blocks_nil]
    rfl
  | cons row rows ih =>
    obtain ⟨p, r, rfl, hp, hr⟩ := decoded_cons h
    have hid : p.flatMap (fun b => [b]) = p := by
      induction p <;> simp_all
    unfold unframeBits
    rw [blocks_frame]
    simpa only [unframeBits, List.nil_append, List.append_nil, hid, List.flatten_cons] using
      decode_concat hp (ih hr)

/-- Normalize each binary label before testing for duplicate labels. -/
private def normalizeLabels :=
  FrameMap.frameMap (fun (_ b : Bool) => (b, [b])) (fun last => if last then [] else [true]) true

private theorem normalizeLabels_decode {s : Bits} {xs : List ℕ}
    (h : bitDecode s = some xs) : normalizeLabels s = bitEncode xs := by
  rw [decode_list_nat] at h
  obtain ⟨ps, hp, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [blocks_decode_sound hp, normalizeLabels, FrameMap.frameMap_frames, encode_decoded_nat_blocks]
  let step (_ b : Bool) := (b, [b])
  let finish (b : Bool) := if b then [] else [true]
  have nonempty (b : Bool) (p : Bits) (last : Bool) :
      scan step finish last (b :: p) = normalizeNat (b :: p) := by
    induction p generalizing b last with
    | nil => cases b <;> rfl
    | cons c rest ih =>
      change b :: scan step finish b (c :: rest) = _
      rw [ih]
      unfold normalizeNat
      rw [List.getLast?_cons_cons]
      split <;> rfl
  apply congrArg List.flatten
  apply List.map_congr_left
  intro p _
  apply congrArg delimit
  cases p with
  | nil => rfl
  | cons b p => exact nonempty b p true

private theorem distinctLabels_iff {s : Bits} {xs : List ℕ}
    (h : bitDecode s = some xs) :
    FrameCount.countCheck false (normalizeLabels s) [true, true] = true ↔ xs.Nodup := by
  rw [normalizeLabels_decode h]
  change FrameCount.countCheck false ((xs.map bitEncode).map delimit).flatten [true, true] =
    true ↔ xs.Nodup
  rw [FrameCount.countCheck, undelimitBlocks_flatten_delimit]
  have hinj : Function.Injective (bitEncode : ℕ → Bits) :=
    (BitstringEncoding.toEncoding (α := ℕ)).encode_injective
  rw [← List.nodup_map_iff hinj]
  simp only [List.all_eq_true, beq_iff_eq, List.length_cons, List.length_nil,
    decide_eq_false_iff_not, List.nodup_iff_count_le_one]
  constructor
  · intro hc a
    by_cases ha : a ∈ xs.map bitEncode
    · have := hc a ha
      omega
    · rw [List.count_eq_zero_of_not_mem ha]
      omega
  · intro hc a _
    have := hc a
    omega

/-- Shape and a duplicate-free list of labels in range certify a board. -/
private def boardOK (side board : Bits) : Bool :=
  let flat := unframeBits board
  frameCountEq side board &&
    allF frameCountEq side board &&
    allF (fun limit item => decide (decodeNat item < decodeNat limit))
      (encodeNat (decodeNat side * decodeNat side)) flat &&
    FrameCount.countCheck false (normalizeLabels flat) [true, true]

private theorem boardOK_iff {side board : Bits} {rows : List (List ℕ)}
    (h : bitDecode board = some rows) :
    boardOK side board = true ↔
      rows.length = decodeNat side ∧ (∀ row ∈ rows, row.length = decodeNat side) ∧
        rows.flatten.Perm (List.range (decodeNat side * decodeNat side)) := by
  have hf := decode_flat h
  have hrows : allF frameCountEq side board = rows.all
      (fun row => decide (row.length = decodeNat side)) :=
    allF_decode h fun _ _ hr => frameCountEq_decode hr _
  have hlabels : allF (fun limit item => decide (decodeNat item < decodeNat limit))
      (encodeNat (decodeNat side * decodeNat side)) (unframeBits board) =
      rows.flatten.all (fun a => decide (a < decodeNat side * decodeNat side)) := by
    apply allF_decode hf
    intro p a hp
    have : decodeNat p = a := Option.some.inj hp
    simp [this, decode_encodeNat]
  simp only [boardOK, Bool.and_eq_true, frameCountEq_decode h, hrows, hlabels,
    distinctLabels_iff hf, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨⟨⟨hlen, hrow⟩, hbound⟩, hnd⟩
    refine ⟨hlen, hrow, ?_⟩
    have hs : List.Subperm rows.flatten (List.range (decodeNat side * decodeNat side)) :=
      List.subperm_of_subset hnd (fun a ha => List.mem_range.mpr (hbound a ha))
    have hflat : rows.flatten.length = rows.length * decodeNat side := by
      clear hlen hbound hnd hs h hrows hlabels hf
      induction rows with
      | nil => simp
      | cons row rs ih =>
        simp only [List.mem_cons, forall_eq_or_imp] at hrow
        simp [hrow.1, ih hrow.2, Nat.add_mul, Nat.add_comm]
    exact hs.perm_of_length_le (by simp [hflat, hlen])
  · rintro ⟨hlen, hrow, hp⟩
    exact ⟨⟨⟨hlen, hrow⟩, fun a ha => List.mem_range.mp (hp.mem_iff.mp ha)⟩,
      hp.nodup_iff.mpr List.nodup_range⟩

private theorem polyBoardOK {side board : Bits → Bits} (hs : IsPolyTime side)
    (hb : IsPolyTime board) : IsPolyTime (fun s => boardOK (side s) (board s)) := by
  have hf : IsPolyTime (unframeBits ∘ board) := hb.comp (polyBlocks _ _ _)
  have hr : IsPolyTime (fun s => frameCountEq (firstFrame s) (afterFrame s)) :=
    polyFrameCountEq polyFirstFrame polyAfterFrame
  have hl : IsPolyTime (fun s => decide (decodeNat (afterFrame s) < decodeNat (firstFrame s))) :=
    polyNatLt polyAfterFrame polyFirstFrame
  have hn : IsPolyTime normalizeLabels := FrameMap.polyFrameMap _ _ _
  have hd := (polyPair (hf.comp hn) (polyConst [true, true])).comp
    (FrameCount.isPolyTime_countCheck false)
  exact combine Bool.and
    (combine Bool.and (combine Bool.and (polyFrameCountEq hs hb) (polyAllF hr hs hb))
      (polyAllF hl (polyEncodeMul hs hs) hf)) hd

/-- The row-major index of a board cell. -/
private abbrev cellIndex {n : ℕ} : Fin n × Fin n ≃ Fin (n * n) := finProdFinEquiv

/-- Read a flattened board in row-major order. -/
private def flatConfig (n : ℕ) (a : List ℕ) : Fin n × Fin n → ℕ :=
  fun x => a.getD (cellIndex x).val 0

private theorem flatConfig_eq_config {n : ℕ} {rows : List (List ℕ)}
    (hlen : rows.length = n) (hrow : ∀ row ∈ rows, row.length = n) :
    rows.flatten.length = n * n ∧ flatConfig n rows.flatten = config n rows := by
  have hrows : rows = List.ofFn (fun i : Fin n =>
      List.ofFn (fun j : Fin n => config n rows (i, j))) := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi hj
      have hi' : i < n := hlen ▸ hi
      have hl := hrow rows[i] (List.getElem_mem hi)
      simp only [List.getElem_ofFn]
      apply List.ext_getElem
      · simp [hl]
      · intro j hj₁ hj₂
        simp only [List.getElem_ofFn, config, List.getD_eq_getElem _ _ hi,
          List.getD_eq_getElem _ _ hj₁]
  have he : rows.flatten = List.ofFn (fun k => config n rows (cellIndex.symm k)) := by
    rw [List.ofFn_mul (m := n) (n := n)]
    conv_lhs => rw [hrows]
    apply congrArg List.flatten
    apply congrArg List.ofFn
    funext i
    apply congrArg List.ofFn
    funext j
    apply congrArg (config n rows)
    apply cellIndex.injective
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    change j.val + n * i.val = i.val * n + j.val
    ac_rfl
  constructor
  · simp [he]
  · funext x
    have hx : (cellIndex x).val < rows.flatten.length := by
      rw [he, List.length_ofFn]
      exact (cellIndex x).isLt
    unfold flatConfig
    rw [List.getD_eq_getElem _ _ hx]
    simp only [he, List.getElem_ofFn]
    exact congrArg (config n rows) (cellIndex.symm_apply_apply x)

private abbrev Record := ((ℕ × ℕ) × (ℕ × ℕ)) × List ℕ

/-- A step along one axis changes the coordinate by exactly one. -/
private def consecutive (u v : ℕ) : Bool := decide (u + 1 = v) || decide (v + 1 = u)

private def adjacent (x y : Bits) : Bool :=
  let row := decodeNat ∘ firstFrame
  let col := decodeNat ∘ afterFrame
  (decide (row x = row y) && consecutive (col x) (col y)) ||
    (decide (col x = col y) && consecutive (row x) (row y))

private theorem polyAdjacent {x y : Bits → Bits} (hx : IsPolyTime x) (hy : IsPolyTime y) :
    IsPolyTime fun s => adjacent (x s) (y s) := by
  have succEq {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
      IsPolyTime fun s => decide (decodeNat (a s) + 1 = decodeNat (b s)) := by
    simpa only [decode_encodeNat, show decodeNat [true] = 1 by decide] using
      polyNatEq (polyEncodeAdd ha (polyConst [true])) hb
  have axis {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
      IsPolyTime fun s => consecutive (decodeNat (a s)) (decodeNat (b s)) :=
    combine Bool.or (succEq ha hb) (succEq hb ha)
  have xr := hx.comp polyFirstFrame
  have yr := hy.comp polyFirstFrame
  have xc := hx.comp polyAfterFrame
  have yc := hy.comp polyAfterFrame
  exact combine Bool.or (combine Bool.and (polyNatEq xr yr) (axis xc yc))
    (combine Bool.and (polyNatEq xc yc) (axis xr yr))

/-- Check both coordinates against the side length. -/
private def inBoard (n x : Bits) : Bool :=
  decide (decodeNat (firstFrame x) < decodeNat n) &&
    decide (decodeNat (afterFrame x) < decodeNat n)

private theorem polyInBoard {n x : Bits → Bits} (hn : IsPolyTime n) (hx : IsPolyTime x) :
    IsPolyTime fun s => inBoard (n s) (x s) :=
  combine Bool.and (polyNatLt (hx.comp polyFirstFrame) hn) (polyNatLt (hx.comp polyAfterFrame) hn)

/-- Compute the position of an encoded cell within a flattened board. -/
private def rawIndex (n x : Bits) : Bits :=
  encodeNat (decodeNat (afterFrame x) + decodeNat n * decodeNat (firstFrame x))

private theorem polyRawIndex {n x : Bits → Bits} (hn : IsPolyTime n) (hx : IsPolyTime x) :
    IsPolyTime fun s => rawIndex (n s) (x s) := by
  have hm := polyEncodeMul hn (hx.comp polyFirstFrame)
  simpa only [rawIndex, decode_encodeNat, Function.comp_apply] using
    polyEncodeAdd (hx.comp polyAfterFrame) hm

private def sameBoard (a b : Bits) : Bool :=
  all2 (fun _ x y => decide (decodeNat x = decodeNat y)) [] a b

private theorem polySameBoard {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => sameBoard (a s) (b s) :=
  polyAll2 (polyNatEq (polyAfterFrame.comp polyFirstFrame) (polyAfterFrame.comp polyAfterFrame))
    (polyConst []) ha hb

private theorem all2_map_iff {c p q : Bits} {xs ys : List ℕ}
    {test : Bits → Bits → Bits → Bool} {f : ℕ → ℕ}
    (hp : bitDecode p = some xs) (hq : bitDecode q = some ys)
    (ht : ∀ x y a b, bitDecode x = some a → bitDecode y = some b →
      test c x y = decide (f a = b)) :
    all2 test c p q = true ↔ ys = xs.map f := by
  rw [all2_decode hp hq ht]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  have he : List.Forall₂ (fun a b => f a = b) xs ys ↔ ys = xs.map f := by
    rw [← List.forall₂_map_left_iff (R := Eq), List.forall₂_eq_eq_eq, eq_comm]
  rw [← he]
  constructor
  · rintro ⟨hlen, h⟩
    exact List.forall₂_iff_zip.mpr ⟨hlen, fun hm => h _ hm⟩
  · intro h
    exact ⟨h.length_eq, fun p hp => by
      obtain ⟨x, y⟩ := p
      exact List.forall₂_zip h hp⟩

private theorem sameBoard_iff {p q : Bits} {a b : List ℕ}
    (ha : bitDecode p = some a) (hb : bitDecode q = some b) :
    sameBoard p q = true ↔ a = b := by
  have h := all2_map_iff (c := []) (test := fun _ x y => decide (decodeNat x = decodeNat y))
    (f := id) ha hb (by
      intro x y u v hu hv
      have hx : decodeNat x = u := Option.some.inj hu
      have hy : decodeNat y = v := Option.some.inj hv
      simp [hx, hy])
  simpa only [sameBoard, List.map_id, eq_comm] using h

/-- A board update swaps the zero label and the label read at the neighboring cell. -/
private def replaceLabel (v a b : Bits) : Bool :=
  if decide (decodeNat a = 0) then decide (decodeNat b = decodeNat v)
  else if decide (decodeNat a = decodeNat v) then decide (decodeNat b = 0)
  else decide (decodeNat a = decodeNat b)

private theorem polyReplaceLabel :
    IsPolyTime fun s => replaceLabel (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := by
  let hf := polyFirstFrame
  let ha := polyAfterFrame.comp polyFirstFrame
  let hb := polyAfterFrame.comp polyAfterFrame
  exact polyIteB (polyNatEq ha (polyConst [])) (polyNatEq hb hf)
    (polyIteB (polyNatEq ha hf) (polyNatEq hb (polyConst [])) (polyNatEq ha hb))

private theorem replaceLabel_eq {v a b : Bits} {x y : ℕ}
    (hx : bitDecode a = some x) (hy : bitDecode b = some y) :
    replaceLabel v a b = decide (Equiv.swap 0 (decodeNat v) x = y) := by
  have ha : decodeNat a = x := Option.some.inj hx
  have hb : decodeNat b = y := Option.some.inj hy
  simp only [replaceLabel, ha, hb, Equiv.swap_apply_def]
  change (if decide (x = 0) then decide (y = decodeNat v) else
    if decide (x = decodeNat v) then decide (y = 0) else decide (x = y)) = _
  split_ifs <;> simp_all [eq_comm]

/-- Check the coordinates, the old hole and the pointwise update for one record. -/
private def stepOK (side old record : Bits) : Bool :=
  let coords := firstFrame record
  let x := firstFrame coords
  let y := afterFrame coords
  let v := frameAt (rawIndex side y) old
  inBoard side x && inBoard side y && adjacent x y &&
    decide (decodeNat (frameAt (rawIndex side x) old) = 0) &&
    all2 replaceLabel v old (afterFrame record)

private theorem polyStepOK {n a r : Bits → Bits} (hn : IsPolyTime n) (ha : IsPolyTime a)
    (hr : IsPolyTime r) : IsPolyTime fun s => stepOK (n s) (a s) (r s) := by
  have hcoords := hr.comp polyFirstFrame
  have hx := hcoords.comp polyFirstFrame
  have hy := hcoords.comp polyAfterFrame
  have hv := polyFrameAt (polyRawIndex hn hy) ha
  exact combine Bool.and
    (combine Bool.and
      (combine Bool.and (combine Bool.and (polyInBoard hn hx) (polyInBoard hn hy))
        (polyAdjacent hx hy))
      (polyNatEq (polyFrameAt (polyRawIndex hn hx) ha) (polyConst [])))
    (polyAll2 polyReplaceLabel hv ha (hr.comp polyAfterFrame))

/-- Pair every move record with its predecessor, and finish with the target check. -/
private def traceOK (n target previous records : Bits) : Bool :=
  all2 (fun c a b =>
    if b.isEmpty then sameBoard (afterFrame a) (afterFrame c)
    else stepOK (firstFrame c) (afterFrame a) b)
    (delimit n ++ target) (delimit previous ++ records) (records ++ [false])

private theorem polyTraceOK {n t p w : Bits → Bits} (hn : IsPolyTime n) (ht : IsPolyTime t)
    (hp : IsPolyTime p) (hw : IsPolyTime w) :
    IsPolyTime fun s => traceOK (n s) (t s) (p s) (w s) := by
  have hc := polyFirstFrame
  have ha := polyAfterFrame.comp polyFirstFrame
  have hb := polyAfterFrame.comp polyAfterFrame
  have h := polyIteB (hb.comp polyIsEmpty)
    (polySameBoard (ha.comp polyAfterFrame) (hc.comp polyAfterFrame))
    (polyStepOK (hc.comp polyFirstFrame) (ha.comp polyAfterFrame) hb)
  exact polyAll2 h (polyPack hn ht) (polyPack hp hw) (polyAppend hw (polyConst [false]))

/-- Check the board fields of the instance and replay the witness within the move budget. -/
private def checkFields (instanceBits records : Bits) : Bool :=
  let side := firstFrame instanceBits
  let boards := afterFrame instanceBits
  let start := firstFrame boards
  let rest := afterFrame boards
  let target := firstFrame rest
  (decide (0 < decodeNat side) && boardOK side start && boardOK side target &&
    !frameLt (afterFrame rest) records) &&
    traceOK side (unframeBits target) (delimit [] ++ unframeBits start) records

private def verify (q : Bits × Bits) : Bool :=
  ((bitDecode (α := NPuzzleShortestSolutionInstance) q.1).isSome &&
    (bitDecode (α := List Record) q.2).isSome) && checkFields q.1 q.2

private theorem polyCheckFields {x w : Bits → Bits} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun z => checkFields (x z) (w z) := by
  have side := hx.comp polyFirstFrame
  have boards := hx.comp polyAfterFrame
  have start := boards.comp polyFirstFrame
  have rest := boards.comp polyAfterFrame
  have target := rest.comp polyFirstFrame
  have flat : IsPolyTime unframeBits := polyBlocks _ _ _
  have valid := combine Bool.and
    (combine Bool.and (polyNatLt (polyConst []) side) (polyBoardOK side start))
    (polyBoardOK side target)
  have budget := polyNotB (polyFrameLt (rest.comp polyAfterFrame) hw)
  exact combine Bool.and (combine Bool.and valid budget)
    (polyTraceOK side (target.comp flat) (polyPack (polyConst []) (start.comp flat)) hw)

private theorem polyVerify : IsPolyTime verify := by
  have flat : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp flat
  have w := polyAfterFrame.comp flat
  have labels := polyDecodable_list polyDecodable_nat
  have rows := polyDecodable_list labels
  have cell := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have records : PolyDecodable (List Record) :=
    polyDecodable_list (polyDecodable_prod (polyDecodable_prod cell cell) labels)
  have input : PolyDecodable NPuzzleShortestSolutionInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod rows
      (polyDecodable_prod rows polyDecodable_nat))
  apply polyFromRaw (combine Bool.and (combine Bool.and (input _ x) (records _ w))
    (polyCheckFields x w))
  rintro ⟨a, b⟩
  simp [verify, show bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b from rfl,
    firstFrame_delimit, afterFrame_delimit, unframeBits_encode]

private def coordinates {n : ℕ} (x : Fin n × Fin n) : ℕ × ℕ := (x.1.val, x.2.val)

private theorem stepOK_iff {n : ℕ} {s p q : Bits} {a : List ℕ} {r : Record}
    (hn : decodeNat s = n) (ha : bitDecode p = some a) (hr : bitDecode q = some r)
    (hlen : a.length = n * n) :
    stepOK s p q = true ↔ ∃ x y : Fin n × Fin n,
      coordinates x = r.1.1 ∧ coordinates y = r.1.2 ∧
        (SimpleGraph.pathGraph n □ SimpleGraph.pathGraph n).Adj x y ∧
        flatConfig n a x = 0 ∧ r.2 = a.map (Equiv.swap 0 (flatConfig n a y)) := by
  obtain ⟨hcoords, hnew⟩ := decode_pair_fields hr
  obtain ⟨hx, hy⟩ := decode_pair_fields hcoords
  obtain ⟨hxr, hxc⟩ := decode_pair_fields hx
  obtain ⟨hyr, hyc⟩ := decode_pair_fields hy
  have xr : decodeNat (firstFrame (firstFrame (firstFrame q))) = r.1.1.1 :=
    Option.some.inj hxr
  have xc : decodeNat (afterFrame (firstFrame (firstFrame q))) = r.1.1.2 :=
    Option.some.inj hxc
  have yr : decodeNat (firstFrame (afterFrame (firstFrame q))) = r.1.2.1 :=
    Option.some.inj hyr
  have yc : decodeNat (afterFrame (afterFrame (firstFrame q))) = r.1.2.2 :=
    Option.some.inj hyc
  have readCell (u : Bits) (z : Fin n × Fin n)
      (hrow : decodeNat (firstFrame u) = z.1.val)
      (hcol : decodeNat (afterFrame u) = z.2.val) :
      decodeNat (frameAt (rawIndex s u) p) = flatConfig n a z := by
    have hi : decodeNat (rawIndex s u) = (cellIndex z).val := by
      simp [rawIndex, decode_encodeNat, hn, hrow, hcol, cellIndex, finProdFinEquiv]
    have hl : decodeNat (rawIndex s u) < a.length := by
      rw [hi, hlen]
      exact (cellIndex z).isLt
    have hd : decodeNat (frameAt (rawIndex s u) p) = a[decodeNat (rawIndex s u)] :=
      Option.some.inj (frameAt_decode ha hl)
    rw [flatConfig, ← hi, List.getD_eq_getElem _ _ hl]
    exact hd
  have update (v : Bits) :
      all2 replaceLabel v p (afterFrame q) = true ↔
        r.2 = a.map (Equiv.swap 0 (decodeNat v)) := by
    exact all2_map_iff ha hnew (fun _ _ _ _ => replaceLabel_eq)
  have adjacency (x y : Fin n × Fin n) :
      (SimpleGraph.pathGraph n □ SimpleGraph.pathGraph n).Adj x y ↔
        (x.1.val = y.1.val ∧ (x.2.val + 1 = y.2.val ∨ y.2.val + 1 = x.2.val)) ∨
        (x.2.val = y.2.val ∧ (x.1.val + 1 = y.1.val ∨ y.1.val + 1 = x.1.val)) := by
    simp only [SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, Fin.ext_iff]
    tauto
  simp only [stepOK, Bool.and_eq_true, inBoard, adjacent, decide_eq_true_eq,
    Bool.or_eq_true, Function.comp_apply, consecutive, hn, xr, xc, yr, yc, update]
  constructor
  · rintro ⟨⟨⟨⟨⟨hxr, hxc⟩, ⟨hyr, hyc⟩⟩, hadj⟩, hzero⟩, hup⟩
    let x : Fin n × Fin n := (⟨r.1.1.1, hxr⟩, ⟨r.1.1.2, hxc⟩)
    let y : Fin n × Fin n := (⟨r.1.2.1, hyr⟩, ⟨r.1.2.2, hyc⟩)
    rw [readCell _ x xr xc] at hzero
    rw [readCell _ y yr yc] at hup
    exact ⟨x, y, Prod.eta _, Prod.eta _, (adjacency x y).mpr hadj, hzero, hup⟩
  · rintro ⟨x, y, hx, hy, hadj, hzero, hup⟩
    have hxr := congrArg Prod.fst hx
    have hxc := congrArg Prod.snd hx
    have hyr := congrArg Prod.fst hy
    have hyc := congrArg Prod.snd hy
    change x.1.val = r.1.1.1 at hxr
    change x.2.val = r.1.1.2 at hxc
    change y.1.val = r.1.2.1 at hyr
    change y.2.val = r.1.2.2 at hyc
    have hreadx := readCell _ x (xr.trans hxr.symm) (xc.trans hxc.symm)
    have hready := readCell _ y (yr.trans hyr.symm) (yc.trans hyc.symm)
    rw [← hreadx] at hzero
    rw [← hready] at hup
    refine ⟨⟨⟨⟨⟨hxr ▸ x.1.isLt, hxc ▸ x.2.isLt⟩, ⟨hyr ▸ y.1.isLt, hyc ▸ y.2.isLt⟩⟩,
      ?_⟩, hzero⟩, hup⟩
    simpa only [hxr, hxc, hyr, hyc, coordinates] using (adjacency x y).mp hadj

/-- The relation checked by a decoded move record. -/
private def RecordStep (n : ℕ) (a : List ℕ) (r : Record) : Prop :=
  ∃ x y : Fin n × Fin n, coordinates x = r.1.1 ∧ coordinates y = r.1.2 ∧
    (SimpleGraph.pathGraph n □ SimpleGraph.pathGraph n).Adj x y ∧
    flatConfig n a x = 0 ∧ r.2 = a.map (Equiv.swap 0 (flatConfig n a y))

/-- Check the decoded trace against its current board, finishing at the target. -/
private def Trace (n : ℕ) (target : List ℕ) (a : List ℕ) : List Record → Prop
  | [] => a = target
  | r :: rs => RecordStep n a r ∧ Trace n target r.2 rs

private theorem traceOK_cons {n t p q w : Bits} {rs : List Record}
    (hq : q ≠ []) (hw : bitDecode w = some rs) :
    traceOK n t p (delimit q ++ w) =
      (stepOK n (afterFrame p) q && traceOK n t q w) := by
  obtain ⟨bs, hb, _⟩ := Option.bind_eq_some_iff.mp hw
  have hend : undelimitBlocks (w ++ [false]) = some (bs ++ [[]]) := by
    rw [blocks_decode_sound hb]
    have he : (bs.map delimit).flatten ++ [false] = ((bs ++ [[]]).map delimit).flatten := by
      simp [delimit]
    rw [he, undelimitBlocks_flatten_delimit]
  simp [traceOK, all2, List.append_assoc, blocks_delimit, hb, hend, hq]

private theorem traceOK_iff {n : ℕ} {s t p w : Bits} {a b : List ℕ} {rs : List Record}
    (hn : decodeNat s = n) (ha : bitDecode (afterFrame p) = some a)
    (hb : bitDecode t = some b) (hw : bitDecode w = some rs) (hlen : a.length = n * n) :
    traceOK s t p w = true ↔ Trace n b a rs := by
  induction rs generalizing p w a with
  | nil =>
    obtain rfl := decoded_empty hw
    have hp : undelimitBlocks (delimit p) = some [p] := by
      simpa using (undelimitBlocks_flatten_delimit [p])
    have he : undelimitBlocks [false] = some [[]] := rfl
    simpa [traceOK, all2, hp, he, Trace] using sameBoard_iff ha hb
  | cons r rs ih =>
    obtain ⟨q, w', rfl, hq, hw'⟩ := decoded_cons hw
    obtain ⟨c, d, hne, _, hd⟩ := decoded_pair_parts hq
    have hqne : q ≠ [] := by
      rw [hne]
      cases c <;> simp [delimit]
    have hnxt : bitDecode (afterFrame q) = some r.2 := (decode_pair_fields hq).2
    rw [traceOK_cons hqne hw', Bool.and_eq_true]
    change (_ ∧ _) ↔ RecordStep n a r ∧ Trace n b r.2 rs
    have hstep : stepOK s (afterFrame p) q = true ↔ RecordStep n a r :=
      stepOK_iff hn ha hq hlen
    rw [hstep]
    refine and_congr_right fun h => ?_
    obtain ⟨x, y, _, _, _, _, he⟩ := h
    exact ih hnxt hw' (by simp [he, hlen])

/-- An exact move count, with induction exposing the first move. -/
private inductive Steps (n : ℕ) : ℕ → (Fin n × Fin n → ℕ) → (Fin n × Fin n → ℕ) → Prop
  | nil (a) : Steps n 0 a a
  | cons {m a b c} : Move n a b → Steps n m b c → Steps n (m + 1) a c

private theorem steps_iff {n m : ℕ} {a b : Fin n × Fin n → ℕ} :
    Steps n m a b ↔ ∃ f : ℕ → Fin n × Fin n → ℕ,
      f 0 = a ∧ f m = b ∧ ∀ j < m, Move n (f j) (f (j + 1)) := by
  constructor
  · intro h
    induction h with
    | nil a => exact ⟨fun _ => a, rfl, rfl, by omega⟩
    | @cons m a b c hab _ ih =>
      obtain ⟨f, h₀, hm, hmove⟩ := ih
      let g : ℕ → Fin n × Fin n → ℕ
        | 0 => a
        | j + 1 => f j
      refine ⟨g, rfl, hm, fun j hj => ?_⟩
      cases j with
      | zero => simpa only [g, h₀] using hab
      | succ j => exact hmove j (Nat.lt_of_succ_lt_succ hj)
  · induction m generalizing a with
    | zero =>
      rintro ⟨f, h₀, h₁, _⟩
      rw [← h₀, ← h₁]
      exact .nil _
    | succ m ih =>
      rintro ⟨f, h₀, hm, hmove⟩
      have hfirst : Move n a (f 1) := h₀ ▸ hmove 0 (Nat.zero_lt_succ _)
      exact .cons hfirst (ih ⟨fun j => f (j + 1), rfl, hm,
        fun j hj => hmove (j + 1) (Nat.succ_lt_succ hj)⟩)

/-- Encode a configuration in row-major order without row delimiters. -/
private def boardList {n : ℕ} (a : Fin n × Fin n → ℕ) : List ℕ := List.ofFn (a ∘ cellIndex.symm)

private theorem flatConfig_boardList {n : ℕ} (a : Fin n × Fin n → ℕ) :
    flatConfig n (boardList a) = a := by
  funext x
  have hx : (cellIndex x).val < (boardList a).length := by
    simpa [boardList] using (cellIndex x).isLt
  unfold flatConfig
  rw [List.getD_eq_getElem _ _ hx]
  simp only [boardList, List.getElem_ofFn, Function.comp_apply]
  exact congrArg a (cellIndex.symm_apply_apply x)

private theorem boardList_flatConfig {n : ℕ} {a : List ℕ} (h : a.length = n * n) :
    boardList (flatConfig n a) = a := by
  apply List.ext_getElem
  · simp [boardList, h]
  · intro j _ hj
    simp only [boardList, List.getElem_ofFn]
    simp only [Function.comp_apply, flatConfig, Equiv.apply_symm_apply]
    exact List.getD_eq_getElem _ _ hj

private theorem flatConfig_map {n : ℕ} {a : List ℕ} (ha : a.length = n * n)
    (g : ℕ → ℕ) : flatConfig n (a.map g) = g ∘ flatConfig n a := by
  funext x
  have hx : (cellIndex x).val < a.length := by rw [ha]; exact (cellIndex x).isLt
  have hm : (cellIndex x).val < (a.map g).length := by simpa only [List.length_map] using hx
  change (a.map g).getD (cellIndex x).val 0 = g (a.getD (cellIndex x).val 0)
  rw [List.getD_eq_getElem _ _ hm, List.getD_eq_getElem _ _ hx, List.getElem_map]

private theorem swap_labels {n : ℕ} {a : Fin n × Fin n → ℕ} (ha : Function.Injective a)
    {x y : Fin n × Fin n} (hz : a x = 0) :
    Equiv.swap 0 (a y) ∘ a = a ∘ Equiv.swap x y := by
  rw [← hz]
  exact ha.swap_comp x y

private theorem trace_sound {n : ℕ} {a b : List ℕ} {rs : List Record}
    (hlen : a.length = n * n) (ha : a.Nodup) (h : Trace n b a rs) :
    Steps n rs.length (flatConfig n a) (flatConfig n b) := by
  induction rs generalizing a with
  | nil =>
    obtain rfl : a = b := h
    exact .nil _
  | cons r rs ih =>
    obtain ⟨⟨x, y, _, _, hadj, hz, hr⟩, ht⟩ := h
    have hi : Function.Injective (flatConfig n a) := by
      rw [← boardList_flatConfig hlen, boardList, List.nodup_ofFn] at ha
      exact ha.of_comp_right cellIndex.symm.surjective
    refine .cons ⟨x, y, hadj, hz, ?_⟩ (ih (by simp [hr, hlen]) ?_ ht)
    · rw [hr, flatConfig_map hlen, swap_labels hi hz]
    · rw [hr]
      exact ha.map (Equiv.swap _ _).injective

private theorem trace_complete {n m : ℕ} {a b : Fin n × Fin n → ℕ} (h : Steps n m a b)
    (ha : Function.Injective a) (hb : ∀ x, a x < n * n) :
    ∃ rs : List Record, rs.length = m ∧ Trace n (boardList b) (boardList a) rs ∧
      ∀ r ∈ rs, (∀ v ∈ r.2, v < n * n) ∧ r.2.length = n * n ∧
        r.1.1.1 < n ∧ r.1.1.2 < n ∧ r.1.2.1 < n ∧ r.1.2.2 < n := by
  induction h with
  | nil a => exact ⟨[], rfl, rfl, by simp⟩
  | @cons m a b c hab hbc ih =>
    obtain ⟨x, y, hadj, hz, he⟩ := hab
    have hi : Function.Injective b := he ▸ ha.comp (Equiv.swap x y).injective
    have hbound : ∀ z, b z < n * n := fun z => he ▸ hb (Equiv.swap x y z)
    obtain ⟨rs, hlen, htrace, hsize⟩ := ih hi hbound
    let r : Record := ((coordinates x, coordinates y), boardList b)
    refine ⟨r :: rs, by simp [hlen], ⟨⟨x, y, rfl, rfl, hadj, ?_, ?_⟩, htrace⟩, ?_⟩
    · rw [flatConfig_boardList]
      exact hz
    · rw [flatConfig_boardList]
      have hmap : flatConfig n ((boardList a).map (Equiv.swap 0 (a y))) = b := by
        rw [flatConfig_map (by simp [boardList]), flatConfig_boardList, swap_labels ha hz, he]
      change boardList b = _
      rw [← hmap, boardList_flatConfig (by simp [boardList])]
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · refine ⟨?_, by simp [r, boardList], x.1.isLt, x.2.isLt, y.1.isLt, y.2.isLt⟩
        intro v hv
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hv
        exact hbound (cellIndex.symm j)
      · exact hsize q hq

private theorem verify_iff {x w : Bits} {i : NPuzzleShortestSolutionInstance} {rs : List Record}
    (hx : bitDecode x = some i) (hw : bitDecode w = some rs) :
    verify (x, w) = true ↔ WellFormed i ∧ rs.length ≤ i.2.2.2 ∧
      Trace i.1 i.2.2.1.flatten i.2.1.flatten rs := by
  obtain ⟨n, start, target, k⟩ := i
  obtain ⟨hn, hst⟩ := decode_pair_fields hx
  obtain ⟨hs, htk⟩ := decode_pair_fields hst
  obtain ⟨ht, hk⟩ := decode_pair_fields htk
  have he : decodeNat (firstFrame x) = n := Option.some.inj hn
  have hek : decodeNat (afterFrame (afterFrame (afterFrame x))) = k := Option.some.inj hk
  have hT := decode_flat ht
  have hS : bitDecode (afterFrame (delimit [] ++ unframeBits (firstFrame (afterFrame x)))) =
      some start.flatten := by
    simpa only [afterFrame_delimit] using decode_flat hs
  simp only [verify, checkFields, hx, hw, Option.isSome_some, Bool.true_and, he, Bool.and_eq_true,
    decide_eq_true_eq, boardOK_iff hs, boardOK_iff ht, frameLt_decode hw, hek,
    Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
  constructor
  · rintro ⟨⟨⟨⟨hpos, hstart⟩, htarget⟩, hm⟩, htrace⟩
    have hlen := (flatConfig_eq_config hstart.1 hstart.2.1).1
    exact ⟨⟨hpos, hstart.1, hstart.2.1, hstart.2.2,
      htarget.1, htarget.2.1, htarget.2.2⟩, hm, (traceOK_iff he hS hT hw hlen).mp htrace⟩
  · rintro ⟨⟨hpos, hsl, hsr, hsp, htl, htr, htp⟩, hm, htrace⟩
    have hlen := (flatConfig_eq_config hsl hsr).1
    exact ⟨⟨⟨⟨hpos, hsl, hsr, hsp⟩, htl, htr, htp⟩, hm⟩,
      (traceOK_iff he hS hT hw hlen).mpr htrace⟩

private theorem start_properties {n : ℕ} {a : List ℕ}
    (hlen : a.length = n * n) (hp : a.Perm (List.range (n * n))) :
    Function.Injective (flatConfig n a) ∧ ∀ x, flatConfig n a x < n * n := by
  have hnd := hp.nodup_iff.mpr List.nodup_range
  constructor
  · rw [← boardList_flatConfig hlen, boardList, List.nodup_ofFn] at hnd
    exact hnd.of_comp_right cellIndex.symm.surjective
  · intro x
    have hx : (cellIndex x).val < a.length := by rw [hlen]; exact (cellIndex x).isLt
    rw [flatConfig, List.getD_eq_getElem _ _ hx]
    exact List.mem_range.mp (hp.mem_iff.mp (List.getElem_mem hx))

private theorem verifier_sound {x w : Bits} (h : verify (x, w) = true) :
    nPuzzleShortestSolutionDec x = true := by
  have hd : (bitDecode (α := NPuzzleShortestSolutionInstance) x).isSome ∧
      (bitDecode (α := List Record) w).isSome := by
    simp only [verify, Bool.and_eq_true] at h
    exact h.1
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hd.1
  obtain ⟨rs, hrs⟩ := Option.isSome_iff_exists.mp hd.2
  obtain ⟨hWF, hk, ht⟩ := (verify_iff hi hrs).mp h
  obtain ⟨hlen, hstart⟩ := flatConfig_eq_config hWF.2.1 hWF.2.2.1
  have htarget := (flatConfig_eq_config hWF.2.2.2.2.1 hWF.2.2.2.2.2.1).2
  have hstep := trace_sound hlen (hWF.2.2.2.1.nodup_iff.mpr List.nodup_range) ht
  rw [hstart, htarget] at hstep
  simpa only [nPuzzleShortestSolutionDec, hi, decide_eq_true_eq] using
    And.intro hWF (show NPuzzleShortestSolutionFeasible i from
      ⟨rs.length, hk, steps_iff.mp hstep⟩)

private theorem record_bound {n : ℕ} {r : Record}
    (hl : r.2.length = n * n) (hvals : ∀ v ∈ r.2, v < n * n)
    (hcoords : r.1.1.1 < n ∧ r.1.1.2 < n ∧ r.1.2.1 < n ∧ r.1.2.2 < n) :
    (delimit (bitEncode r)).length ≤ 61 * (n * n + n + 1) ^ 2 := by
  let u := n * n + n + 1
  have hsize (v : ℕ) (hv : v ≤ u) : v.size ≤ u :=
    Nat.size_le.mpr (hv.trans_lt Nat.lt_two_pow_self)
  have hp (x : ℕ × ℕ) (h₁ : x.1 < n) (h₂ : x.2 < n) :
      (bitEncode x).length ≤ 4 * u := by
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    have hu : n ≤ u := by dsimp [u]; omega
    have := hsize x.1 (h₁.le.trans hu)
    have := hsize x.2 (h₂.le.trans hu)
    have : 1 ≤ u := by dsimp [u]; omega
    omega
  have ha := hp r.1.1 hcoords.1 hcoords.2.1
  have hb := hp r.1.2 hcoords.2.2.1 hcoords.2.2.2
  have hboard : (bitEncode r.2).length ≤ n * n * (2 * u + 1) := by
    rw [← hl]
    refine list_nat_encode_length_le _ _ (fun v hv => hsize v ((hvals v hv).le.trans ?_))
    dsimp [u]
    omega
  change (delimit (delimit (delimit (bitEncode r.1.1) ++ bitEncode r.1.2) ++
    bitEncode r.2)).length ≤ 61 * u ^ 2
  simp only [length_delimit, List.length_append]
  have hnu : n * n ≤ u := by dsimp [u]; omega
  have hmul := Nat.mul_le_mul_right (2 * u + 1) hnu
  have h₁ : 1 ≤ u := by dsimp [u]; omega
  have h₂ := Nat.mul_le_mul_left u h₁
  nlinarith

private theorem certificate_bound {n : ℕ} {rs : List Record}
    (h : ∀ r ∈ rs, (∀ v ∈ r.2, v < n * n) ∧ r.2.length = n * n ∧
        r.1.1.1 < n ∧ r.1.1.2 < n ∧ r.1.2.1 < n ∧ r.1.2.2 < n) :
    (bitEncode rs).length ≤ rs.length * (61 * (n * n + n + 1) ^ 2) := by
  induction rs with
  | nil => simp; rfl
  | cons r rs ih =>
    obtain ⟨hv, hl, hcoord⟩ := h r (by simp)
    have hr := record_bound hl hv hcoord
    have hs := ih (fun q hq => h q (List.mem_cons_of_mem r hq))
    change (delimit (bitEncode r) ++ bitEncode rs).length ≤ _
    rw [List.length_append, List.length_cons, Nat.succ_mul]
    omega

private theorem verifier_complete {x : Bits} {i : NPuzzleShortestSolutionInstance}
    {m : ℕ} (hx : bitDecode x = some i) (hw : WellFormed i) (hm : m ≤ i.2.2.2)
    (hs : Steps i.1 m (config i.1 i.2.1) (config i.1 i.2.2.1)) :
    ∃ w : Bits, w.length ≤ m * (61 * (x.length * x.length + x.length + 1) ^ 2) ∧
      verify (x, w) = true := by
  obtain ⟨hl, hc⟩ := flatConfig_eq_config hw.2.1 hw.2.2.1
  obtain ⟨hlt, hct⟩ := flatConfig_eq_config hw.2.2.2.2.1 hw.2.2.2.2.2.1
  obtain ⟨hi, hb⟩ := start_properties hl hw.2.2.2.1
  rw [hc] at hi hb
  obtain ⟨rs, hlen, htrace, hsize⟩ := trace_complete hs hi hb
  refine ⟨bitEncode rs, ?_, (verify_iff hx (bitDecode_bitEncode rs)).mpr
    ⟨hw, by simpa only [hlen] using hm, ?_⟩⟩
  · have hn : i.1 ≤ x.length :=
      hw.2.1 ▸ (decoded_middle_list_length_le hx : i.2.1.length ≤ x.length)
    have hu : i.1 * i.1 + i.1 + 1 ≤ x.length * x.length + x.length + 1 :=
      Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul hn hn) hn) 1
    rw [← hlen]
    exact (certificate_bound hsize).trans (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu _)))
  · rw [← hc, ← hct, boardList_flatConfig hl, boardList_flatConfig hlt] at htrace
    exact htrace

/-! ### Bounded walks of the hole -/

open SimpleGraph

private abbrev grid (n : ℕ) : SimpleGraph (Fin n × Fin n) := pathGraph n □ pathGraph n

/-- The permutation pulling the labels at the end of a walk back to their initial cells. -/
private def pullback {n : ℕ} {u v : Fin n × Fin n} : (grid n).Walk u v → Equiv.Perm (Fin n × Fin n)
  | .nil => 1
  | .cons (v := w) _ p => Equiv.swap u w * pullback p

private theorem pullback_append {n : ℕ} {u v w : Fin n × Fin n}
    (p : (grid n).Walk u v) (q : (grid n).Walk v w) :
    pullback (p.append q) = pullback p * pullback q := by
  induction p with
  | nil => simp [pullback]
  | cons h p ih => simp [pullback, ih, mul_assoc]

private theorem pullback_reverse {n : ℕ} {u v : Fin n × Fin n} (p : (grid n).Walk u v) :
    pullback p.reverse = (pullback p)⁻¹ := by
  induction p with
  | nil => simp [pullback]
  | @cons u v w h p ih =>
    rw [Walk.reverse_cons, pullback_append, ih]
    simp [pullback, mul_inv_rev, Equiv.swap_comm v u]

private theorem pullback_hole {n : ℕ} {u v : Fin n × Fin n} (p : (grid n).Walk u v) :
    pullback p v = u := by
  induction p with
  | nil => rfl
  | cons h p ih => simp [pullback, Equiv.Perm.mul_apply, ih]

private theorem pullback_fixed {n : ℕ} {u v z : Fin n × Fin n} (p : (grid n).Walk u v)
    (hz : z ∉ p.support) : pullback p z = z := by
  induction p with
  | nil => rfl
  | @cons u v w h p ih =>
    have hz₁ : z ≠ u := by
      rintro rfl
      exact hz (Walk.cons h p).start_mem_support
    have hz₂ : z ∉ p.support := fun hm => hz (List.mem_cons_of_mem u hm)
    have hz₃ : z ≠ v := fun e => hz₂ (e ▸ p.start_mem_support)
    simp [pullback, Equiv.Perm.mul_apply, ih hz₂, Equiv.swap_apply_of_ne_of_ne hz₁ hz₃]

private theorem steps_of_walk {n : ℕ} {u v : Fin n × Fin n} {a : Fin n × Fin n → ℕ}
    (p : (grid n).Walk u v) (hz : a u = 0) :
    Steps n p.length a (a ∘ pullback p) := by
  induction p generalizing a with
  | nil => exact .nil _
  | @cons u v w h p ih =>
    let b := a ∘ Equiv.swap u v
    have hb : b v = 0 := by simpa [b] using hz
    exact .cons ⟨u, v, h, hz, rfl⟩ (ih hb)

private theorem walk_of_steps {n m : ℕ} {a b : Fin n × Fin n → ℕ} (h : Steps n m a b)
    (ha : Function.Injective a) {u : Fin n × Fin n} (hz : a u = 0) :
    ∃ (v : Fin n × Fin n) (p : (grid n).Walk u v), p.length = m ∧ b = a ∘ pullback p := by
  induction h generalizing u with
  | nil a => exact ⟨u, .nil, rfl, rfl⟩
  | @cons m a b c hab _ ih =>
    obtain ⟨x, y, hadj, hx, he⟩ := hab
    have hxu : x = u := ha (hx.trans hz.symm)
    have hy : b y = 0 := by simpa [he] using hx
    have hb : Function.Injective b := he ▸ ha.comp (Equiv.swap x y).injective
    obtain ⟨v, p, hlen, hp⟩ := ih hb hy
    subst u
    refine ⟨v, .cons hadj p, by simp [hlen], ?_⟩
    rw [hp, he]
    rfl

private theorem length_parity {n : ℕ} {u v : Fin n × Fin n} (p : (grid n).Walk u v) :
    (u.1.val + u.2.val + p.length) % 2 = (v.1.val + v.2.val) % 2 := by
  induction p with
  | nil => simp
  | @cons u v w h p ih =>
    simp only [grid, boxProd_adj, pathGraph_adj, Fin.ext_iff] at h
    have he : (u.1.val + u.2.val + 1) % 2 = (v.1.val + v.2.val) % 2 := by omega
    rw [Walk.length_cons]
    omega

private theorem pullback_sign {n : ℕ} {u v : Fin n × Fin n} (p : (grid n).Walk u v) :
    Equiv.Perm.sign (pullback p) = (-1) ^ p.length := by
  induction p with
  | nil => simp [pullback]
  | cons h p ih =>
    rw [pullback, map_mul, Equiv.Perm.sign_swap h.ne, ih, Walk.length_cons, pow_succ, mul_comm]

private theorem pullback_loop_even {n : ℕ} {u : Fin n × Fin n} (p : (grid n).Walk u u) :
    Equiv.Perm.sign (pullback p) = 1 := by
  have hp := length_parity p
  have h : p.length = 2 * (p.length / 2) := by omega
  rw [pullback_sign, h, pow_mul]
  norm_num

/-- Move upwards in the numerical order on the vertices of a path graph. -/
private theorem increasing_walk {n : ℕ} (a b : Fin n) (hab : a.val ≤ b.val) :
    ∃ p : (pathGraph n).Walk a b, p.length = b.val - a.val ∧
      ∀ x ∈ p.support, a.val ≤ x.val ∧ x.val ≤ b.val := by
  suffices h : ∀ d (b : Fin n), b.val = a.val + d →
      ∃ p : (pathGraph n).Walk a b, p.length = d ∧
        ∀ x ∈ p.support, a.val ≤ x.val ∧ x.val ≤ b.val from
    h _ _ (by omega)
  intro d
  induction d with
  | zero =>
    intro b hb
    obtain rfl : b = a := Fin.ext (by simpa using hb)
    exact ⟨.nil, rfl, by simp⟩
  | succ d ih =>
    intro b hb
    let z : Fin n := ⟨a.val + d, by have := b.isLt; omega⟩
    have hz : z.val + 1 = b.val := by simpa [z, Nat.add_assoc] using hb.symm
    obtain ⟨p, hlen, hs⟩ := ih z rfl
    let e : (pathGraph n).Adj z b := pathGraph_adj.mpr (Or.inl hz)
    refine ⟨p.concat e, by simp [hlen], fun x hx => ?_⟩
    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · have h := hs x hx
      omega
    · omega

private abbrev corner {n : ℕ} (hn : 0 < n) : Fin n × Fin n := (⟨0, hn⟩, ⟨0, hn⟩)

/-- Traverse the top row, then descend the column of the destination. -/
private theorem corner_walk {n : ℕ} (hn : 0 < n) (x : Fin n × Fin n) :
    ∃ p : (grid n).Walk (corner hn) x, p.length = x.1.val + x.2.val ∧
      ∀ z ∈ p.support, (z.1.val = 0 ∧ z.2.val ≤ x.2.val) ∨
        (z.2 = x.2 ∧ z.1.val ≤ x.1.val) := by
  let zero : Fin n := ⟨0, hn⟩
  let across : pathGraph n →g grid n :=
    ⟨fun c => (zero, c), fun h => boxProd_adj_right.mpr h⟩
  let down : pathGraph n →g grid n :=
    ⟨fun r => (r, x.2), fun h => boxProd_adj_left.mpr h⟩
  obtain ⟨p, hp, hps⟩ := increasing_walk zero x.2 (Nat.zero_le _)
  obtain ⟨q, hq, hqs⟩ := increasing_walk zero x.1 (Nat.zero_le _)
  refine ⟨(p.map across).append (q.map down), ?_, ?_⟩
  · rw [Walk.length_append, Walk.length_map, Walk.length_map, hp, hq]
    change x.2.val - 0 + (x.1.val - 0) = x.1.val + x.2.val
    omega
  · intro z hz
    rcases (Walk.mem_support_append_iff _ _).mp hz with hz | hz
    · rw [Walk.support_map] at hz
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hz
      exact Or.inl ⟨rfl, (hps c hc).2⟩
    · rw [Walk.support_map] at hz
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hz
      exact Or.inr ⟨rfl, (hqs r hr).2⟩

private abbrev MarkedTiles (n : ℕ) := (Fin n × Fin n) × (Fin n × Fin n) × (Fin n × Fin n)

/-- Apply a cell permutation to three marked cells. -/
private def mark {n : ℕ} (p : Equiv.Perm (Fin n × Fin n)) (x : MarkedTiles n) :
    MarkedTiles n := (p x.1, p x.2.1, p x.2.2)

private theorem mark_mul {n : ℕ} (p q : Equiv.Perm (Fin n × Fin n)) (x : MarkedTiles n) :
    mark (p * q) x = mark p (mark q x) := rfl

/-- The finite graph tracking just the hole and three particular tiles. -/
private def markedGrid (n : ℕ) : SimpleGraph ((Fin n × Fin n) × MarkedTiles n) where
  Adj x y := (grid n).Adj x.1 y.1 ∧ mark (Equiv.swap x.1 y.1) y.2 = x.2
  symm.symm := by
    intro x y h
    refine ⟨h.1.symm, ?_⟩
    rw [← h.2, Equiv.swap_comm y.1 x.1]
    simp [mark, Equiv.swap_apply_self]
  loopless.irrefl := by
    intro x h
    exact (grid n).loopless.irrefl x.1 h.1

private theorem walk_marks {n : ℕ} {u v : Fin n × Fin n} (p : (grid n).Walk u v)
    (x : MarkedTiles n) :
    (markedGrid n).Reachable (u, mark (pullback p) x) (v, x) := by
  induction p with
  | nil => exact .rfl
  | @cons u v w h p ih =>
    have e : (markedGrid n).Adj (u, mark (pullback (.cons h p)) x) (v, mark (pullback p) x) :=
      ⟨h, rfl⟩
    exact e.reachable.trans ih

private theorem unmark_walk {n : ℕ} {x y : (Fin n × Fin n) × MarkedTiles n}
    (p : (markedGrid n).Walk x y) :
    ∃ q : (grid n).Walk x.1 y.1, q.length = p.length ∧ mark (pullback q) y.2 = x.2 := by
  induction p with
  | nil => exact ⟨.nil, rfl, rfl⟩
  | cons h p ih =>
    obtain ⟨q, hlen, hmark⟩ := ih
    refine ⟨.cons h.1 q, by simp [hlen], ?_⟩
    rw [pullback, mark_mul, hmark]
    exact h.2

/-- Shorten a walk while preserving its action on three marked cells. -/
private theorem short_marked_walk {n : ℕ} {u v : Fin n × Fin n} (p : (grid n).Walk u v)
    (x : MarkedTiles n) :
    ∃ q : (grid n).Walk u v, q.length ≤ n ^ 8 ∧ mark (pullback q) x = mark (pullback p) x := by
  obtain ⟨w⟩ := walk_marks p x
  obtain ⟨q, hq, hm⟩ := unmark_walk w.toPath.val
  have hl := w.toPath.property.length_lt
  have hc : Fintype.card ((Fin n × Fin n) × MarkedTiles n) = n ^ 8 := by
    simp only [MarkedTiles, Fintype.card_prod, Fintype.card_fin]
    ring
  exact ⟨q, by rw [hq]; exact (hl.trans_eq hc).le, hm⟩

/-- The cycle sending the first marked cell to the second, then the third. -/
private def rotation {n : ℕ} (a b c : Fin n × Fin n) : Equiv.Perm (Fin n × Fin n) :=
  Equiv.swap a b * Equiv.swap b c

private theorem rotation_first {n : ℕ} {a b c : Fin n × Fin n} (hab : a ≠ b) (hac : a ≠ c) :
    rotation a b c a = b := by
  simp [rotation, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hab hac]

private theorem rotation_fixed {n : ℕ} {a b c x : Fin n × Fin n} (ha : x ≠ a) (hb : x ≠ b)
    (hc : x ≠ c) : rotation a b c x = x := by
  simp [rotation, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, ha, hb, hc]

private theorem rotation_cycle {n : ℕ} {a b c : Fin n × Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    rotation a b c = rotation b c a := by
  apply Equiv.ext
  intro x
  by_cases h₁ : x = a <;> by_cases h₂ : x = b <;> by_cases h₃ : x = c <;>
    simp_all [rotation, Equiv.Perm.mul_apply, Equiv.swap_apply_def, Ne.symm]

private theorem rotation_inverse {n : ℕ} {a b c : Fin n × Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (rotation a b c)⁻¹ = rotation a c b := by
  rw [rotation_cycle hac hab hbc.symm]
  unfold rotation
  rw [mul_inv_rev]
  simp [Equiv.swap_comm a b, Equiv.swap_comm b c]

private theorem rotation_conj {n : ℕ} (p : Equiv.Perm (Fin n × Fin n)) (a b c : Fin n × Fin n) :
    p * rotation a b c * p⁻¹ = rotation (p a) (p b) (p c) := by
  apply Equiv.ext
  intro x
  obtain ⟨z, rfl⟩ := p.surjective x
  simp only [rotation, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply,
    p.injective.swap_apply]

/-- A rotation occurs by conjugating a short loop with a loop at the same corner. -/
private def HasRotation {n : ℕ} (root a b c : Fin n × Fin n) : Prop :=
  ∃ (x y z : Fin n × Fin n) (p q : (grid n).Walk root root),
    x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ p.length ≤ 4 * n + 4 ∧
    pullback p = rotation x y z ∧
    pullback q x = a ∧ pullback q y = b ∧ pullback q z = c

private theorem HasRotation.cycle {n : ℕ} {r a b c : Fin n × Fin n} (h : HasRotation r a b c) :
    HasRotation r b c a := by
  obtain ⟨x, y, z, p, q, hxy, hxz, hyz, hlen, hp, ha, hb, hc⟩ := h
  exact ⟨y, z, x, p, q, hyz, hxy.symm, hxz.symm, hlen,
    hp.trans (rotation_cycle hxy hxz hyz), hb, hc, ha⟩

private theorem HasRotation.flip {n : ℕ} {r a b c : Fin n × Fin n} (h : HasRotation r a b c) :
    HasRotation r a c b := by
  obtain ⟨x, y, z, p, q, hxy, hxz, hyz, hlen, hp, ha, hb, hc⟩ := h
  exact ⟨x, z, y, p.reverse, q, hxz, hxy, hyz.symm, by simpa using hlen,
    by rw [pullback_reverse, hp, rotation_inverse hxy hxz hyz], ha, hc, hb⟩

private theorem HasRotation.swap_first {n : ℕ} {r a b c : Fin n × Fin n} (h : HasRotation r a b c) :
    HasRotation r b a c := h.flip.cycle.cycle

private theorem HasRotation.short {n : ℕ} {r a b c : Fin n × Fin n} (h : HasRotation r a b c) :
    ∃ w : (grid n).Walk r r, w.length ≤ 2 * n ^ 8 + (4 * n + 4) ∧
      pullback w = rotation a b c := by
  obtain ⟨x, y, z, p, q, _, _, _, hlen, hp, ha, hb, hc⟩ := h
  obtain ⟨q', hq', hm⟩ := short_marked_walk q (x, y, z)
  obtain ⟨he, he'⟩ := Prod.mk.inj hm
  obtain ⟨hf, hg⟩ := Prod.mk.inj he'
  refine ⟨(q'.append p).append q'.reverse, ?_, ?_⟩
  · simp only [Walk.length_append, Walk.length_reverse]
    omega
  · rw [pullback_append, pullback_append, pullback_reverse, hp, rotation_conj]
    change pullback q' x = pullback q x at he
    change pullback q' y = pullback q y at hf
    change pullback q' z = pullback q z at hg
    rw [he, hf, hg, ha, hb, hc]

private theorem HasRotation.conj {n : ℕ} {r a b c : Fin n × Fin n} (h : HasRotation r a b c)
    (p : (grid n).Walk r r) :
    HasRotation r (pullback p a) (pullback p b) (pullback p c) := by
  obtain ⟨x, y, z, w, q, hxy, hxz, hyz, hlen, hw, ha, hb, hc⟩ := h
  exact ⟨x, y, z, w, p.append q, hxy, hxz, hyz, hlen, hw,
    by simp [pullback_append, Equiv.Perm.mul_apply, ha],
    by simp [pullback_append, Equiv.Perm.mul_apply, hb],
    by simp [pullback_append, Equiv.Perm.mul_apply, hc]⟩

/-- All rotations among distinct members of the set are available. -/
private def Filled {n : ℕ} (root : Fin n × Fin n) (s : Finset (Fin n × Fin n)) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, a ≠ b → a ≠ c → b ≠ c → HasRotation root a b c

private theorem fill_three {n : ℕ} {r a b c : Fin n × Fin n}
    (h : HasRotation r a b c) : Filled r ({a, b, c} : Finset (Fin n × Fin n)) := by
  intro x hx y hy z hz hxy hxz hyz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl <;>
    first | contradiction | exact h | exact h.cycle | exact h.cycle.cycle |
      exact h.flip | exact h.flip.cycle | exact h.flip.cycle.cycle

private theorem fill_insert {n : ℕ} {r x a b : Fin n × Fin n} {s : Finset (Fin n × Fin n)}
    (hs : Filled r s) (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) (hx : x ∉ s)
    (h : HasRotation r x a b) : Filled r (insert x s) := by
  have spread {i j k : Fin n × Fin n} (hi : i ∈ s) (hj : j ∈ s) (hk : k ∈ s)
      (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hrot : HasRotation r x i j) :
      HasRotation r x i k := by
    obtain ⟨p, _, hp⟩ := (hs i hi k hk j hj hik hij hjk.symm).short
    have hxi : x ≠ i := fun h => hx (h ▸ hi)
    have hxj : x ≠ j := fun h => hx (h ▸ hj)
    have hxk : x ≠ k := fun h => hx (h ▸ hk)
    have heq : rotation i k j j = i := by
      simp [rotation, Equiv.Perm.mul_apply]
    have hmove := hrot.conj p
    rw [hp, rotation_fixed hxi hxk hxj, rotation_first hik hij, heq] at hmove
    exact hmove.flip
  have join (i : Fin n × Fin n) (hi : i ∈ s) (j : Fin n × Fin n) (hj : j ∈ s) (hij : i ≠ j) :
      HasRotation r x i j := by
    by_cases hia : i = a
    · subst i
      by_cases hjb : j = b
      · simpa [hjb] using h
      · exact spread ha hb hj hab hij (Ne.symm hjb) h
    · have hxi : HasRotation r x i a := by
        by_cases hib : i = b
        · simpa [hib] using h.flip
        · exact (spread ha hb hi hab (Ne.symm hia) (Ne.symm hib) h).flip
      by_cases hja : j = a
      · simpa [hja] using hxi
      · exact spread hi ha hj hia hij (Ne.symm hja) hxi
  intro i hi j hj k hk hij hik hjk
  rcases Finset.mem_insert.mp hi with rfl | hi'
  · exact join j ((Finset.mem_insert.mp hj).resolve_left hij.symm) k
      ((Finset.mem_insert.mp hk).resolve_left hik.symm) hjk
  · rcases Finset.mem_insert.mp hj with rfl | hj'
    · exact (join i hi' k ((Finset.mem_insert.mp hk).resolve_left hjk.symm) hik).swap_first
    · rcases Finset.mem_insert.mp hk with rfl | hk'
      · exact (join i hi' j hj' hij).cycle
      · exact hs i hi' j hj' k hk' hij hik hjk

private theorem fill_join {n : ℕ} {r x a b : Fin n × Fin n} {s : Finset (Fin n × Fin n)}
    (hs : Filled r s) (hcard : 2 < s.card) (hx : x ∈ s)
    (hxa : x ≠ a) (hxb : x ≠ b) (hab : a ≠ b) (h : HasRotation r x a b) :
    Filled r (insert b (insert a s)) := by
  by_cases ha : a ∈ s
  · rw [Finset.insert_eq_of_mem ha]
    by_cases hb : b ∈ s
    · simpa only [Finset.insert_eq_of_mem hb] using hs
    · exact fill_insert hs hx ha hxa hb h.cycle.cycle
  · by_cases hb : b ∈ s
    · have hmem : b ∈ insert a s := Finset.mem_insert_of_mem hb
      rw [Finset.insert_eq_of_mem hmem]
      exact fill_insert hs hb hx hxb.symm ha h.cycle
    · have herase : 1 < (s.erase x).card := by
        rw [Finset.card_erase_of_mem hx]
        omega
      obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp herase
      obtain ⟨hux, hu⟩ := Finset.mem_erase.mp hu
      obtain ⟨hvx, hv⟩ := Finset.mem_erase.mp hv
      have hua : u ≠ a := fun e => ha (e ▸ hu)
      have hub : u ≠ b := fun e => hb (e ▸ hu)
      have hva : v ≠ a := fun e => ha (e ▸ hv)
      have hvb : v ≠ b := fun e => hb (e ▸ hv)
      obtain ⟨p, _, hp⟩ := h.short
      have hnew := (hs x hx u hu v hv hux.symm hvx.symm huv).conj p
      rw [hp, rotation_first hxa hxb, rotation_fixed hux hua hub,
        rotation_fixed hvx hva hvb] at hnew
      exact fill_insert (fill_insert hs hu hv huv ha hnew) (Finset.mem_insert_of_mem hx)
        (Finset.mem_insert_self _ _) hxa (fun h => (Finset.mem_insert.mp h).elim hab.symm hb)
        h.cycle.cycle

private abbrev cell {n : ℕ} (i j : ℕ) (hi : i < n) (hj : j < n) : Fin n × Fin n :=
  (⟨i, hi⟩, ⟨j, hj⟩)

private abbrev squareTopRight {n : ℕ} (i j : ℕ) (hi : i + 1 < n) (hj : j + 1 < n) :
    Fin n × Fin n := cell i (j + 1) (by omega) hj

private abbrev squareBottomRight {n : ℕ} (i j : ℕ) (hi : i + 1 < n) (hj : j + 1 < n) :
    Fin n × Fin n := cell (i + 1) (j + 1) hi hj

private abbrev squareBottomLeft {n : ℕ} (i j : ℕ) (hi : i + 1 < n) (hj : j + 1 < n) :
    Fin n × Fin n := cell (i + 1) j hi (by omega)

private theorem square_rotation {n : ℕ} (hn : 0 < n) (i j : ℕ)
    (hi : i + 1 < n) (hj : j + 1 < n) :
    HasRotation (corner hn) (squareTopRight i j hi hj) (squareBottomRight i j hi hj)
      (squareBottomLeft i j hi hj) := by
  let u : Fin n × Fin n := cell i j (by omega) (by omega)
  let a := squareTopRight i j hi hj
  let b := squareBottomRight i j hi hj
  let c := squareBottomLeft i j hi hj
  have hua : u ≠ a := by
    intro h
    have := congrArg (fun x : Fin n × Fin n => x.2.val) h
    change j = j + 1 at this
    omega
  have hub : u ≠ b := by
    intro h
    have := congrArg (fun x : Fin n × Fin n => x.1.val) h
    change i = i + 1 at this
    omega
  have huc : u ≠ c := by
    intro h
    have := congrArg (fun x : Fin n × Fin n => x.1.val) h
    change i = i + 1 at this
    omega
  have hab : a ≠ b := by
    intro h
    have := congrArg (fun x : Fin n × Fin n => x.1.val) h
    change i = i + 1 at this
    omega
  have hac : a ≠ c := by
    intro h
    have := congrArg (fun x : Fin n × Fin n => x.1.val) h
    change i = i + 1 at this
    omega
  have hbc : b ≠ c := by
    intro h
    have := congrArg (fun x : Fin n × Fin n => x.2.val) h
    change j + 1 = j at this
    omega
  have e₁ : (grid n).Adj u a := boxProd_adj_right.mpr (pathGraph_adj.mpr (Or.inl rfl))
  have e₂ : (grid n).Adj a b := boxProd_adj_left.mpr (pathGraph_adj.mpr (Or.inl rfl))
  have e₃ : (grid n).Adj b c := boxProd_adj_right.mpr (pathGraph_adj.mpr (Or.inr rfl))
  have e₄ : (grid n).Adj c u := boxProd_adj_left.mpr (pathGraph_adj.mpr (Or.inr rfl))
  let q : (grid n).Walk u u := .cons e₁ (.cons e₂ (.cons e₃ (.cons e₄ .nil)))
  have he : pullback q = rotation a b c := by
    apply Equiv.ext
    intro x
    by_cases h₁ : x = u
    · subst x
      simp [q, pullback, rotation, Equiv.Perm.mul_apply, Equiv.swap_apply_def,
        hua, hub, huc]
    by_cases h₂ : x = a
    · subst x
      simp [q, pullback, rotation, Equiv.Perm.mul_apply, Equiv.swap_apply_def,
        hua, hub, hab, hac, Ne.symm]
    by_cases h₃ : x = b
    · subst x
      simp [q, pullback, rotation, Equiv.Perm.mul_apply, Equiv.swap_apply_def,
        hub, huc, hac, hbc, Ne.symm]
    by_cases h₄ : x = c
    · subst x
      simp [q, pullback, rotation, Equiv.Perm.mul_apply, Equiv.swap_apply_def,
        hua, hub, huc]
    simp [q, pullback, rotation, Equiv.Perm.mul_apply, Equiv.swap_apply_def,
      h₁, h₂, h₃, h₄]
  obtain ⟨p, hlen, hs⟩ := corner_walk hn u
  have ha : a ∉ p.support := by
    intro hm
    rcases hs a hm with ⟨_, h⟩ | ⟨h, _⟩
    · change j + 1 ≤ j at h
      omega
    · have he := congrArg Fin.val h
      change j + 1 = j at he
      omega
  have hb : b ∉ p.support := by
    intro hm
    rcases hs b hm with ⟨h, _⟩ | ⟨_, h⟩
    · change i + 1 = 0 at h
      omega
    · change i + 1 ≤ i at h
      omega
  have hc : c ∉ p.support := by
    intro hm
    rcases hs c hm with ⟨h, _⟩ | ⟨_, h⟩
    · change i + 1 = 0 at h
      omega
    · change i + 1 ≤ i at h
      omega
  refine ⟨a, b, c, (p.append q).append p.reverse, .nil, hab, hac, hbc, ?_, ?_, rfl, rfl, rfl⟩
  · simp only [Walk.length_append, Walk.length_reverse, hlen]
    change i + j + 4 + (i + j) ≤ 4 * n + 4
    omega
  · rw [pullback_append, pullback_append, pullback_reverse, he, rotation_conj,
      pullback_fixed p ha, pullback_fixed p hb, pullback_fixed p hc]

private theorem square_distinct {n : ℕ} (i j : ℕ) (hi : i + 1 < n) (hj : j + 1 < n) :
    squareTopRight i j hi hj ≠ squareBottomRight i j hi hj ∧
    squareTopRight i j hi hj ≠ squareBottomLeft i j hi hj ∧
    squareBottomRight i j hi hj ≠ squareBottomLeft i j hi hj := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h := congrArg (fun x : Fin n × Fin n => x.1.val) h
    change i = i + 1 at h
    omega
  · intro h
    have h := congrArg (fun x : Fin n × Fin n => x.1.val) h
    change i = i + 1 at h
    omega
  · intro h
    have h := congrArg (fun x : Fin n × Fin n => x.2.val) h
    change j + 1 = j at h
    omega

/-- Square rotations generate all rotations of three cells other than the corner. -/
private theorem all_rotations {n : ℕ} (hn : 0 < n) (h₂ : 2 ≤ n) :
    Filled (corner hn) (Finset.univ.erase (corner hn)) := by
  classical
  let a := squareTopRight 0 0 (by omega) (by omega : 0 + 1 < n)
  let b := squareBottomRight 0 0 (by omega) (by omega : 0 + 1 < n)
  let c := squareBottomLeft 0 0 (by omega) (by omega : 0 + 1 < n)
  let candidates := (Finset.univ : Finset (Finset (Fin n × Fin n))).filter fun s =>
    a ∈ s ∧ b ∈ s ∧ c ∈ s ∧ 2 < s.card ∧ Filled (corner hn) s
  have hinit : ({a, b, c} : Finset (Fin n × Fin n)) ∈ candidates := by
    obtain ⟨hab, hac, hbc⟩ := square_distinct 0 0 (by omega) (by omega : 0 + 1 < n)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, by simp, by simp, ?_, ?_⟩
    · exact Finset.two_lt_card.mpr ⟨a, by simp, b, by simp, c, by simp, hab, hac, hbc⟩
    · exact fill_three (square_rotation hn 0 0 (by omega) (by omega))
  obtain ⟨s, hS, hmax⟩ := Finset.exists_max_image candidates Finset.card ⟨_, hinit⟩
  obtain ⟨ha, hb, hc, hcard, hfill⟩ := (Finset.mem_filter.mp hS).2
  have close {x y z : Fin n × Fin n} (hx : x ∈ s) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
      (hrot : HasRotation (corner hn) x y z) : y ∈ s ∧ z ∈ s := by
    let t := insert z (insert y s)
    have hst : s ⊆ t := fun _ h => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)
    have ht : t ∈ candidates := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hst ha, hst hb, hst hc, hcard.trans_le (Finset.card_le_card hst),
        fill_join hfill hcard hx hxy hxz hyz hrot⟩
    have he := Finset.eq_of_subset_of_card_le hst (hmax t ht)
    rw [he]
    exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), Finset.mem_insert_self _ _⟩
  have squares (d : ℕ) : ∀ i j (hi : i + 1 < n) (hj : j + 1 < n), i + j = d →
      squareTopRight i j hi hj ∈ s ∧ squareBottomRight i j hi hj ∈ s ∧
        squareBottomLeft i j hi hj ∈ s := by
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro i j hi hj hd
      obtain ⟨h₁, h₂, h₃⟩ := square_distinct i j hi hj
      have hrot := square_rotation hn i j hi hj
      cases j with
      | zero =>
        cases i with
        | zero => exact ⟨ha, hb, hc⟩
        | succ i =>
          have hm := (ih (i + 0) (by omega) i 0 (by omega) hj rfl).2.1
          obtain ⟨hb', hc'⟩ := close hm h₁ h₂ h₃ hrot
          exact ⟨hm, hb', hc'⟩
      | succ j =>
        have hm := (ih (i + j) (by omega) i j hi (by omega) rfl).2.1
        obtain ⟨ha', hb'⟩ := close hm h₂.symm h₃.symm h₁ hrot.cycle.cycle
        exact ⟨ha', hb', hm⟩
  have covers : ∀ x : Fin n × Fin n, x ≠ corner hn → x ∈ s := by
    rintro ⟨i, j⟩ h
    have hi := i.isLt
    have hj := j.isLt
    by_cases his : i.val + 1 < n
    · by_cases hjz : j.val = 0
      · have hiz : i.val ≠ 0 := by
          intro hz
          exact h (Prod.ext (Fin.ext hz) (Fin.ext hjz))
        have hip : i.val - 1 + 1 < n := by omega
        have hjp : 0 + 1 < n := by omega
        have he : squareBottomLeft (i.val - 1) 0 hip hjp = (i, j) :=
          Prod.ext (Fin.ext (by change i.val - 1 + 1 = i.val; omega)) (Fin.ext hjz.symm)
        rw [← he]
        exact (squares _ _ _ hip hjp rfl).2.2
      · have hjp : j.val - 1 + 1 < n := by omega
        have he : squareTopRight i.val (j.val - 1) his hjp = (i, j) :=
          Prod.ext rfl (Fin.ext (by change j.val - 1 + 1 = j.val; omega))
        rw [← he]
        exact (squares _ _ _ his hjp rfl).1
    · have hip : i.val - 1 + 1 < n := by omega
      by_cases hjz : j.val = 0
      · have hjp : 0 + 1 < n := by omega
        have he : squareBottomLeft (i.val - 1) 0 hip hjp = (i, j) :=
          Prod.ext (Fin.ext (by change i.val - 1 + 1 = i.val; omega)) (Fin.ext hjz.symm)
        rw [← he]
        exact (squares _ _ _ hip hjp rfl).2.2
      · have hjp : j.val - 1 + 1 < n := by omega
        have he : squareBottomRight (i.val - 1) (j.val - 1) hip hjp = (i, j) :=
          Prod.ext (Fin.ext (by change i.val - 1 + 1 = i.val; omega))
            (Fin.ext (by change j.val - 1 + 1 = j.val; omega))
        rw [← he]
        exact (squares _ _ _ hip hjp rfl).2.1
  intro x hx y hy z hz
  exact hfill x (covers x (Finset.mem_erase.mp hx).1) y (covers y (Finset.mem_erase.mp hy).1)
    z (covers z (Finset.mem_erase.mp hz).1)

/-- The bound for one rotated triple includes an outward and a return walk. -/
private def rotationBound (n : ℕ) : ℕ := 2 * n ^ 8 + (4 * n + 4)

/-- Every even permutation fixing the corner can be performed using a bounded number of moves. -/
private theorem even_walk {n : ℕ} {r : Fin n × Fin n}
    (hfill : Filled r (Finset.univ.erase r)) (p : Equiv.Perm (Fin n × Fin n))
    (hroot : p r = r) (heven : Equiv.Perm.sign p = 1) :
    ∃ w : (grid n).Walk r r, w.length ≤ p.support.card * rotationBound n ∧ pullback w = p := by
  suffices h : ∀ k (p : Equiv.Perm (Fin n × Fin n)), p.support.card = k → p r = r →
      Equiv.Perm.sign p = 1 →
      ∃ w : (grid n).Walk r r, w.length ≤ p.support.card * rotationBound n ∧ pullback w = p from
    h _ p rfl hroot heven
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro p hk hroot heven
    by_cases hp : p = 1
    · subst p
      exact ⟨.nil, by simp, rfl⟩
    have hcard : 2 < p.support.card := by
      have h₂ := Equiv.Perm.two_le_card_support_of_ne_one hp
      by_contra h
      have he : p.support.card = 2 := by omega
      have hsign := (Equiv.Perm.card_support_eq_two.mp he).sign_eq
      exact (by decide : (-1 : ℤˣ) ≠ 1) (hsign.symm.trans heven)
    obtain ⟨x, hx, _, _, _, _, _, _, _⟩ := Finset.two_lt_card.mp hcard
    let y := p x
    have hy : y ∈ p.support := Equiv.Perm.apply_mem_support.mpr hx
    have hxy : x ≠ y := (Equiv.Perm.mem_support.mp hx).symm
    have hye : y ∈ p.support.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
    have hpos : 0 < ((p.support.erase x).erase y).card := by
      rw [Finset.card_erase_of_mem hye, Finset.card_erase_of_mem hx]
      omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
    obtain ⟨hzy, hzx, hz⟩ := by
      simpa only [Finset.mem_erase, and_assoc] using hz
    have notRoot {z} (hz : z ∈ p.support) : z ≠ r := by
      rintro rfl
      exact (Equiv.Perm.mem_support.mp hz) hroot
    have mem {z} (hz : z ∈ p.support) : z ∈ Finset.univ.erase r := by
      simp [notRoot hz]
    obtain ⟨q, hq, hqperm⟩ := (hfill y (mem hy) x (mem hx) z (mem hz)
      hxy.symm hzy.symm hzx.symm).short
    let p' := rotation y x z * p
    have hsign : Equiv.Perm.sign p' = 1 := by
      simp [p', rotation, Equiv.Perm.sign_swap hxy.symm, Equiv.Perm.sign_swap hzx.symm, heven]
    have hfix : p' r = r := by
      simp [p', Equiv.Perm.mul_apply, hroot,
        rotation_fixed (notRoot hy).symm (notRoot hx).symm (notRoot hz).symm]
    have hsub : p'.support ⊆ p.support := by
      intro u hu
      by_contra h
      have hfixu : p u = u := by simpa [Equiv.Perm.mem_support] using h
      have ne {v} (hv : v ∈ p.support) : u ≠ v := fun e => h (e ▸ hv)
      exact (Equiv.Perm.mem_support.mp hu) (by
        simp [p', Equiv.Perm.mul_apply, hfixu, rotation_fixed (ne hy) (ne hx) (ne hz)])
    have hstrict : p'.support.card < p.support.card := by
      refine Finset.card_lt_card ⟨hsub, fun h => ?_⟩
      have hxm := h hx
      exact (Equiv.Perm.mem_support.mp hxm) (by
        change rotation y x z y = x
        exact rotation_first hxy.symm hzy.symm)
    obtain ⟨w, hw, hwperm⟩ := ih _ (hstrict.trans_eq hk) p' rfl hfix hsign
    refine ⟨q.reverse.append w, ?_, ?_⟩
    · rw [Walk.length_append, Walk.length_reverse]
      calc
        q.length + w.length ≤ rotationBound n + p'.support.card * rotationBound n :=
          Nat.add_le_add hq hw
        _ = (p'.support.card + 1) * rotationBound n := by simp [Nat.add_mul, Nat.add_comm]
        _ ≤ p.support.card * rotationBound n := Nat.mul_le_mul_right _ hstrict
    · rw [pullback_append, pullback_reverse, hqperm, hwperm]
      simp [p']

private def moveBound (n : ℕ) : ℕ := n * n * rotationBound n + 4 * n

/-- Replace a walk by one with the same total permutation and polynomial length. -/
private theorem shorten_walk {n : ℕ} (hn : 1 ≤ n) {u v : Fin n × Fin n} (p : (grid n).Walk u v) :
    ∃ q : (grid n).Walk u v, q.length ≤ moveBound n ∧ pullback q = pullback p := by
  by_cases h₂ : 2 ≤ n
  · obtain ⟨a, ha, _⟩ := corner_walk hn u
    obtain ⟨b, hb, _⟩ := corner_walk hn v
    let w := (a.append p).append b.reverse
    obtain ⟨w', hwlen, hw⟩ :=
      even_walk (all_rotations hn h₂) (pullback w) (pullback_hole w) (pullback_loop_even w)
    have hs : (pullback w).support.card ≤ n * n := by
      simpa using (Finset.card_le_univ (pullback w).support)
    have hl := hwlen.trans (Nat.mul_le_mul_right (rotationBound n) hs)
    refine ⟨(a.reverse.append w').append b, ?_, ?_⟩
    · simp only [moveBound, Walk.length_append, Walk.length_reverse, ha, hb]
      have := u.1.isLt
      have := u.2.isLt
      have := v.1.isLt
      have := v.2.isLt
      omega
    · simp only [pullback_append, pullback_reverse, hw, w]
      group
  · have h : n = 1 := by omega
    subst n
    have hp : p.length = 0 := Walk.length_eq_zero_iff.mpr p.nil_of_subsingleton
    exact ⟨p, by simp [hp], rfl⟩

/-- A feasible well-formed pair has a trace within both the budget and the board-size bound. -/
private theorem short_steps {i : NPuzzleShortestSolutionInstance} (hw : WellFormed i)
    (hf : NPuzzleShortestSolutionFeasible i) :
    ∃ m ≤ i.2.2.2, m ≤ moveBound i.1 ∧
      Steps i.1 m (config i.1 i.2.1) (config i.1 i.2.2.1) := by
  obtain ⟨m, hk, hf⟩ := hf
  have hs := steps_iff.mpr hf
  by_cases h : m ≤ moveBound i.1
  · exact ⟨m, hk, h, hs⟩
  obtain ⟨hlen, hc⟩ := flatConfig_eq_config hw.2.1 hw.2.2.1
  have hi := (start_properties hlen hw.2.2.2.1).1
  rw [hc] at hi
  have hpos : 0 < i.1 * i.1 := Nat.mul_pos hw.1 hw.1
  have hz : 0 ∈ i.2.1.flatten := hw.2.2.2.1.mem_iff.mpr (List.mem_range.mpr hpos)
  rw [← boardList_flatConfig hlen, hc] at hz
  obtain ⟨j, hj⟩ := List.mem_ofFn.mp hz
  have hzero : config i.1 i.2.1 (cellIndex.symm j) = 0 := hj
  obtain ⟨v, p, hp, hperm⟩ := walk_of_steps hs hi hzero
  obtain ⟨q, hqlen, hqperm⟩ := shorten_walk hw.1 p
  have hsteps := steps_of_walk q hzero
  rw [hqperm, ← hperm] at hsteps
  exact ⟨q.length, (hqlen.trans (Nat.le_of_lt (Nat.lt_of_not_ge h))).trans hk, hqlen, hsteps⟩

private theorem moveBound_mono : Monotone moveBound := by
  intro a b h
  unfold moveBound rotationBound
  gcongr

private theorem side_le_input {x : Bits} {i : NPuzzleShortestSolutionInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) : i.1 ≤ x.length :=
  hw.2.1 ▸ (decoded_middle_list_length_le hx : i.2.1.length ≤ x.length)

/-- **(n²−1)-PUZZLE SHORTEST SOLUTION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem nPuzzleShortestSolution_mem_NP :
    nPuzzleShortestSolutionDec ∈ Cslib.Complexity.NP
    := by
  let X : Polynomial ℕ := Polynomial.X
  let p : Polynomial ℕ :=
    (X * X * (2 * X ^ 8 + (4 * X + 4)) + 4 * X) * (61 * (X * X + X + 1) ^ 2)
  refine ⟨p, verify, polyVerify, fun x => ?_⟩
  constructor
  · intro h
    cases hx : bitDecode (α := NPuzzleShortestSolutionInstance) x with
    | none => simp [nPuzzleShortestSolutionDec, hx] at h
    | some i =>
      have hy : WellFormed i ∧ NPuzzleShortestSolutionFeasible i := by
        simpa only [nPuzzleShortestSolutionDec, hx, decide_eq_true_eq] using h
      obtain ⟨m, hk, hshort, hs⟩ := short_steps hy.1 hy.2
      obtain ⟨w, hlen, hv⟩ := verifier_complete hx hy.1 hk hs
      refine ⟨w, ?_, hv⟩
      have hm := hshort.trans (moveBound_mono (side_le_input hx hy.1))
      have heval : p.eval x.length =
          moveBound x.length * (61 * (x.length * x.length + x.length + 1) ^ 2) := by
        simp [p, X, moveBound, rotationBound]
      rw [heval]
      exact hlen.trans (Nat.mul_le_mul_right _ hm)
  · rintro ⟨w, _, hw⟩
    exact verifier_sound hw

end MetaMathlibExt.Complexity.NPComplete.NPuzzleShortestSolution
