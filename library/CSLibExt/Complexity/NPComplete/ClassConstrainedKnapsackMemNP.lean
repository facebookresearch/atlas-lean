/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ClassConstrainedKnapsackDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.PartitionSizes
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.SSVerifierSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Ring

/-!
# CLASS-CONSTRAINED KNAPSACK belongs to NP

The certificate gives the quantities twice, by row and by column. Checking the transpose
uses a column number on each column; checking that these numbers enumerate the columns
in order takes a comparison of adjacent numbers. A nonzero quantity spends one compartment,
so no separate Boolean matrix is needed. The totals are supplied and checked in binary.

The verifier uses the raw frames of the input and certificate. The frame comparisons and
lookups work on any successful decoding. Only the SUBSET-SUM verifier needs canonical
summands and targets. We check both decoders separately to reject malformed bit strings.

If the input has `n` bits, each dimension is at most `n`. The binary size of the total
supply is at most `3 * n`, also for noncanonical input. This bounds the size of every
quantity and subtotal in the constructed certificate, whose length including framing is
at most `36 * (n + 1) ^ 3` bits.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ClassConstrainedKnapsack

open BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan FrameMap
open Cslib.Complexity.FramedCNF Cslib.Complexity.Karp
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap bitEncode_cons delimit_eq)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyFromRaw)
open IsPolyTime (combine)

/-! ### Scans of the quantity and index lists -/

variable {A B : Type} [BitstringEncoding A] [BitstringEncoding B]

-- Project the volume, row total or column index from every entry in a framed list.
private def firsts := frameMap (cutStep true false) (fun _ => []) (some false)

private theorem firsts_decode {s : Bits} {xs : List (A × B)} (h : bitDecode s = some xs) :
    bitDecode (firsts s) = some (xs.map Prod.fst) := by
  change (undelimitBlocks s).bind (List.mapM bitDecode) = some xs at h
  obtain ⟨ps, hp, hm⟩ := Option.bind_eq_some_iff.mp h
  have e : firsts s = ((ps.map firstFrame).map delimit).flatten := by
    rw [blocks_decode_sound hp, firsts, frameMap_frames, ← firstFrame_eq, List.map_map]
    rfl
  change (undelimitBlocks (firsts s)).bind (List.mapM bitDecode) = _
  rw [e, undelimitBlocks_flatten_delimit, Option.bind_some, List.mapM_eq_some_iff_forall₂,
    List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact (List.mapM_eq_some_iff_forall₂.mp hm).imp fun _ _ ha => (decode_pair_fields ha).1

private def occupied (q : ℕ) := (decide (q ≠ 0)).toNat

/-- Produce canonical summands for a volume or a compartment count. In count mode each
nonempty payload contributes one; otherwise a trailing false bit needs a high one bit.

Source: the closing bits for volume follow `normList` in
`CSLibExt.Complexity.NPComplete.EnvyFreeAllocation.Membership`. -/
private def summands (count : Bool) : Bits → Bits :=
  if count then
    blocks [] (fun _ => []) (fun b => if b.isNone then [false] else [true, true, false])
  else
    blocks [] (fun b => [true, b])
      (fun b => if b = some false then [true, true, false] else [false])

private theorem summands_eq (count : Bool) {s : Bits} {xs : List ℕ} (h : bitDecode s = some xs) :
    summands count s = bitEncode (xs.map (if count then occupied else id)) := by
  rw [decode_list_nat] at h
  obtain ⟨ps, hp, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [blocks_decode_sound hp]
  clear h hp
  induction ps with
  | nil => cases count <;> simp [summands] <;> rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.flatten_cons, bitEncode_cons, ← ih]
    cases count with
    | false =>
      simp only [summands, Bool.false_eq_true, ↓reduceIte, blocks_frame, List.nil_append, id,
        BinaryNatEncoding.bitEncode_nat, ← normalizeNat_eq_encode_decode, normalizeNat]
      split <;> simp [delimit_eq]
    | true =>
      have nils : p.flatMap (fun _ => ([] : Bits)) = [] := by simp
      simp only [summands, ↓reduceIte, blocks_frame, List.nil_append, nils]
      by_cases hp : p = []
      · subst p; rfl
      · have hn := mt (decodeNat_eq_zero_iff p).mp hp
        rw [occupied, ite_eq_right (by simpa using hp), decide_eq_true hn]
        rfl

/-- Check a total with the SUBSET-SUM verifier, selecting every summand.

Source: the all-true mask follows `sumRaw` in
`CSLibExt.Complexity.NPComplete.KFacilityLocationMemNP`. -/
private def checkTotal (count : Bool) (s target : Bits) : Bool :=
  SSVerify.ssCheck (delimit (normalizeNat target) ++ summands count s) (frameMarks s)

private theorem polyCheckTotal (count : Bool) {u v : Bits → Bits}
    (hu : IsPolyTime u) (hv : IsPolyTime v) : IsPolyTime fun s => checkTotal count (u s) (v s) := by
  have hs : IsPolyTime (summands count) := by cases count <;> exact polyBlocks _ _ _
  have hm : IsPolyTime frameMarks := polyScan _ _ _
  exact (polyPair (polyPack (hv.comp NormalizeMachine.isPolyTime_normalizeNat) (hu.comp hs))
    (hu.comp hm)).comp isPolyTime_ssCheck

private theorem checkTotal_iff (count : Bool) {s : Bits} {xs : List ℕ} (h : bitDecode s = some xs)
    (target : Bits) : checkTotal count s target = true ↔
      (xs.map (if count then occupied else id)).sum = decodeNat target := by
  let ys := xs.map (if count then occupied else id)
  have em : frameMarks s = List.replicate ys.length true := by
    rw [decode_list_nat] at h
    obtain ⟨ps, hp, he⟩ := Option.map_eq_some_iff.mp h
    rw [blocks_decode_sound hp, frameMarks_frames]
    simp [ys, ← he]
  rw [checkTotal, summands_eq count h, em, normalizeNat_eq_encode_decode, bitEncode_eq_flatMap]
  exact (SSVerify.ssCheck_encode ys (decodeNat target) (List.replicate ys.length true)).trans
    (by rw [Cslib.Complexity.SSVerifierSum.pick_all _ _ le_rfl])

-- A strictly increasing list of m indices followed by m cannot skip an index.
private def checkIndices (tags m : Bits) : Bool :=
  frameCountEq m tags && all2 (fun _ a b => decide (decodeNat a < decodeNat b)) [] tags
    (afterFrame (tags ++ delimit m))

private theorem polyCheckIndices {u v : Bits → Bits} (hu : IsPolyTime u) (hv : IsPolyTime v) :
    IsPolyTime fun s => checkIndices (u s) (v s) :=
  combine Bool.and (polyFrameCountEq hv hu) (polyAll2
    (P := fun _ a b => decide (decodeNat a < decodeNat b))
    (polyNatLt (polyAfterFrame.comp polyFirstFrame) (polyAfterFrame.comp polyAfterFrame))
    (polyConst []) hu ((polyAppend hu (hv.comp polyDelimit)).comp polyAfterFrame))

private theorem checkIndices_iff {s : Bits} {tags : List ℕ} (h : bitDecode s = some tags)
    (m : Bits) : checkIndices s m = true ↔ tags = List.range (decodeNat m) := by
  have tail : bitDecode (afterFrame (s ++ delimit m)) = some (tags ++ [decodeNat m]).tail := by
    rw [decode_list_nat] at h ⊢
    obtain ⟨ps, hp, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [blocks_decode_sound hp]
    have e : (ps.map delimit).flatten ++ delimit m = ((ps ++ [m]).map delimit).flatten := by simp
    rw [e, ← List.map_singleton (f := decodeNat), ← List.map_append]
    generalize ps ++ [m] = l
    cases l with
    | nil => rfl
    | cons a as => simp only [List.map_cons, List.flatten_cons, afterFrame_delimit, List.tail_cons,
        undelimitBlocks_flatten_delimit, Option.map_some]
  have chain : List.IsChain (· < ·) (tags ++ [decodeNat m]) ↔
      List.Forall₂ (· < ·) tags (tags ++ [decodeNat m]).tail := by simp [List.isChain_iff_forall₂]
  rw [checkIndices, Bool.and_eq_true, frameCountEq_decode h, decide_eq_true_eq,
    all2_decode h tail (Q := fun a b => decide (a < b)) (fun _ _ _ _ ha hb => by
      rw [Option.some.inj ha, Option.some.inj hb])]
  have ord : tags.length = decodeNat m ∧ List.IsChain (· < ·) (tags ++ [decodeNat m]) ↔
      tags = List.range (decodeNat m) := by
    rw [List.isChain_iff_pairwise]
    constructor
    · rintro ⟨hlen, hlt⟩
      obtain ⟨hs, -, hb⟩ := List.pairwise_append.mp hlt
      have sub : tags ⊆ List.range (decodeNat m) :=
        fun a ha => List.mem_range.mpr (hb a ha _ (by simp))
      have perm := (hs.nodup.subperm sub).perm_of_length_le (by simp [hlen])
      exact hs.eq_of_mem_iff List.pairwise_lt_range fun _ => perm.mem_iff
    · intro he
      rw [he, List.length_range, ← List.range_succ]
      exact ⟨rfl, List.pairwise_lt_range⟩
  rw [← ord, chain]
  simp [List.forall₂_iff_zip, List.all_eq_true]

/-! ### The certificate relation -/

-- Total and quantities for one class; index, volume used, compartments used and quantities
-- for one knapsack. The three scalars are the column count, total supply and packed amount.
private abbrev Row := ℕ × List ℕ
private abbrev Column := ℕ × ℕ × ℕ × List ℕ
private abbrev Packing := ℕ × ℕ × ℕ × List Row × List Column

private def RowFits (m u : ℕ) (r : Row) : Prop :=
  r.2.length = m ∧ r.2.sum = r.1 ∧ r.1 ≤ u

private def ColumnFits (rows : List Row) (b : ℕ × ℕ) (c : Column) : Prop :=
  c.2.2.2.sum = c.2.1 ∧ c.2.1 ≤ b.1 ∧
    (c.2.2.2.map occupied).sum = c.2.2.1 ∧ c.2.2.1 ≤ b.2 ∧
    List.Forall₂ (fun r q => r.2.getD c.1 0 = q) rows c.2.2.2

private def Valid (i : ClassConstrainedKnapsackInstance) (m total packed : ℕ)
    (rows : List Row) (cols : List Column) : Prop :=
  0 < i.2.2 ∧ i.1.sum = total ∧ (i.2.1.map Prod.fst).sum = total ∧
    i.2.2 ≤ packed ∧ (rows.map Prod.fst).sum = packed ∧
    i.2.1.length = m ∧ cols.map Prod.fst = List.range m ∧
    List.Forall₂ (RowFits m) i.1 rows ∧ List.Forall₂ (ColumnFits rows) i.2.1 cols

private def Accept (z : ClassConstrainedKnapsackInstance × Packing) : Prop :=
  Valid z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2

/-! ### Checking the raw fields -/

private def checkRow (m u r : Bits) : Bool :=
  frameCountEq m (afterFrame r) && (checkTotal false (afterFrame r) (firstFrame r) &&
    !decide (decodeNat u < decodeNat (firstFrame r)))

private def checkEntry (j r v : Bits) : Bool :=
  decide (decodeNat (frameAt j (afterFrame r)) = decodeNat v)

private def checkColumn (rows b c : Bits) : Bool :=
  let volume := firstFrame (afterFrame c)
  let used := firstFrame (afterFrame (afterFrame c))
  let qs := afterFrame (afterFrame (afterFrame c))
  checkTotal false qs volume && (!decide (decodeNat (firstFrame b) < decodeNat volume) &&
    (checkTotal true qs used && (!decide (decodeNat (afterFrame b) < decodeNat used) &&
      all2 checkEntry (firstFrame c) rows qs)))

private def checkPacking (x w : Bits) : Bool :=
  let bins := firstFrame (afterFrame x)
  let target := afterFrame (afterFrame x)
  let m := firstFrame w
  let total := firstFrame (afterFrame w)
  let packed := firstFrame (afterFrame (afterFrame w))
  let tables := afterFrame (afterFrame (afterFrame w))
  let rows := firstFrame tables
  let cols := afterFrame tables
  let balanced := checkTotal false (firstFrame x) total && checkTotal false (firsts bins) total
  let enough :=
    !decide (decodeNat packed < decodeNat target) && checkTotal false (firsts rows) packed
  let indexed := frameCountEq m bins && checkIndices (firsts cols) m
  let fits := all2 checkRow m (firstFrame x) rows && all2 checkColumn rows bins cols
  decide (0 < decodeNat target) && balanced && enough && indexed && fits

private theorem polyCheckRow : IsPolyTime fun s => checkRow (firstFrame s)
    (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
  have r := polyAfterFrame.comp polyAfterFrame
  exact combine Bool.and (polyFrameCountEq polyFirstFrame (r.comp polyAfterFrame)) <|
    combine Bool.and (polyCheckTotal false (r.comp polyAfterFrame) (r.comp polyFirstFrame))
      (polyNotB (polyNatLt (polyAfterFrame.comp polyFirstFrame) (r.comp polyFirstFrame)))

private theorem polyCheckColumn : IsPolyTime fun s => checkColumn (firstFrame s)
    (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
  have b := polyAfterFrame.comp polyFirstFrame
  have c := polyAfterFrame.comp polyAfterFrame
  have volume := (c.comp polyAfterFrame).comp polyFirstFrame
  have rest := (c.comp polyAfterFrame).comp polyAfterFrame
  have used := rest.comp polyFirstFrame
  have qs := rest.comp polyAfterFrame
  have entry : IsPolyTime fun s => checkEntry (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyNatEq (polyFrameAt polyFirstFrame (b.comp polyAfterFrame)) c
  exact combine Bool.and (polyCheckTotal false qs volume) <|
    combine Bool.and (polyNotB (polyNatLt (b.comp polyFirstFrame) volume)) <|
    combine Bool.and (polyCheckTotal true qs used) <|
    combine Bool.and (polyNotB (polyNatLt (b.comp polyAfterFrame) used))
      (polyAll2 (P := checkEntry) entry (c.comp polyFirstFrame) polyFirstFrame qs)

private theorem polyCheckPacking {x w : Bits → Bits} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun s => checkPacking (x s) (w s) := by
  have proj : IsPolyTime firsts := polyFrameMap _ _ _
  have supply := hx.comp polyFirstFrame
  have bins := (hx.comp polyAfterFrame).comp polyFirstFrame
  have target := (hx.comp polyAfterFrame).comp polyAfterFrame
  have m := hw.comp polyFirstFrame
  have total := (hw.comp polyAfterFrame).comp polyFirstFrame
  have rest := (hw.comp polyAfterFrame).comp polyAfterFrame
  have packed := rest.comp polyFirstFrame
  have rows := (rest.comp polyAfterFrame).comp polyFirstFrame
  have cols := (rest.comp polyAfterFrame).comp polyAfterFrame
  have positive := polyNatLt (polyConst []) target
  have balanced := combine Bool.and (polyCheckTotal false supply total)
    (polyCheckTotal false (bins.comp proj) total)
  have enough := combine Bool.and (polyNotB (polyNatLt packed target))
    (polyCheckTotal false (rows.comp proj) packed)
  have indexed := combine Bool.and (polyFrameCountEq m bins) (polyCheckIndices (cols.comp proj) m)
  have fits := combine Bool.and (polyAll2 (P := checkRow) polyCheckRow m supply rows)
    (polyAll2 (P := checkColumn) polyCheckColumn rows bins cols)
  exact combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and positive balanced) enough) indexed) fits

private theorem checkRow_iff (m : Bits) {u r : Bits} {a : ℕ} {row : Row}
    (hu : bitDecode u = some a) (hr : bitDecode r = some row) :
    checkRow m u r = true ↔ RowFits (decodeNat m) a row := by
  obtain ⟨ht, hq⟩ := decode_pair_fields hr
  simp [checkRow, RowFits, frameCountEq_decode hq, checkTotal_iff false hq, Option.some.inj hu,
    Option.some.inj ht, ← Bool.not_eq_true]

private theorem checkColumn_iff {rows b c : Bits} {rs : List Row} {bin : ℕ × ℕ} {col : Column}
    (hr : bitDecode rows = some rs) (hb : bitDecode b = some bin) (hc : bitDecode c = some col) :
    checkColumn rows b c = true ↔ ColumnFits rs bin col := by
  obtain ⟨hv, hk⟩ := decode_pair_fields hb
  obtain ⟨hj, ht⟩ := decode_pair_fields hc
  obtain ⟨hvol, hu⟩ := decode_pair_fields ht
  obtain ⟨hused, hqs⟩ := decode_pair_fields hu
  have entries := all2_decode (P := checkEntry) (c := firstFrame c) hr hqs
    (Q := fun r v => decide (r.2.getD col.1 0 = v)) (fun r v row q hrow hq => by
      have hd := (decode_pair_fields hrow).2
      rw [decode_list_nat] at hd
      obtain ⟨ps, hp, he⟩ := Option.map_eq_some_iff.mp hd
      simp only [checkEntry, frameAt, hp, Option.some.inj hj, Option.some.inj hq, ← he]
      rw [← List.getD_map ps [] decodeNat]
      rfl)
  simp [checkColumn, ColumnFits, checkTotal_iff false hqs, checkTotal_iff true hqs, entries,
    Option.some.inj hv, Option.some.inj hk, Option.some.inj hvol, Option.some.inj hused,
    ← Bool.not_eq_true, List.forall₂_iff_zip, List.all_eq_true]

private theorem checkPacking_iff {x w : Bits} {i : ClassConstrainedKnapsackInstance} {p : Packing}
    (hx : bitDecode x = some i) (hw : bitDecode w = some p) :
    checkPacking x w = true ↔ Accept (i, p) := by
  classical
  obtain ⟨hs, hi⟩ := decode_pair_fields hx
  obtain ⟨hb, hk⟩ := decode_pair_fields hi
  obtain ⟨hm, ht⟩ := decode_pair_fields hw
  obtain ⟨htotal, hr⟩ := decode_pair_fields ht
  obtain ⟨hpacked, htables⟩ := decode_pair_fields hr
  obtain ⟨hrows, hcols⟩ := decode_pair_fields htables
  have rows := all2_decode (P := checkRow) (c := firstFrame w) hs hrows
    (Q := fun a row => decide (RowFits (decodeNat (firstFrame w)) a row))
    (fun _ _ _ _ hu hr => Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq, checkRow_iff _ hu hr]))
  have cols := all2_decode (P := checkColumn)
    (c := firstFrame (afterFrame (afterFrame (afterFrame w)))) hb hcols
    (Q := fun b col => decide (ColumnFits p.2.2.2.1 b col))
    (fun _ _ _ _ hb hc => Bool.eq_iff_iff.mpr (by
      rw [decide_eq_true_eq, checkColumn_iff hrows hb hc]))
  simp [checkPacking, Accept, Valid, rows, cols, frameCountEq_decode hb, and_assoc,
    checkIndices_iff (firsts_decode hcols), checkTotal_iff false hs,
    checkTotal_iff false (firsts_decode hb), checkTotal_iff false (firsts_decode hrows),
    Option.some.inj hk, Option.some.inj hm, Option.some.inj htotal, Option.some.inj hpacked,
    ← Bool.not_eq_true, List.forall₂_iff_zip, List.all_eq_true]

-- Check the two decoders before using any of the raw-field specifications.
private theorem verifier (hi : PolyDecodable ClassConstrainedKnapsackInstance)
    (hp : PolyDecodable Packing) :
    ∃ R : Bits × Bits → Bool, IsPolyTime R ∧ ∀ x w, R (x, w) = true ↔
      ∃ i p, bitDecode x = some i ∧ bitDecode w = some p ∧ Accept (i, p) := by
  let run := fun x w => (bitDecode (α := ClassConstrainedKnapsackInstance) x).isSome &&
    ((bitDecode (α := Packing) w).isSome && checkPacking x w)
  have unpack : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp unpack
  have hw := polyAfterFrame.comp unpack
  refine ⟨fun q => run q.1 q.2, polyFromRaw (combine Bool.and (hi _ hx)
    (combine Bool.and (hp _ hw) (polyCheckPacking hx hw))) ?_, ?_⟩
  · rintro ⟨x, w⟩
    change run (unframeBits (firstFrame (delimit (bitEncode x) ++ bitEncode w)))
      (unframeBits (afterFrame (delimit (bitEncode x) ++ bitEncode w))) = _
    rw [firstFrame_delimit, afterFrame_delimit, unframeBits_encode, unframeBits_encode]
  · intro x w
    simp only [run, Bool.and_eq_true, Option.isSome_iff_exists]
    constructor
    · rintro ⟨⟨i, hx⟩, ⟨p, hw⟩, h⟩
      exact ⟨i, p, hx, hw, (checkPacking_iff hx hw).mp h⟩
    · rintro ⟨i, p, hx, hw, h⟩
      exact ⟨⟨i, hx⟩, ⟨p, hw⟩, (checkPacking_iff hx hw).mpr h⟩

/-! ### Recovering the placement -/

private theorem valid_sound {i : ClassConstrainedKnapsackInstance} {m total packed : ℕ}
    {rows : List Row} {cols : List Column} (h : Valid i m total packed rows cols) :
    WellFormed i ∧ ClassConstrainedKnapsackFeasible i := by
  obtain ⟨hk, hu, hv, ht, hp, rfl, indices, hr, hc⟩ := h
  let row (k : Fin i.1.length) := rows[k.val]'(hr.length_eq ▸ k.isLt)
  let Q (k : Fin i.1.length) (j : Fin i.2.1.length) := (row k).2.getD j.val 0
  have rowOk (k : Fin i.1.length) : RowFits i.2.1.length i.1[k] (row k) :=
    hr.get k.isLt (hr.length_eq ▸ k.isLt)
  have rowEq (k : Fin i.1.length) : List.ofFn (Q k) = (row k).2 := by
    apply List.ext_getElem (by rw [List.length_ofFn, (rowOk k).1])
    intro j hj hj'
    rw [List.getElem_ofFn]
    exact List.getD_eq_getElem _ _ hj'
  have rowSum (k : Fin i.1.length) : ∑ j, Q k j = (row k).1 := by
    rw [← List.sum_ofFn, rowEq, (rowOk k).2.1]
  have bounds (j : Fin i.2.1.length) :
      (∑ k, Q k j) ≤ i.2.1[j].1 ∧ (∑ k, occupied (Q k j)) ≤ i.2.1[j].2 := by
    have hj : j.val < cols.length := hc.length_eq ▸ j.isLt
    let c := cols[j.val]
    have tag : c.1 = j.val := by
      have e := congrArg (fun l => l[j.val]?) indices
      simpa [List.getElem?_eq_getElem hj, j.isLt, c] using e
    obtain ⟨vol, hvol, cnt, hcnt, link⟩ : ColumnFits rows i.2.1[j] c := hc.get j.isLt hj
    have eq : List.ofFn (fun k => Q k j) = c.2.2.2 := by
      apply List.ext_getElem (by rw [List.length_ofFn, hr.length_eq, link.length_eq])
      intro k hk₁ hk₂
      rw [List.getElem_ofFn]
      rw [tag] at link
      exact link.get (link.length_eq.symm ▸ hk₂) hk₂
    rw [← List.sum_ofFn, eq, vol, ← List.sum_ofFn]
    change _ ∧ (List.ofFn (occupied ∘ fun k => Q k j)).sum ≤ _
    rw [← List.map_ofFn, eq, cnt]
    exact ⟨hvol, hcnt⟩
  refine ⟨⟨hu.trans hv.symm, hk⟩, fun k j => decide (Q k j ≠ 0), Q,
    fun j => (bounds j).1, fun j => (bounds j).2, ?_, ?_, ?_⟩
  · intro k
    rw [rowSum]
    exact (rowOk k).2.2
  · simp
  · have er : List.ofFn row = rows := by
      apply List.ext_getElem (by rw [List.length_ofFn, hr.length_eq])
      intros
      rw [List.getElem_ofFn]
    simp_rw [rowSum]
    rw [← List.sum_ofFn, ← Function.comp_def, ← List.map_ofFn, er, hp]
    exact ht

/-! ### Constructing and bounding a certificate -/

variable {i : ClassConstrainedKnapsackInstance}

private def packingOf (i : ClassConstrainedKnapsackInstance)
    (Q : Fin i.1.length → Fin i.2.1.length → ℕ) : Packing :=
  (i.2.1.length, i.1.sum, ∑ k, ∑ j, Q k j,
    List.ofFn fun k => (∑ j, Q k j, List.ofFn (Q k)),
    List.ofFn fun j => (j.val, ∑ k, Q k j, ∑ k, occupied (Q k j), List.ofFn fun k => Q k j))

private theorem accept_packingOf (hw : WellFormed i)
    {I : Fin i.1.length → Fin i.2.1.length → Bool}
    {Q : Fin i.1.length → Fin i.2.1.length → ℕ}
    (hv : ∀ j, ∑ k, Q k j ≤ i.2.1[j].1) (hc : ∀ j, ∑ k, (I k j).toNat ≤ i.2.1[j].2)
    (hu : ∀ k, ∑ j, Q k j ≤ i.1[k]) (hz : ∀ k j, I k j = false → Q k j = 0)
    (ht : i.2.2 ≤ ∑ k, ∑ j, Q k j) : Accept (i, packingOf i Q) := by
  have occ (k j) : occupied (Q k j) ≤ (I k j).toNat := by
    cases h : I k j with
    | false => simp [occupied, hz k j h]
    | true => exact Bool.toNat_le _
  dsimp only [Accept, packingOf, Valid]
  refine ⟨hw.2, rfl, hw.1.symm, ht, ?_, rfl, ?_, ?_, ?_⟩
  · rw [List.map_ofFn, List.sum_ofFn]
    rfl
  · apply List.ext_getElem (by simp)
    intros
    simp
  · refine List.forall₂_iff_get.mpr ⟨by simp, fun k hk _ => ?_⟩
    simp only [List.get_eq_getElem, List.getElem_ofFn, RowFits, List.length_ofFn, List.sum_ofFn]
    exact ⟨trivial, trivial, hu ⟨k, hk⟩⟩
  · refine List.forall₂_iff_get.mpr ⟨by simp, fun j hj _ => ?_⟩
    simp only [List.get_eq_getElem, List.getElem_ofFn, ColumnFits, List.map_ofFn, List.sum_ofFn]
    refine ⟨trivial, hv ⟨j, hj⟩, rfl, (Finset.sum_le_sum fun k _ => occ k _).trans (hc ⟨j, hj⟩), ?_⟩
    refine List.forall₂_iff_get.mpr ⟨by simp, fun k _ _ => ?_⟩
    simp only [List.get_eq_getElem, List.getElem_ofFn]
    rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_ofFn]

private theorem table_bound {n b m : ℕ} (f : Fin m → A) (hm : m ≤ n)
    (hf : ∀ k, (bitEncode (f k)).length ≤ b) :
    (bitEncode (List.ofFn f)).length ≤ n * (2 * b + 1) := by
  refine (MinimumEquivalentDigraph.length_encode_list_le (List.ofFn f) b ?_).trans ?_
  · intro a ha
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ha
    exact hf k
  · rw [List.length_ofFn]
    exact Nat.mul_le_mul_right _ hm

private theorem packingOf_bound {x : Bits} (hx : bitDecode x = some i)
    {Q : Fin i.1.length → Fin i.2.1.length → ℕ} (hu : ∀ k, ∑ j, Q k j ≤ i.1[k]) :
    (bitEncode (packingOf i Q)).length ≤ 36 * (x.length + 1) ^ 3 := by
  let n := x.length
  have hr : i.1.length ≤ n := decoded_fst_list_length_le hx
  have hc : i.2.1.length ≤ n := decoded_middle_list_length_le hx
  have supply : i.1.sum.size ≤ 3 * n := by
    obtain ⟨p, r, he, hp, -⟩ := decoded_pair_parts hx
    rw [← BinaryNatEncoding.length_encodeNat]
    refine (Partition.sum_encoding_length_le _).trans
      ((decoded_list_nat_encode_length_le hp).trans (Nat.mul_le_mul_left 3 ?_))
    simp only [n, he, List.length_append, length_delimit]
    omega
  have total : ∑ k, ∑ j, Q k j ≤ i.1.sum := by
    refine (Finset.sum_le_sum fun k _ => hu k).trans ?_
    change ∑ k, i.1.get k ≤ i.1.sum
    rw [← List.sum_ofFn, List.ofFn_get]
  have rs (k) : ∑ j, Q k j ≤ i.1.sum :=
    (hu k).trans (List.le_sum_of_mem (List.getElem_mem _))
  have cs (j) : ∑ k, Q k j ≤ i.1.sum :=
    (Finset.sum_le_sum fun k _ => Finset.single_le_sum (f := Q k) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)).trans total
  have os (j) : ∑ k, occupied (Q k j) ≤ i.1.sum := by
    refine (Finset.sum_le_sum fun k _ => ?_).trans (cs j)
    by_cases h : Q k j = 0 <;> simp [occupied, h, Nat.one_le_iff_ne_zero]
  have cell (k j) : (bitEncode (Q k j)).length ≤ 3 * n := by
    rw [BinaryNatEncoding.length_bitEncode]
    exact (Nat.size_le_size ((Finset.single_le_sum (f := Q k) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)).trans (rs k))).trans supply
  have small {a : ℕ} (h : a ≤ i.1.sum) : a.size ≤ 3 * n := (Nat.size_le_size h).trans supply
  have idx {a : ℕ} (h : a ≤ n) : a.size ≤ 3 * n :=
    (Nat.size_le.mpr (h.trans_lt Nat.lt_two_pow_self)).trans (by omega)
  let line := n * (2 * (3 * n) + 1)
  have pairLen {A B : Type} [BitstringEncoding A] [BitstringEncoding B] (a : A) (b : B) :
      (bitEncode (a, b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length := by
    change (delimit (bitEncode a) ++ bitEncode b).length = _
    rw [List.length_append, length_delimit]
  have rows := table_bound (fun k => (∑ j, Q k j, List.ofFn (Q k))) hr
    (b := 2 * (3 * n) + 1 + line) fun k => by
      rw [pairLen, BinaryNatEncoding.length_bitEncode]
      have h₁ := small (rs k)
      have h₂ : (bitEncode (List.ofFn (Q k))).length ≤ line := table_bound _ hc (cell k)
      omega
  have cols := table_bound (fun j : Fin i.2.1.length =>
    (j.val, ∑ k, Q k j, ∑ k, occupied (Q k j), List.ofFn fun k => Q k j)) hc
    (b := 3 * (2 * (3 * n) + 1) + line) fun j => by
      simp only [pairLen, BinaryNatEncoding.length_bitEncode]
      have h₁ := idx (j.isLt.le.trans hc)
      have h₂ := small (cs j)
      have h₃ := small (os j)
      have h₄ : (bitEncode (List.ofFn fun k => Q k j)).length ≤ line :=
        table_bound _ hr (fun k => cell k j)
      omega
  simp only [packingOf, pairLen, BinaryNatEncoding.length_bitEncode]
  have h₁ := idx hc
  have h₂ := small total
  unfold line at rows cols
  change _ ≤ 36 * (n + 1) ^ 3
  ring_nf at rows cols ⊢
  omega

/-- **CLASS-CONSTRAINED KNAPSACK belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem classConstrainedKnapsack_mem_NP :
    classConstrainedKnapsackDec ∈ Cslib.Complexity.NP := by
  have nn := polyDecodable_nat
  have ns := polyDecodable_list nn
  have inst : PolyDecodable ClassConstrainedKnapsackInstance :=
    polyDecodable_prod ns (polyDecodable_prod (polyDecodable_list (polyDecodable_prod nn nn)) nn)
  have rows : PolyDecodable (List Row) := polyDecodable_list (polyDecodable_prod nn ns)
  have cols : PolyDecodable (List Column) := polyDecodable_list
    (polyDecodable_prod nn (polyDecodable_prod nn (polyDecodable_prod nn ns)))
  have cert : PolyDecodable Packing := polyDecodable_prod nn (polyDecodable_prod nn
    (polyDecodable_prod nn (polyDecodable_prod rows cols)))
  obtain ⟨R, hR, spec⟩ := verifier inst cert
  refine ⟨Polynomial.C 36 * (Polynomial.X + 1) ^ 3, R, hR, fun x => ?_⟩
  simp only [classConstrainedKnapsackDec, spec, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  cases hx : bitDecode (α := ClassConstrainedKnapsackInstance) x with
  | none => simp
  | some i =>
    simp only [decide_eq_true_eq, Option.some.injEq]
    constructor
    · rintro ⟨hw, I, Q, hv, hc, hu, hz, ht⟩
      exact ⟨_, packingOf_bound hx hu, i, packingOf i Q, rfl, bitDecode_bitEncode _,
        accept_packingOf hw hv hc hu hz ht⟩
    · rintro ⟨_, -, _, _, rfl, -, h⟩
      exact valid_sound h

end MetaMathlibExt.Complexity.NPComplete.ClassConstrainedKnapsack
