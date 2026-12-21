/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.NonogramDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Sort

/-!
# NONOGRAM belongs to NP

A certificate lists the width, the column indices in order, the rows and the columns. Checking
that the indices increase strictly up to the width and have the right count lets the verifier
use them as binary addresses without building a counter. It compares each column against the
corresponding cells of the rows. A two-state scan writes one frame per run of true cells, with
one empty frame inside for each true cell. Counting these inner frames checks the binary clues
without expanding any input number in unary.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Nonogram

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
  (scan polyScan unframeBits polyBlocks unframeBits_encode polyAppend polyDelimit)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Bits := List Bool
private abbrev Picture := List Bits
private abbrev Certificate := ℕ × List ℕ × Picture × Picture

-- A lockstep check on two encoded lists tests the relation on corresponding entries and
-- rejects unequal lengths.
private theorem lockstep {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {P : Bits → Bits → Bits → Bool} {c x y : Bits} {as : List α} {bs : List β}
    (hx : bitDecode x = some as) (hy : bitDecode y = some bs) (R : α → β → Prop)
    (h : ∀ u v a b, bitDecode u = some a → bitDecode v = some b → (P c u v = true ↔ R a b)) :
    all2 P c x y = true ↔ List.Forall₂ R as bs := by
  classical
  rw [all2_decode hx hy (Q := fun a b => decide (R a b)) (fun u v a b hu hv =>
    Bool.eq_iff_iff.mpr (by simpa using h u v a b hu hv)), List.forall₂_iff_zip]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Prod.forall]

-- Unlike natural numbers, lists of Booleans have unique codes. This also identifies the
-- payloads that `frameAt` reads, including the default for a missing cell.
private theorem bits_canonical {x row : Bits} (h : bitDecode x = some row) :
    x = bitEncode row := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some row at h
  obtain ⟨ps, hp, hm⟩ := Option.bind_eq_some_iff.mp h
  have he : ps = row.map bitEncode := by
    rw [← List.forall₂_eq_eq_eq, List.forall₂_map_right_iff]
    exact (List.mapM_eq_some_iff_forall₂.mp hm).imp fun _ _ hb => bool_eq_of_decode hb
  rw [blocks_decode_sound hp, he]
  rfl

/-! ### The runs of one line -/

-- A true bit writes an empty inner frame, escaped inside the current run. A false bit or
-- the end of the line writes an outer terminator exactly when the run is still open.
private def closeRun (active : Bool) : Bits := if active then [false] else []

private def emitCell (active b : Bool) : Bool × Bits :=
  (b, if b then [true, false] else closeRun active)

private def unary (n : ℕ) := List.replicate n (0 : ℕ)

private theorem scan_runs (row : Bits) (active : Bool) :
    scan emitCell closeRun active row =
      let acc := row.foldr RunsStep (0, [])
      (if active || acc.1 != 0 then delimit (bitEncode (unary acc.1)) else []) ++
        bitEncode (acc.2.map unary) := by
  induction row generalizing active with
  | nil => cases active <;> rfl
  | cons b row ih =>
    rw [scan, ih, List.foldr_cons]
    generalize row.foldr RunsStep (0, []) = acc
    obtain ⟨k, rs⟩ := acc
    cases b with
    | true =>
      have hu : bitEncode (unary (k + 1)) = false :: bitEncode (unary k) := by
        unfold unary
        rw [List.replicate_succ]
        rfl
      have hn : (k + 1 != 0) = true := by simp
      simp only [emitCell, ↓reduceIte, RunsStep, Bool.true_or, hn, Bool.or_true, hu]
      rfl
    | false =>
      cases k <;> cases active <;> simp [emitCell, closeRun, RunsStep, unary] <;> rfl

private theorem scan_eq (row : Bits) :
    scan emitCell closeRun false row = bitEncode ((Runs row).map unary) := by
  rw [scan_runs, Runs]
  generalize row.foldr RunsStep (0, []) = acc
  obtain ⟨k, rs⟩ := acc
  cases k <;> rfl

private def linesAgree (_ctx row clue : Bits) : Bool :=
  all2 (fun _ run n => frameCountEq n run) [] (scan emitCell closeRun false (unframeBits row)) clue

private theorem linesAgree_iff {b d : Bits} {row : Bits} {clue : List ℕ}
    (hb : bitDecode b = some row) (hd : bitDecode d = some clue) :
    linesAgree [] b d = true ↔ Runs row = clue := by
  rw [linesAgree, bits_canonical hb, unframeBits_encode, scan_eq,
    lockstep (bitDecode_bitEncode _) hd (fun l n => l.length = n) ?_,
    List.forall₂_map_left_iff]
  · simp [unary]
  · intro run n l k hl hk
    rw [frameCountEq_decode hl, decide_eq_true_eq, (Option.some.inj hk : decodeNat n = k)]

private theorem clues_iff {p x : Bits} {rows : Picture} {clues : List (List ℕ)}
    (hp : bitDecode p = some rows) (hx : bitDecode x = some clues) :
    all2 linesAgree [] p x = true ↔ rows.map Runs = clues := by
  rw [lockstep hp hx (fun row clue => Runs row = clue)
    (fun _ _ _ _ hr hc => linesAgree_iff hr hc), ← List.forall₂_map_left_iff,
    List.forall₂_eq_eq_eq]

/-! ### Column addresses and consistency -/

-- Dropping the first frame *after* appending the width handles the empty index list too.
private def addresses (n js : Bits) : Bool :=
  frameCountEq n js && all2 (fun _ a b => decide (decodeNat a < decodeNat b)) [] js
    (afterFrame (js ++ delimit n))

private theorem addresses_iff {n js : Bits} {N : ℕ} {J : List ℕ}
    (hn : bitDecode n = some N) (hj : bitDecode js = some J) :
    addresses n js = true ↔ J = List.range N := by
  have hN : decodeNat n = N := Option.some.inj hn
  have ht : bitDecode (afterFrame (js ++ delimit n)) = some (J ++ [N]).tail := by
    rw [decode_list_nat] at hj ⊢
    obtain ⟨ps, hps, rfl⟩ := Option.map_eq_some_iff.mp hj
    have hf : afterFrame (js ++ delimit n) = (((ps ++ [n]).tail).map delimit).flatten := by
      rw [blocks_decode_sound hps]
      cases ps with
      | nil => simpa using afterFrame_delimit n []
      | cons => simp
    rw [hf, undelimitBlocks_flatten_delimit, Option.map_some, List.map_tail]
    simp [hN]
  have hc : (J ++ [N]).IsChain (· < ·) ↔ List.Forall₂ (· < ·) J (J ++ [N]).tail := by
    rw [List.isChain_iff_forall₂, List.dropLast_concat]
  rw [addresses, Bool.and_eq_true, frameCountEq_decode hj, decide_eq_true_eq, hN,
    lockstep hj ht (· < ·) ?_, ← hc, List.isChain_iff_pairwise]
  · constructor
    · rintro ⟨hlen, hp⟩
      obtain ⟨hs, -, hb⟩ := List.pairwise_append.mp hp
      have sub : J ⊆ List.range N := fun a ha => List.mem_range.mpr (hb a ha N (by simp))
      exact ((List.subperm_of_subset hs.nodup sub).perm_of_length_le
        (by simp [hlen])).eq_of_pairwise' hs List.pairwise_lt_range
    · rintro rfl
      rw [List.length_range, ← List.range_succ]
      exact ⟨rfl, List.pairwise_lt_range⟩
  · intro a b i j hi hj
    rw [decide_eq_true_eq, (Option.some.inj hi : decodeNat a = i),
      (Option.some.inj hj : decodeNat b = j)]

private def sameCell (j row b : Bits) : Bool := (frameAt j row).headD false == b.headD false

private def sameColumn (rows j col : Bits) : Bool := all2 sameCell j rows col

private def column (rows : Picture) (j : ℕ) : Bits :=
  rows.map fun row => row.getD j false

private theorem sameColumn_iff {p j c : Bits} {rows : Picture} {k : ℕ} {col : Bits}
    (hp : bitDecode p = some rows) (hj : bitDecode j = some k) (hc : bitDecode c = some col) :
    sameColumn p j c = true ↔ column rows k = col := by
  rw [sameColumn, lockstep hp hc (fun row b => row.getD k false = b) ?_]
  · rw [column, ← List.forall₂_map_left_iff, List.forall₂_eq_eq_eq]
  · intro r v row b hr hv
    rw [sameCell, bool_eq_of_decode hv, List.headD_cons, beq_iff_eq, bits_canonical hr]
    change ((frameAt j ((row.map bitEncode).map delimit).flatten).headD false = b) ↔ _
    rw [frameAt, undelimitBlocks_flatten_delimit]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      (Option.some.inj hj : decodeNat j = k)]
    cases row[k]? <;> rfl

private theorem columns_iff {p js c : Bits} {rows cols : Picture} {J : List ℕ}
    (hp : bitDecode p = some rows) (hj : bitDecode js = some J) (hc : bitDecode c = some cols) :
    all2 sameColumn p js c = true ↔ J.map (column rows) = cols := by
  rw [lockstep hj hc (fun j col => column rows j = col)
    (fun _ _ _ _ h₁ h₂ => sameColumn_iff hp h₁ h₂), ← List.forall₂_map_left_iff,
    List.forall₂_eq_eq_eq]

/-! ### The verifier -/

private def check (x n js rows cols : Bits) : Bool :=
  frameCountEq n (afterFrame x) && addresses n js && allF frameCountEq n rows &&
    all2 linesAgree [] rows (firstFrame x) && all2 linesAgree [] cols (afterFrame x) &&
    all2 sameColumn rows js cols

private def verify (q : Bits × Bits) : Bool :=
  let w := q.2
  let rest := afterFrame (afterFrame w)
  (bitDecode (α := NonogramInstance) q.1).isSome &&
    (bitDecode (α := Certificate) w).isSome &&
    check q.1 (firstFrame w) (firstFrame (afterFrame w)) (firstFrame rest) (afterFrame rest)

private theorem verify_iff {x w : Bits} {i : NonogramInstance} {n : ℕ} {js : List ℕ}
    {rows cols : Picture} (hx : bitDecode x = some i)
    (hw : bitDecode w = some (n, js, rows, cols)) :
    verify (x, w) = true ↔ i.2.length = n ∧ js = List.range n ∧
      (∀ row ∈ rows, row.length = n) ∧ rows.map Runs = i.1 ∧ cols.map Runs = i.2 ∧
      js.map (column rows) = cols := by
  obtain ⟨hr, hc⟩ := decode_pair_fields hx
  obtain ⟨hn, ht⟩ := decode_pair_fields hw
  obtain ⟨hj, hu⟩ := decode_pair_fields ht
  obtain ⟨hp, hq⟩ := decode_pair_fields hu
  have hN : decodeNat (firstFrame w) = n := Option.some.inj hn
  have hwidth : allF frameCountEq (firstFrame w) (firstFrame (afterFrame (afterFrame w))) =
      rows.all (fun row => decide (row.length = n)) := by
    rw [allF_decode hp]
    intro b row hb
    rw [frameCountEq_decode hb, hN]
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, check, Bool.and_eq_true,
    frameCountEq_decode hc, hN, decide_eq_true_eq, addresses_iff hn hj, hwidth,
    List.all_eq_true, clues_iff hp hr, clues_iff hq hc, columns_iff hp hj hq, and_assoc]

private theorem column_eq (rows : Picture) (j : ℕ) :
    column rows j = (List.range rows.length).map (fun r => (rows.getD r []).getD j false) := by
  apply List.ext_getElem (by simp [column])
  intro r hr _
  have h : r < rows.length := by simpa [column] using hr
  simp only [column, List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ h]

private theorem feasible_iff (i : NonogramInstance) :
    NonogramFeasible i ↔ ∃ rows : Picture, (∀ row ∈ rows, row.length = i.2.length) ∧
      rows.map Runs = i.1 ∧ ((List.range i.2.length).map (column rows)).map Runs = i.2 := by
  constructor
  · rintro ⟨rows, hl, hw, hr, hc⟩
    refine ⟨rows, hw, List.ext_getElem (by simp [hl]) ?_, List.ext_getElem (by simp) ?_⟩
    · intro r _ h
      simpa only [List.getD_eq_getElem _ _ (show r < rows.length by omega),
        List.getD_eq_getElem _ _ h, List.getElem_map] using hr r h
    · intro c _ h
      simpa only [List.getElem_map, List.getElem_range, column_eq, List.getD_eq_getElem _ _ h]
        using hc c h
  · rintro ⟨rows, hw, hr, hc⟩
    have hl : rows.length = i.1.length := by rw [← hr, List.length_map]
    refine ⟨rows, hl, hw, ?_, ?_⟩
    · intro r h
      have h' : r < rows.length := by omega
      rw [← hr, List.getD_eq_getElem _ _ h', List.getD_eq_getElem _ _ (by simpa using h'),
        List.getElem_map]
    · intro c h
      rw [← column_eq]
      conv_rhs => rw [← hc]
      rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map, List.getElem_map,
        List.getElem_range]

/-! ### Polynomial time -/

private theorem polyCheck {x n js rows cols : Bits → Bits} (hx : IsPolyTime x)
    (hn : IsPolyTime n) (hj : IsPolyTime js) (hp : IsPolyTime rows) (hq : IsPolyTime cols) :
    IsPolyTime fun s => check (x s) (n s) (js s) (rows s) (cols s) := by
  have h₀ := polyConst []
  have hf := polyFirstFrame
  have ha := polyAfterFrame
  have h₁ := ha.comp hf
  have h₂ := ha.comp ha
  have haddr : IsPolyTime fun s => addresses (n s) (js s) :=
    combine Bool.and (polyFrameCountEq hn hj)
      (polyAll2 (P := fun _ a b => decide (decodeNat a < decodeNat b)) (polyNatLt h₁ h₂)
        h₀ hj ((polyAppend hj (hn.comp polyDelimit)).comp ha))
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hline : IsPolyTime fun s => linesAgree (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyAll2 (P := fun _ run d => frameCountEq d run) (polyFrameCountEq h₂ h₁) h₀
      ((h₁.comp hu).comp (polyScan emitCell closeRun false)) h₂
  have hcol : IsPolyTime fun s => sameColumn (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyAll2 (P := sameCell) (combine (· == ·) (polyHead (polyFrameAt hf h₁))
      (polyHead h₂)) h₁ hf h₂
  have hwidth := combine Bool.and (polyFrameCountEq hn (hx.comp ha)) haddr
  have hshape := combine Bool.and hwidth
    (polyAllF (P := frameCountEq) (polyFrameCountEq hf ha) hn hp)
  have hrows := combine Bool.and hshape (polyAll2 hline h₀ hp (hx.comp hf))
  have hclues := combine Bool.and hrows (polyAll2 hline h₀ hq (hx.comp ha))
  exact combine Bool.and hclues (polyAll2 hcol hp hj hq)

private theorem polyVerify : IsPolyTime verify := by
  have hclues := polyDecodable_list (polyDecodable_list polyDecodable_nat)
  have hpic := polyDecodable_list (polyDecodable_list polyDecodable_bool)
  have hi : PolyDecodable NonogramInstance := polyDecodable_prod hclues hclues
  have ht : PolyDecodable Certificate := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod (polyDecodable_list polyDecodable_nat) (polyDecodable_prod hpic hpic))
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hr := hw.comp polyAfterFrame
  have hs := hr.comp polyAfterFrame
  have h := combine Bool.and (combine Bool.and (hi _ hx) (ht _ hw))
    (polyCheck hx (hw.comp polyFirstFrame) (hr.comp polyFirstFrame) (hs.comp polyFirstFrame)
      (hs.comp polyAfterFrame))
  refine polyFromRaw h ?_
  rintro ⟨x, w⟩
  have enc : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [enc, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

/-! ### A short certificate -/

private def certificate (n : ℕ) (rows : Picture) : Certificate :=
  (n, List.range n, rows, (List.range n).map (column rows))

private theorem short {x : Bits} {i : NonogramInstance} (hx : bitDecode x = some i)
    {rows : Picture} (hw : ∀ row ∈ rows, row.length = i.2.length) (hr : rows.map Runs = i.1) :
    (bitEncode (certificate i.2.length rows)).length ≤ 24 * (x.length + 1) ^ 2 := by
  obtain ⟨R, C⟩ := i
  dsimp only at hw hr ⊢
  have hm : rows.length ≤ x.length := by
    simpa [← hr] using decoded_fst_list_length_le hx
  have hn := decoded_snd_list_length_le hx
  have hs : C.length.size ≤ x.length := Nat.size_le.mpr (hn.trans_lt Nat.lt_two_pow_self)
  have hj := bounded_nat_list_encode_length_le (List.range C.length) x.length (by simpa)
    (fun a h => (List.mem_range.mp h).trans_le hn)
  have hp := MinimumEquivalentDigraph.length_encode_list_le rows (3 * x.length) fun row h => by
    rw [length_bitEncode_bits, hw row h]
    omega
  have hq := MinimumEquivalentDigraph.length_encode_list_le
    ((List.range C.length).map (column rows)) (3 * x.length) fun col h => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp h
      simp only [length_bitEncode_bits, column, List.length_map]
      omega
  rw [List.length_map, List.length_range] at hq
  have hp' := hp.trans (Nat.mul_le_mul_right _ hm)
  have hq' := hq.trans (Nat.mul_le_mul_right _ hn)
  change (delimit (bitEncode C.length) ++ (delimit (bitEncode (List.range C.length)) ++
    (delimit (bitEncode rows) ++ bitEncode ((List.range C.length).map (column rows))))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  nlinarith

/-- **NONOGRAM belongs to NP.** A yes-instance has a polynomially bounded certificate checkable in
polynomial time. -/
public theorem nonogram_mem_NP :
    nonogramDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 24 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := NonogramInstance) x with
  | none => simp [nonogramDec, verify, hx]
  | some i =>
    simp only [nonogramDec, hx, decide_eq_true_eq, feasible_iff]
    constructor
    · rintro ⟨rows, hw, hr, hc⟩
      refine ⟨bitEncode (certificate i.2.length rows), ?_, ?_⟩
      · simpa using short hx hw hr
      · exact (verify_iff hx (bitDecode_bitEncode (certificate i.2.length rows))).mpr
          ⟨rfl, rfl, hw, hr, hc, rfl⟩
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some cert =>
        obtain ⟨n, js, rows, cols⟩ := cert
        obtain ⟨rfl, rfl, hwidth, hr, hc, rfl⟩ := (verify_iff hx hw).mp hv
        exact ⟨rows, hwidth, hr, hc⟩

end MetaMathlibExt.Complexity.NPComplete.Nonogram
