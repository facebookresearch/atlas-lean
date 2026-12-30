/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorReleaseTotalCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Order.Fin.Basic

/-!
# Membership of two-machine total completion time with release dates in NP

The certificate lists start, finish, machine and running total in input order. The total
serves two purposes: adjacent rows certify the addition, and strict increase lets the
pairwise overlap test recognise the diagonal even for identical jobs. The checker never
iterates over time slots. It uses the SUBSET-SUM verifier on two selected summands to
check each binary addition.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorReleaseTotalCompletion

open TotalCompletionTimeWithReleaseTimes (TotalCompletionTimeWithReleaseTimesInstance Task
  taskLength releaseTime WellFormed)
open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Input := TotalCompletionTimeWithReleaseTimesInstance
public abbrev Row := ℕ × ℕ × ℕ × ℕ
@[expose] public def pad : Row := (0, 0, 0, 0)
@[expose] public def total (r : Row) := r.2.2.2

private def fits (k : ℕ) (job : ℕ × ℕ) (r : Row) : Bool :=
  decide (0 < job.1) && !decide (r.1 < job.2) && decide (r.1 + job.1 = r.2.1) &&
    decide (r.2.2.1 < 2) && !decide (k < total r)

private def compatible (a b : Row) : Bool :=
  decide (total a = total b) || !decide (a.2.2.1 = b.2.2.1) ||
    !decide (b.1 < a.2.1) || !decide (a.1 < b.2.1)

-- Only the trailing pad can have finish time zero after the local checks.
private def follows (a b : Row) : Bool :=
  decide (b.2.1 = 0) || decide (total a + b.2.1 = total b)

private def check (i : Input) (rs : List Row) : Bool :=
  decide (0 < i.2) && (decide (i.1.length = rs.length) &&
    (i.1.zip rs).all fun p => fits i.2 p.1 p.2) &&
    ((pad :: rs).zip (rs ++ [pad])).all (fun p => follows p.1 p.2) &&
    rs.all fun a => rs.all (compatible a)

public theorem allZip {α β : Type} {n : ℕ} (a : Fin n → α) (b : Fin n → β)
    (p : α → β → Bool) :
    ((List.ofFn a).zip (List.ofFn b)).all (fun x => p x.1 x.2) = true ↔
      ∀ t, p (a t) (b t) = true := by
  have hz : (List.ofFn a).zip (List.ofFn b) = List.ofFn (fun t => (a t, b t)) := by
    apply List.ext_getElem (by simp)
    intro j hj hj'
    simp only [List.getElem_zip, List.getElem_ofFn]
  simp [hz, List.all_eq_true, List.mem_ofFn]

@[expose] public def padded {n : ℕ} (r : Fin n → Row) : Fin (n + 1) → Row := Fin.cons pad r

private theorem check_iff (i : Input) (r : Task i → Row) :
    check i (List.ofFn r) = true ↔
      0 < i.2 ∧ (∀ t, fits i.2 (i.1.get t) (r t) = true) ∧
      (∀ t, follows (padded r t.castSucc) (r t) = true) ∧
      ∀ t u, compatible (r t) (r u) = true := by
  have hj := allZip i.1.get r (fits i.2)
  rw [List.ofFn_get] at hj
  have hs : List.ofFn (Fin.snoc r pad : Fin (i.1.length + 1) → Row) = List.ofFn r ++ [pad] := by
    rw [List.ofFn_succ']
    simp only [Fin.snoc_castSucc, Fin.snoc_last, List.concat_eq_append]
  have hl := allZip (padded r) (Fin.snoc r pad) follows
  rw [hs, Fin.forall_fin_succ'] at hl
  simp only [padded, List.ofFn_cons, Fin.snoc_last, Fin.snoc_castSucc] at hl
  have hpad (a : Row) : follows a pad = true := rfl
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.length_ofFn, hj, hl, hpad,
    and_true, true_and, and_assoc]
  simp [List.all_eq_true, List.mem_ofFn, padded]

private theorem fits_iff (i : Input) (t : Task i) (a : Row) :
    fits i.2 (i.1.get t) a = true ↔
      0 < taskLength i t ∧ releaseTime i t ≤ a.1 ∧ a.1 + taskLength i t = a.2.1 ∧
        a.2.2.1 < 2 ∧ total a ≤ i.2 := by
  simp [fits, taskLength, releaseTime, and_assoc]

@[expose] public def partialCost {n : ℕ} (c : Fin n → ℕ) (j : Fin (n + 1)) : ℕ :=
  ((List.ofFn c).take j.val).sum

public theorem partialCost_step {n : ℕ} (c : Fin n → ℕ) (j : Fin n) :
    partialCost c j.succ = partialCost c j.castSucc + c j := by
  unfold partialCost
  rw [Fin.val_succ, Fin.val_castSucc, List.sum_take_succ _ _ (by simp), List.getElem_ofFn]

private theorem sound (i : Input) (r : Task i → Row) (h : check i (List.ofFn r) = true) :
    WellFormed i ∧ TwoProcessorReleaseTotalCompletionFeasible i := by
  obtain ⟨hk, hf, hl, hp⟩ := (check_iff i r).mp h
  simp only [fits_iff] at hf
  let c := fun t => (r t).1 + taskLength i t
  let s := fun j => total (padded r j)
  have step (t : Task i) : s t.succ = s t.castSucc + c t := by
    have he := hl t
    obtain ⟨ht, _, hc, _, _⟩ := hf t
    simp only [follows, Bool.or_eq_true, decide_eq_true_eq] at he
    simp only [s, padded, Fin.cons_succ, c, hc]
    exact (he.resolve_left (by omega)).symm
  have inc : StrictMono s := Fin.strictMono_iff_lt_succ.mpr fun t => by
    rw [step]
    exact Nat.lt_add_of_pos_right (Nat.add_pos_right _ (hf t).1)
  have cost (j : Fin (i.1.length + 1)) : s j = partialCost c j := by
    induction j using Fin.induction with
    | zero => simp [s, padded, pad, total, partialCost]
    | succ t ih => rw [step, ih, partialCost_step]
  refine ⟨⟨?_, hk⟩, fun t => (r t).1, fun t => ⟨(r t).2.2.1, (hf t).2.2.2.1⟩,
    ?_, fun t => (hf t).2.1, ?_⟩
  · intro x hx
    obtain ⟨t, rfl⟩ := List.mem_iff_get.mp hx
    exact (hf t).1
  · intro t u hne hm
    have hd : total (r t) ≠ total (r u) := by
      have hn := inc.injective.ne (show t.succ ≠ u.succ by simpa)
      simpa [s, padded] using hn
    have he : (r t).2.2.1 = (r u).2.2.1 := congrArg Fin.val hm
    rw [(hf t).2.2.1, (hf u).2.2.1]
    simpa [compatible, hd, he] using hp t u
  · have bound (j : Fin (i.1.length + 1)) : s j ≤ i.2 := by
      cases j using Fin.cases with
      | zero => exact Nat.zero_le _
      | succ t => simpa [s, padded] using (hf t).2.2.2.2
    have hb := bound (Fin.last i.1.length)
    rw [cost] at hb
    simpa [partialCost, List.take_of_length_le, Fin.sum_ofFn, c] using hb

private theorem complete {i : Input} (hw : WellFormed i)
    (hf : TwoProcessorReleaseTotalCompletionFeasible i) :
    ∃ r : Task i → Row, check i (List.ofFn r) = true := by
  obtain ⟨σ, μ, hd, hr, hb⟩ := hf
  let c := fun t => σ t + taskLength i t
  let r := fun t => (σ t, c t, (μ t).val, partialCost c t.succ)
  refine ⟨r, (check_iff i r).mpr ⟨hw.2, ?_, ?_, ?_⟩⟩
  · intro t
    refine (fits_iff i t _).mpr ⟨hw.1 _ (List.get_mem _ _), hr t, rfl, (μ t).isLt, ?_⟩
    have hle := (List.take_sublist t.succ.val (List.ofFn c)).sum_le_sum (fun _ _ => Nat.zero_le _)
    rw [Fin.sum_ofFn] at hle
    exact hle.trans hb
  · have hprev (j : Fin (i.1.length + 1)) : total (padded r j) = partialCost c j := by
      cases j using Fin.cases with
      | zero => simp [padded, pad, total, partialCost]
      | succ t => simp [padded, total, r]
    intro t
    rw [follows, Bool.or_eq_true]
    right
    rw [decide_eq_true_eq, hprev]
    exact (partialCost_step c t).symm
  · intro t u
    by_cases h : t = u
    · simp [compatible, h]
    by_cases hm : μ t = μ u
    · simpa [compatible, r, hm, c, or_assoc] using
        (show total (r t) = total (r u) ∨ c t ≤ σ u ∨ c u ≤ σ t from Or.inr (hd t u h hm))
    · have hn : (μ t).val ≠ (μ u).val := fun he => hm (Fin.ext he)
      simp [compatible, r, hn]

/-! ### Verification on the given encodings -/

public abbrev Bits := List Bool

private def pairOf (p : Bits) : ℕ × ℕ := (decodeNat (firstFrame p), decodeNat (afterFrame p))

private def rowOf (p : Bits) : Row :=
  (decodeNat (firstFrame p), decodeNat (firstFrame (afterFrame p)),
    pairOf (afterFrame (afterFrame p)))

private theorem pairOf_eq {p : Bits} {a : ℕ × ℕ} (h : bitDecode p = some a) : pairOf p = a := by
  obtain ⟨ha, hb⟩ := decode_pair_fields h
  exact Prod.ext (Option.some.inj ha) (Option.some.inj hb)

private theorem rowOf_eq {p : Bits} {r : Row} (h : bitDecode p = some r) : rowOf p = r := by
  obtain ⟨ha, h'⟩ := decode_pair_fields h
  obtain ⟨hb, hc⟩ := decode_pair_fields h'
  exact Prod.ext (Option.some.inj ha) (Prod.ext (Option.some.inj hb) (pairOf_eq hc))

private def raw (x w : Bits) : Bool :=
  decide (0 < decodeNat (afterFrame x)) &&
    all2 (fun k a b => fits (decodeNat k) (pairOf a) (rowOf b)) (afterFrame x) (firstFrame x) w &&
    all2 (fun _ a b => follows (rowOf a) (rowOf b)) [] (delimit (bitEncode pad) ++ w)
      (w ++ delimit (bitEncode pad)) &&
    allF (fun ws a => allF (fun p q => compatible (rowOf p) (rowOf q)) a ws) w w

public theorem decode_snoc_pad {w : Bits} {rs : List Row} (h : bitDecode w = some rs) :
    bitDecode (w ++ delimit (bitEncode pad)) = some (rs ++ [pad]) := by
  change (undelimitBlocks w).bind (List.mapM bitDecode) = some rs at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  have he : w ++ delimit (bitEncode pad) = ((bs ++ [bitEncode pad]).map delimit).flatten := by
    simp [blocks_decode_sound hb]
  rw [he]
  change (undelimitBlocks _).bind (List.mapM bitDecode) = some _
  rw [undelimitBlocks_flatten_delimit, Option.bind_some, List.mapM_append, hm]
  simp [List.mapM_cons, bitDecode_bitEncode]

private theorem raw_eq {x w : Bits} {i : Input} {rs : List Row} (hx : bitDecode x = some i)
    (hw : bitDecode w = some rs) : raw x w = check i rs := by
  obtain ⟨hj, hk⟩ := decode_pair_fields hx
  have he : decodeNat (afterFrame x) = i.2 := Option.some.inj hk
  have hd : bitDecode (delimit (bitEncode pad) ++ w) = some (pad :: rs) := by
    rw [decode_list_delimit, bitDecode_bitEncode, hw]
    rfl
  unfold raw check
  rw [he, all2_decode (Q := fits i.2) hj hw (by
    intro a b j r ha hb
    rw [he, pairOf_eq ha, rowOf_eq hb]),
    all2_decode (Q := follows) hd (decode_snoc_pad hw) (by
      intro a b s t ha hb
      rw [rowOf_eq ha, rowOf_eq hb]),
    allF_decode (Q := fun a => rs.all (compatible a)) hw (by
      intro p a hp
      exact allF_decode hw (fun q b hq => by rw [rowOf_eq hp, rowOf_eq hq]))]
  simp

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := Input) q.1).isSome && (bitDecode (α := List Row) q.2).isSome && raw q.1 q.2

open Cslib.Complexity

-- Selecting both elements in a two-element SUBSET-SUM instance tests addition.
private theorem polySum {a b c : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b)
    (hc : IsPolyTime c) :
    IsPolyTime fun s => decide (decodeNat (a s) + decodeNat (b s) = decodeNat (c s)) := by
  have hn := FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have henc : IsPolyTime fun s =>
      Karp.encodeSS [decodeNat (a s), decodeNat (b s)] (decodeNat (c s)) := by
    simpa [Karp.encodeSS, Function.comp_def, FramedCNF.normalizeNat_eq_encode_decode] using
      polyPack (hc.comp hn) (polyPack (ha.comp hn) ((hb.comp hn).comp StreamScan.polyDelimit))
  have htest := (StreamScan.polyPair henc (polyConst [true, true])).comp Karp.isPolyTime_ssCheck
  convert htest using 1
  funext s
  apply Bool.eq_iff_iff.mpr
  simp [Karp.SSVerify.ssCheck_encode, Karp.SSVerify.pick]

private theorem polyRaw {x w : Bits → Bits} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun s => raw (x s) (w s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  -- The two arguments after the context in an `all2` iteration are accessed by `a`, `b`.
  have a := g.comp f
  have b := g.comp g
  have z := polyConst []
  have d := polyConst (bitEncode pad)
  have localTest : IsPolyTime fun s => fits (decodeNat (firstFrame s))
      (pairOf (firstFrame (afterFrame s))) (rowOf (afterFrame (afterFrame s))) :=
    combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (polyNatLt z (a.comp f)) (polyNotB (polyNatLt (b.comp f) (a.comp g))))
      (polySum (b.comp f) (a.comp f) ((b.comp g).comp f)))
      (polyNatLt ((b.comp g).comp a) (polyConst [false, true])))
      (polyNotB (polyNatLt f ((b.comp g).comp b)))
  have nextTest : IsPolyTime fun s => follows (rowOf (firstFrame (afterFrame s)))
      (rowOf (afterFrame (afterFrame s))) :=
    combine Bool.or (polyNatEq (b.comp a) z)
      (polySum ((a.comp g).comp b) (b.comp a) ((b.comp g).comp b))
  have pairTest : IsPolyTime fun s => compatible (rowOf (firstFrame s)) (rowOf (afterFrame s)) :=
    combine Bool.or (combine Bool.or (combine Bool.or
      (polyNatEq ((f.comp g).comp b) (b.comp b))
      (polyNotB (polyNatEq ((f.comp g).comp a) (b.comp a))))
      (polyNotB (polyNatLt a (f.comp a)))) (polyNotB (polyNatLt (f.comp f) (g.comp a)))
  have pairs := polyAllF (P := fun p q => compatible (rowOf p) (rowOf q)) pairTest g f
  exact combine Bool.and (combine Bool.and (combine Bool.and (polyNatLt z (hx.comp g))
    (polyAll2 (P := fun k p q => fits (decodeNat k) (pairOf p) (rowOf q)) localTest
      (hx.comp g) (hx.comp f) hw))
    (polyAll2 (P := fun _ p q => follows (rowOf p) (rowOf q)) nextTest z (polyPack d hw)
      (StreamScan.polyAppend hw (d.comp StreamScan.polyDelimit))))
    (polyAllF (P := fun ws p => allF (fun u v => compatible (rowOf u) (rowOf v)) p ws) pairs hw hw)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have x := polyFirstFrame.comp hu
  have w := polyAfterFrame.comp hu
  have hn := polyDecodable_nat
  have hp := polyDecodable_prod hn hn
  have hi : PolyDecodable Input := polyDecodable_prod (polyDecodable_list hp) hn
  have hr : PolyDecodable (List Row) := polyDecodable_list (polyDecodable_prod hn
    (polyDecodable_prod hn hp))
  refine polyFromRaw (combine Bool.and (combine Bool.and (hi _ x) (hr _ w)) (polyRaw x w)) ?_
  rintro ⟨p, q⟩
  have he : bitEncode (p, q) = delimit (bitEncode p) ++ bitEncode q := rfl
  simp [he, StreamScan.unframeBits_encode, verify]

/-! ### The size of the canonical certificate -/

public theorem rows_length (k : ℕ) (rs : List Row)
    (h : ∀ r ∈ rs, r.1 ≤ k ∧ r.2.1 ≤ k ∧ r.2.2.1 ≤ k ∧ total r ≤ k) :
    (bitEncode rs).length ≤ rs.length * (14 * k.size + 7) := by
  induction rs with
  | nil => exact Nat.zero_le _
  | cons r rs ih =>
    rw [List.forall_mem_cons] at h
    obtain ⟨⟨ha, hb, hc, hd⟩, ht⟩ := h
    specialize ih ht
    change (delimit (delimit (bitEncode r.1) ++ (delimit (bitEncode r.2.1) ++
      (delimit (bitEncode r.2.2.1) ++ bitEncode (total r)))) ++ bitEncode rs).length ≤ _
    rw [List.length_cons, Nat.succ_mul]
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    have := Nat.size_le_size ha
    have := Nat.size_le_size hb
    have := Nat.size_le_size hc
    have := Nat.size_le_size hd
    omega

private theorem short {x : Bits} {i : Input} (hx : bitDecode x = some i) (r : Task i → Row)
    (h : check i (List.ofFn r) = true) :
    (bitEncode (List.ofFn r)).length ≤ x.length * (14 * (x.length + 1) + 7) := by
  have hn : i.1.length ≤ x.length := decoded_fst_list_length_le hx
  have hk : i.2.size ≤ x.length + 1 := by
    have he : decodeNat (afterFrame x) = i.2 := Option.some.inj (decode_pair_fields hx).2
    rw [← he, ← BinaryNatEncoding.length_encodeNat, ← FramedCNF.normalizeNat_eq_encode_decode]
    exact (FramedCNF.length_normalizeNat_le _).trans
      (Nat.add_le_add_right (length_afterFrame_le x) 1)
  refine (rows_length i.2 _ ?_).trans (Nat.mul_le_mul (by simpa) (by omega))
  intro a ha
  obtain ⟨t, rfl⟩ := List.mem_ofFn.mp ha
  obtain ⟨hpos, hf, hl, _⟩ := (check_iff i r).mp h
  obtain ⟨ht, _, hc, hm, hb⟩ := (fits_iff i t _).mp (hf t)
  have he := hl t
  simp only [follows, Bool.or_eq_true, decide_eq_true_eq] at he
  omega

/-- **TWO PARALLEL MACHINES WITH RELEASE DATES, TOTAL COMPLETION TIME `P2|r_i|ΣC_i` belongs to
NP.** A yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem twoProcessorReleaseTotalCompletion_mem_NP :
    twoProcessorReleaseTotalCompletionDec ∈ Cslib.Complexity.NP := by
  classical
  open Polynomial in
    refine ⟨X * (C 14 * (X + 1) + C 7), verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Input) x with
  | none => simp [twoProcessorReleaseTotalCompletionDec, hx, verify]
  | some i =>
    simp only [twoProcessorReleaseTotalCompletionDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨r, hr⟩ := complete hw hf
      refine ⟨bitEncode (List.ofFn r), by simpa using short hx r hr, ?_⟩
      simp [verify, hx, raw_eq hx (bitDecode_bitEncode (List.ofFn r)), hr]
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := List Row) w with
      | none => simp [verify, hw] at hv
      | some rs =>
        have hc : check i rs = true := by simpa [verify, hx, hw, raw_eq hx hw] using hv
        have hn : i.1.length = rs.length := by
          simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
          exact hc.1.1.2.1
        obtain ⟨r, rfl⟩ : ∃ r : Task i → Row, rs = List.ofFn r := by
          refine ⟨fun t => rs.get (Fin.cast hn t), ?_⟩
          exact List.ext_getElem (by simpa using hn.symm) (by intros; simp)
        exact sound i r hc

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorReleaseTotalCompletion
