/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CoupledTaskSchedulingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.OfFn
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# COUPLED-TASK SCHEDULING belongs to NP

The certificate gives both intervals of each job in input order. A lockstep scan checks
positivity, the three endpoint sums (with the SUBSET-SUM verifier selecting every summand)
and the deadline. A second scan compares each row with all later rows. It removes a row only
if every comparison passes, so overlapping jobs block the scan even for identical rows.
Neither scan iterates up to a time given in binary. All four endpoints of a feasible job are
bounded by the deadline, giving a quadratic bound on the length of the certificate.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CoupledTaskScheduling

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.Karp (encodeSS isPolyTime_ssCheck)
open Cslib.Complexity.Karp.SSVerify (ssCheck ssCheck_encode pick)
open Cslib.Complexity.FramedCNF
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private abbrev Job := ℕ × ℕ × ℕ
private abbrev Row := (ℕ × ℕ) × (ℕ × ℕ)

private def row (t : Job) (s : ℕ) : Row :=
  ((s, s + t.1), (s + t.1 + t.2.1, s + t.1 + t.2.1 + t.2.2))

-- The summand lists share a suffix: prepend the delay, then the second duration.
private def fits (K : ℕ) (t : Job) (e : Row) : Bool :=
  decide (0 < t.1) && decide (0 < t.2.2) &&
    ssCheck (encodeSS [t.1, e.1.1] e.1.2) [true, true] &&
    ssCheck (encodeSS [t.2.1, t.1, e.1.1] e.2.1) [true, true, true] &&
    ssCheck (encodeSS [t.2.2, t.2.1, t.1, e.1.1] e.2.2) [true, true, true, true] &&
    !decide (K < e.2.2)

private theorem fits_iff (K : ℕ) (t : Job) (e : Row) :
    fits K t e = true ↔ (0 < t.1 ∧ 0 < t.2.2) ∧
      e.1.1 + t.1 + t.2.1 + t.2.2 ≤ K ∧ e = row t e.1.1 := by
  simp [fits, ssCheck_encode, pick, row, Prod.ext_iff]
  omega

private def apart (a b : ℕ × ℕ) : Bool := !decide (b.1 < a.2) || !decide (a.1 < b.2)

private def separated (e f : Row) : Bool :=
  apart e.1 f.1 && apart e.1 f.2 && apart e.2 f.1 && apart e.2 f.2

private theorem separated_iff (e f : Row) :
    separated e f = true ↔ ∀ I ∈ [e.1, e.2], ∀ J ∈ [f.1, f.2], I.2 ≤ J.1 ∨ J.2 ≤ I.1 := by
  simp [separated, apart, and_assoc]

private def Correct (i : CoupledTaskSchedulingInstance) (c : List Row) : Prop :=
  List.Forall₂ (fun t e => fits i.2 t e = true) i.1 c ∧
    c.Pairwise (fun e f => separated e f = true)

private theorem sound {i : CoupledTaskSchedulingInstance} {c : List Row} (h : Correct i c) :
    WellFormed i ∧ CoupledTaskSchedulingFeasible i := by
  obtain ⟨hl, hfit⟩ := List.forall₂_iff_get.mp h.1
  let r (j : Fin i.1.length) := c.get (j.cast hl)
  have hj (j : Fin i.1.length) := (fits_iff i.2 (i.1.get j) (r j)).mp
    (hfit j.val j.isLt (j.cast hl).isLt)
  have hops (j : Fin i.1.length) : operations (i.1.get j) (r j).1.1 = [(r j).1, (r j).2] :=
    congrArg (fun e : Row => [e.1, e.2]) (hj j).2.2.symm
  have hp (j k : Fin i.1.length) (hjk : j < k) : separated (r j) (r k) = true :=
    List.pairwise_iff_get.mp h.2 (j.cast hl) (k.cast hl) hjk
  refine ⟨List.forall_mem_iff_get.mpr fun j => (hj j).1,
    fun j => (r j).1.1, fun j => (hj j).2.1, fun j k hne => ?_⟩
  rw [hops, hops]
  rcases lt_or_gt_of_ne hne with hjk | hkj
  · exact (separated_iff _ _).mp (hp j k hjk)
  · exact fun I hI J hJ => ((separated_iff _ _).mp (hp k j hkj) J hJ I hI).symm

private def certificate (i : CoupledTaskSchedulingInstance) (s : Fin i.1.length → ℕ) : List Row :=
  List.ofFn fun j => row (i.1.get j) (s j)

private theorem complete {i : CoupledTaskSchedulingInstance} (hw : WellFormed i)
    {s : Fin i.1.length → ℕ}
    (hK : ∀ j, s j + (i.1.get j).1 + (i.1.get j).2.1 + (i.1.get j).2.2 ≤ i.2)
    (hd : ∀ j k, j ≠ k → ∀ I ∈ operations (i.1.get j) (s j),
      ∀ J ∈ operations (i.1.get k) (s k), I.2 ≤ J.1 ∨ J.2 ≤ I.1) :
    Correct i (certificate i s) := by
  unfold certificate
  constructor
  · refine List.forall₂_iff_get.mpr ⟨List.length_ofFn.symm, fun n hn hn' => ?_⟩
    rw [List.get_ofFn, fits_iff]
    exact ⟨hw _ (i.1.get_mem ⟨n, hn⟩), hK ⟨n, hn⟩, rfl⟩
  · exact List.pairwise_ofFn.mpr fun j k hjk => (separated_iff _ _).mpr (hd j k hjk.ne)

/-! ### Size of a certificate -/

private theorem length_bound {x : List Bool} {i : CoupledTaskSchedulingInstance} {c : List Row}
    (hx : bitDecode x = some i) (hc : Correct i c) :
    (bitEncode c).length ≤ x.length * (18 * x.length + 27) := by
  have hlen := hc.1.length_eq.symm.trans_le (decoded_fst_list_length_le hx)
  have hK : i.2.size ≤ x.length + 1 := by
    obtain ⟨p, q, rfl, -, hq⟩ := decoded_pair_parts hx
    have he : decodeNat q = i.2 := Option.some.inj hq
    rw [← he, ← BinaryNatEncoding.length_encodeNat, ← normalizeNat_eq_encode_decode]
    exact (length_normalizeNat_le q).trans (by simp)
  refine le_trans (b := c.length * (18 * x.length + 27)) ?_ (Nat.mul_le_mul_right _ hlen)
  have hf := hc.1
  clear hc hlen
  generalize i.1 = ts at hf
  induction hf with
  | nil => exact Nat.zero_le _
  | @cons t e ts es ht _ ih =>
    obtain ⟨-, hd, he⟩ := (fits_iff _ _ _).mp ht
    have hb (n : ℕ) (hn : n ≤ i.2) := (Nat.size_le_size hn).trans hK
    have hb₀ := hb e.1.1 (by omega)
    have hb₁ := hb e.1.2 (by rw [he]; simp only [row]; omega)
    have hb₂ := hb e.2.1 (by rw [he]; simp only [row]; omega)
    have hb₃ := hb e.2.2 (by rw [he]; exact hd)
    change (delimit (delimit (bitEncode e.1) ++ bitEncode e.2) ++ bitEncode es).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length,
      List.length_cons, Nat.add_mul]
    omega

/-! ### Verification on the input bits -/

private def readJob (p : List Bool) : Job :=
  (decodeNat (firstFrame p), decodeNat (firstFrame (afterFrame p)),
    decodeNat (afterFrame (afterFrame p)))

private def readRow (p : List Bool) : Row :=
  ((decodeNat (firstFrame (firstFrame p)), decodeNat (afterFrame (firstFrame p))),
    (decodeNat (firstFrame (afterFrame p)), decodeNat (afterFrame (afterFrame p))))

private theorem readJob_eq {p : List Bool} {t : Job} (h : bitDecode p = some t) :
    readJob p = t := by
  obtain ⟨ha, hr⟩ := decode_pair_fields h
  obtain ⟨hl, hb⟩ := decode_pair_fields hr
  exact Prod.ext (Option.some.inj ha) (Prod.ext (Option.some.inj hl) (Option.some.inj hb))

private theorem readRow_eq {p : List Bool} {e : Row} (h : bitDecode p = some e) :
    readRow p = e := by
  obtain ⟨hu, hv⟩ := decode_pair_fields h
  obtain ⟨hs, ha⟩ := decode_pair_fields hu
  obtain ⟨hl, hb⟩ := decode_pair_fields hv
  exact Prod.ext (Prod.ext (Option.some.inj hs) (Option.some.inj ha))
    (Prod.ext (Option.some.inj hl) (Option.some.inj hb))

private def fitsRaw (k p q : List Bool) : Bool := fits (decodeNat k) (readJob p) (readRow q)

private def separatedRaw (p q : List Bool) : Bool := separated (readRow p) (readRow q)

-- A failed comparison leaves a nonempty fixed point; success consumes one frame.
private def advance (w : List Bool) : List Bool :=
  if allF separatedRaw (firstFrame w) (afterFrame w) then afterFrame w else w

private def noConflicts (w : List Bool) : Bool :=
  (advance^[(bitEncode w).length + 1] w).isEmpty

private theorem advance_iff (bs : List (List Bool)) {c : List Row} {n : ℕ}
    (h : bitDecode (bs.map delimit).flatten = some c) (hn : c.length ≤ n) :
    advance^[n] (bs.map delimit).flatten = [] ↔ c.Pairwise (fun e f => separated e f = true) := by
  induction bs generalizing c n with
  | nil =>
    change some [] = some c at h
    cases Option.some.inj h
    exact iff_of_true (Function.iterate_fixed (show advance [] = [] by rfl) _) .nil
  | cons p bs ih =>
    simp only [List.map_cons, List.flatten_cons] at h ⊢
    rw [decode_list_delimit] at h
    obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp h
    cases n with
    | zero => simp at hn
    | succ n =>
      let r := (bs.map delimit).flatten
      have hstep : advance (delimit p ++ r) =
          if cs.all (separated e) then r else delimit p ++ r := by
        rw [advance, firstFrame_delimit, afterFrame_delimit,
          allF_decode (Q := separated e) hcs (fun q f hf => by
            rw [separatedRaw, readRow_eq he, readRow_eq hf])]
      rw [List.pairwise_cons, ← List.all_eq_true]
      by_cases hall : cs.all (separated e) = true
      · rw [ite_eq_left hall] at hstep
        rw [Function.iterate_succ_apply, hstep, ih hcs (by simpa using hn),
          iff_true_intro hall, true_and]
      · rw [ite_eq_right hall] at hstep
        rw [Function.iterate_fixed hstep, iff_false_intro hall, false_and, iff_false]
        intro hz
        have := congrArg List.length hz
        simp [length_delimit] at this

private theorem noConflicts_iff {w : List Bool} {c : List Row} (h : bitDecode w = some c) :
    noConflicts w = true ↔ c.Pairwise (fun e f => separated e f = true) := by
  have hl := decoded_list_length_le h
  have hw : ∃ bs, w = (List.map delimit bs).flatten := by
    change (undelimitBlocks w).bind (List.mapM bitDecode) = some c at h
    obtain ⟨bs, hb, -⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨bs, blocks_decode_sound hb⟩
  obtain ⟨bs, rfl⟩ := hw
  rw [noConflicts, List.isEmpty_iff]
  exact advance_iff bs h (by rw [length_bitEncode_bits]; omega)

private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := CoupledTaskSchedulingInstance) q.1).isSome &&
    (bitDecode (α := List Row) q.2).isSome &&
    all2 fitsRaw (afterFrame q.1) (firstFrame q.1) q.2 && noConflicts q.2

private theorem verify_iff {x w : List Bool} {i : CoupledTaskSchedulingInstance} {c : List Row}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    verify (x, w) = true ↔ Correct i c := by
  obtain ⟨ht, hk⟩ := decode_pair_fields hx
  have he : decodeNat (afterFrame x) = i.2 := Option.some.inj hk
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and,
    all2_decode (P := fitsRaw) (c := afterFrame x) (Q := fits i.2) ht hw (fun p q t e hp hq => by
      rw [fitsRaw, he, readJob_eq hp, readRow_eq hq]), Bool.and_eq_true, noConflicts_iff hw,
    decide_eq_true_eq, List.all_eq_true, Correct, List.forall₂_iff_zip, Prod.forall]

/-! ### Polynomial running time -/

private theorem polyFits : IsPolyTime fun s =>
    fitsRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have job := a.comp f
  have times := a.comp a
  have len₁ := job.comp f
  have delay := (job.comp a).comp f
  have len₂ := (job.comp a).comp a
  have zero := polyConst []
  have positive := combine Bool.and (polyNatLt zero len₁) (polyNatLt zero len₂)
  have norm : IsPolyTime fun p => encodeNat (decodeNat p) := by
    simpa only [← normalizeNat_eq_encode_decode] using NormalizeMachine.isPolyTime_normalizeNat
  have start := ((times.comp f).comp f).comp norm
  have args₁ := polyPack (len₁.comp norm) (polyPack start zero)
  have args₂ := polyPack (delay.comp norm) args₁
  have args₃ := polyPack (len₂.comp norm) args₂
  have checkSum {u v : List Bool → List Bool} (hu : IsPolyTime u) (hv : IsPolyTime v)
      (mask : List Bool) := (StreamScan.polyPair (polyPack (hu.comp norm) hv)
        (polyConst mask)).comp isPolyTime_ssCheck
  have end₁ := checkSum ((times.comp f).comp a) args₁ [true, true]
  have start₂ := checkSum ((times.comp a).comp f) args₂ [true, true, true]
  have finish := (times.comp a).comp a
  have end₂ := checkSum finish args₃ [true, true, true, true]
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and positive end₁)
    start₂) end₂) (polyNotB (polyNatLt f finish))

private theorem polyNoConflicts : IsPolyTime noConflicts := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have test {u v : List Bool → List Bool} (hu : IsPolyTime u) (hv : IsPolyTime v) :=
    combine Bool.or (polyNotB (polyNatLt (hv.comp f) (hu.comp a)))
      (polyNotB (polyNatLt (hu.comp f) (hv.comp a)))
  have sep : IsPolyTime fun s => separatedRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (combine Bool.and (test (f.comp f) (a.comp f))
      (test (f.comp f) (a.comp a))) (test (f.comp a) (a.comp f))) (test (f.comp a) (a.comp a))
  have same : IsPolyTime fun s : List Bool => s := by
    convert StreamScan.polyDelimit.comp f using 1
    funext s
    simpa using (firstFrame_delimit s []).symm
  have step : IsPolyTime advance := polyIte (polyAllF sep f a) a same
  have loop := step.iterate 0 fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_afterFrame_le s
    unfold advance
    split <;> omega
  exact loop.comp polyIsEmpty

private theorem polyVerify : IsPolyTime verify := by
  have unframe : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have x := polyFirstFrame.comp unframe
  have w := polyAfterFrame.comp unframe
  have pair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have instanceOk : PolyDecodable CoupledTaskSchedulingInstance :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat pair))
      polyDecodable_nat
  have certOk : PolyDecodable (List Row) := polyDecodable_list (polyDecodable_prod pair pair)
  have decodes := combine Bool.and (instanceOk _ x) (certOk _ w)
  have localChecks := polyAll2 polyFits (x.comp polyAfterFrame) (x.comp polyFirstFrame) w
  apply polyFromRaw (combine Bool.and (combine Bool.and decodes localChecks)
    (w.comp polyNoConflicts))
  rintro ⟨input, cert⟩
  have he : bitEncode (input, cert) = delimit (bitEncode input) ++ bitEncode cert := rfl
  simp only [Function.comp_apply, he, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-- **COUPLED-TASK SCHEDULING belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem coupledTaskScheduling_mem_NP :
    coupledTaskSchedulingDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.X * (Polynomial.C 18 * Polynomial.X + Polynomial.C 27),
    verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := CoupledTaskSchedulingInstance) x with
  | none => simp [coupledTaskSchedulingDec, hx, verify]
  | some i =>
    simp only [coupledTaskSchedulingDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, s, hK, hd⟩
      have hc := complete hw hK hd
      refine ⟨bitEncode (certificate i s), ?_, (verify_iff hx (bitDecode_bitEncode _)).mpr hc⟩
      simpa using length_bound hx hc
    · rintro ⟨w, -, h⟩
      cases hw : bitDecode (α := List Row) w with
      | none => simp [verify, hw] at h
      | some c => exact sound ((verify_iff hx hw).mp h)

end MetaMathlibExt.Complexity.NPComplete.CoupledTaskScheduling
