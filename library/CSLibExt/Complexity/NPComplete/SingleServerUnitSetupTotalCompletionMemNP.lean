/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SingleServerUnitSetupTotalCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Single-server scheduling with unit setups and a total completion bound belongs to NP

The certificate lists, in input order, the machine, setup start, processing start, completion
and running total of completion times for each job. The verifier checks the additions on adjacent
rows and compares every pair of rows. Since even a zero-duration job has a positive completion
time, the running totals distinguish positions: a pair with equal totals is a diagonal pair.
Neither machine numbers nor times need to be enumerated.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SingleServerUnitSetupTotalCompletion

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyAppend unframeBits polyBlocks)
open ResourceConstrainedScheduling (polyAddEq size_decodeNat_le blocks_of_decode consec
  zip_all_eq_consec)

private abbrev Row := ℕ × ℕ × ℕ × ℕ × ℕ

private abbrev start (r : Row) := r.2.1
private abbrev processing (r : Row) := r.2.2.1
private abbrev finish (r : Row) := r.2.2.2.1
private abbrev total (r : Row) := r.2.2.2.2

private def jobOK (m K p : ℕ) (r : Row) : Bool :=
  decide (r.1 < m) && decide (start r + 1 = processing r) &&
    decide (processing r + p = finish r) && !decide (K < total r)

private def compatible (a b : Row) : Bool :=
  decide (total a = total b) ||
    (!decide (start a = start b) &&
      (!decide (a.1 = b.1) || !decide (start b < finish a) || !decide (start a < finish b)))

private def totalsOK (s : ℕ) : List Row → Bool
  | [] => true
  | r :: rs => decide (s + finish r = total r) && totalsOK (total r) rs

private def check (i : SingleServerUnitSetupTotalCompletionInstance) (rs : List Row) : Bool :=
  decide (0 < i.1) && (decide (i.2.1.length = rs.length) &&
    (i.2.1.zip rs).all fun q => jobOK i.1 i.2.2 q.1 q.2) &&
    totalsOK 0 rs && rs.all fun a => rs.all (compatible a)

private def subtotal {n : ℕ} (c : Fin n → ℕ) (j : Fin n) :=
  ∑ k, if k ≤ j then c k else 0

private theorem totalsOK_iff {n : ℕ} (f : Fin n → Row) (s : ℕ) :
    totalsOK s (List.ofFn f) = true ↔ ∀ j, total (f j) = s + subtotal (finish ∘ f) j := by
  induction n generalizing s with
  | zero => simp [totalsOK]
  | succ n ih =>
    rw [List.ofFn_succ, totalsOK, Bool.and_eq_true, decide_eq_true_eq, ih, Fin.forall_fin_succ]
    have hz : subtotal (finish ∘ f) 0 = finish (f 0) := by
      simp [subtotal]
    have hs (j : Fin n) : subtotal (finish ∘ f) j.succ =
        finish (f 0) + subtotal (finish ∘ fun k : Fin n => f k.succ) j := by
      simp [subtotal, Fin.sum_univ_succ]
    rw [hz]
    constructor
    · rintro ⟨h, ht⟩
      exact ⟨h.symm, fun j => by rw [hs, ← Nat.add_assoc, h]; exact ht j⟩
    · rintro ⟨h, ht⟩
      exact ⟨h.symm, fun j => by rw [h, Nat.add_assoc, ← hs]; exact ht j⟩

private theorem check_ofFn {i : SingleServerUnitSetupTotalCompletionInstance}
    (f : Fin i.2.1.length → Row) :
    check i (List.ofFn f) = true ↔ WellFormed i ∧
      (∀ j, (f j).1 < i.1 ∧ start (f j) + 1 = processing (f j) ∧
        processing (f j) + i.2.1.get j = finish (f j) ∧ total (f j) ≤ i.2.2) ∧
      (∀ j, total (f j) = subtotal (finish ∘ f) j) ∧
      ∀ j k, total (f j) = total (f k) ∨ (start (f j) ≠ start (f k) ∧
        ((f j).1 ≠ (f k).1 ∨ finish (f j) ≤ start (f k) ∨ finish (f k) ≤ start (f j))) := by
  have hz : i.2.1.zip (List.ofFn f) = List.ofFn fun j => (i.2.1.get j, f j) := by
    apply List.ext_getElem <;> simp
  simp only [check, hz, List.length_ofFn, Bool.and_eq_true, totalsOK_iff, Nat.zero_add,
    List.all_eq_true, List.mem_ofFn, forall_exists_index]
  simp [WellFormed, jobOK, compatible, and_assoc, or_assoc, not_lt]

private theorem subtotal_strictMono {n : ℕ} {c : Fin n → ℕ} (hc : ∀ j, 0 < c j) :
    StrictMono (subtotal c) := by
  intro j k hjk
  apply Finset.sum_lt_sum
  · intro l _
    by_cases hl : l ≤ j
    · simp [hl, hl.trans hjk.le]
    · simp [hl]
  · exact ⟨k, Finset.mem_univ _, by simp [not_le.mpr hjk, hc]⟩

private theorem sum_le_of_subtotals {n K : ℕ} (c : Fin n → ℕ)
    (h : ∀ j, subtotal c j ≤ K) : ∑ j, c j ≤ K := by
  cases n with
  | zero => simp
  | succ n => simpa [subtotal, Fin.le_last] using h (Fin.last n)

private theorem check_sound {i : SingleServerUnitSetupTotalCompletionInstance} {rs : List Row}
    (h : check i rs = true) : WellFormed i ∧ SingleServerUnitSetupTotalCompletionFeasible i := by
  have hl : rs.length = i.2.1.length := by
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.2.1.symm
  let f := fun j : Fin i.2.1.length => rs.get (j.cast hl.symm)
  rw [← List.ofFn_get rs, List.ofFn_congr hl, check_ofFn] at h
  obtain ⟨hw, hj, ht, hp⟩ := h
  have hfinish (j) : start (f j) + 1 + i.2.1.get j = finish (f j) := by
    rw [(hj j).2.1, (hj j).2.2.1]
  have hm : StrictMono (subtotal (finish ∘ f)) := by
    apply subtotal_strictMono
    intro j
    rw [Function.comp_apply, ← hfinish]
    omega
  have hpair (j k) (hne : j ≠ k) := (hp j k).resolve_left fun he =>
    hne (hm.injective ((ht j).symm.trans (he.trans (ht k))))
  refine ⟨hw, fun j => ⟨(f j).1, (hj j).1⟩, start ∘ f, fun j k hne => (hpair j k hne).1,
    fun j k hne he => ?_, ?_⟩
  · simp only [Function.comp_apply, hfinish]
    exact (hpair j k hne).2.resolve_left (not_not.mpr (congrArg Fin.val he))
  · simp only [Function.comp_apply, hfinish]
    exact sum_le_of_subtotals (finish ∘ f) fun j => (ht j).symm ▸ (hj j).2.2.2

private theorem check_complete {i : SingleServerUnitSetupTotalCompletionInstance}
    (hw : WellFormed i) (hs : SingleServerUnitSetupTotalCompletionFeasible i) :
    ∃ f : Fin i.2.1.length → Row, check i (List.ofFn f) = true := by
  obtain ⟨μ, t, hserver, hmachine, hsum⟩ := hs
  let c := fun j => t j + 1 + i.2.1.get j
  let f : Fin i.2.1.length → Row := fun j => (μ j, t j, t j + 1, c j, subtotal c j)
  refine ⟨f, (check_ofFn f).2 ⟨hw, fun j => ⟨(μ j).isLt, rfl, rfl, ?_⟩,
    fun _ => rfl, fun j k => ?_⟩⟩
  · change subtotal c j ≤ i.2.2
    refine le_trans ?_ hsum
    unfold subtotal
    exact Finset.sum_le_sum fun l _ => by split <;> simp [c]
  · by_cases h : j = k
    · exact Or.inl (by rw [h])
    refine Or.inr ⟨hserver j k h, ?_⟩
    exact or_iff_not_imp_left.mpr fun he => hmachine j k h (Fin.ext (not_not.mp he))

/-! ### The verifier on raw bit strings -/

private def readRow (b : List Bool) : Row :=
  (decodeNat (firstFrame b), decodeNat (firstFrame (afterFrame b)),
    decodeNat (firstFrame (afterFrame (afterFrame b))),
    decodeNat (firstFrame (afterFrame (afterFrame (afterFrame b)))),
    decodeNat (afterFrame (afterFrame (afterFrame (afterFrame b)))))

private def jobRaw (x p b : List Bool) : Bool :=
  jobOK (decodeNat (firstFrame x)) (decodeNat (afterFrame (afterFrame x))) (decodeNat p)
    (readRow b)

-- An empty initial frame supplies total zero. The empty final frame asks for no further sum.
private def stepRaw (_ a b : List Bool) : Bool :=
  b.isEmpty || decide (total (readRow a) + finish (readRow b) = total (readRow b))

private def pairRaw (a b : List Bool) : Bool := compatible (readRow a) (readRow b)

private def checkRaw (x w : List Bool) : Bool :=
  decide (0 < decodeNat (firstFrame x)) && all2 jobRaw x (firstFrame (afterFrame x)) w &&
    all2 stepRaw [] (delimit [] ++ w) (w ++ delimit []) &&
    allF (fun rows a => allF pairRaw a rows) w w

private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := SingleServerUnitSetupTotalCompletionInstance) q.1).isSome &&
    (bitDecode (α := List Row) q.2).isSome && checkRaw q.1 q.2

private theorem readRow_eq {b : List Bool} {r : Row} (h : bitDecode b = some r) :
    readRow b = r := by
  obtain ⟨m, t, s, c, u⟩ := r
  obtain ⟨hm, h₁⟩ := decode_pair_fields h
  obtain ⟨ht, h₂⟩ := decode_pair_fields h₁
  obtain ⟨hs, h₃⟩ := decode_pair_fields h₂
  obtain ⟨hc, hu⟩ := decode_pair_fields h₃
  simp only [readRow, Option.some.inj hm, Option.some.inj ht, Option.some.inj hs,
    Option.some.inj hc, Option.some.inj hu]

private theorem steps_eq {bs : List (List Bool)} {rs : List Row}
    (h : List.Forall₂ (fun b r => bitDecode b = some r) bs rs) (a : List Bool) :
    consec (stepRaw []) a bs = totalsOK (total (readRow a)) rs := by
  induction h generalizing a with
  | nil => rfl
  | @cons b r bs rs hb _ ih =>
    have hne : b ≠ [] := by
      rintro rfl
      have hn : bitDecode (α := Row) [] = none := rfl
      rw [hn] at hb
      cases hb
    have he : b.isEmpty = false := by simpa using hne
    simp [consec, stepRaw, he, ih, readRow_eq hb, totalsOK]

private theorem steps_decode {w : List Bool} {rs : List Row} (hw : bitDecode w = some rs) :
    all2 stepRaw [] (delimit [] ++ w) (w ++ delimit []) = totalsOK 0 rs := by
  obtain ⟨bs, rfl, hb⟩ := blocks_of_decode hw
  have h := all2_frames stepRaw [] ([] :: bs) (bs ++ [[]])
  rw [zip_all_eq_consec, steps_eq hb] at h
  simpa [show total (readRow []) = 0 from rfl] using h

private theorem checkRaw_eq {x w : List Bool} {i : SingleServerUnitSetupTotalCompletionInstance}
    {rs : List Row} (hx : bitDecode x = some i) (hw : bitDecode w = some rs) :
    checkRaw x w = check i rs := by
  obtain ⟨m, ps, K⟩ := i
  obtain ⟨hm, hx'⟩ := decode_pair_fields hx
  obtain ⟨hp, hK⟩ := decode_pair_fields hx'
  rw [checkRaw, Option.some.inj hm, steps_decode hw,
    all2_decode (Q := jobOK m K) hp hw (fun p b n r hn hr => by
      rw [jobRaw, Option.some.inj hm, Option.some.inj hK, Option.some.inj hn, readRow_eq hr]),
    allF_decode hw (fun a r ha => by
      rw [allF_decode hw (Q := compatible r) (fun b s hb => by
        rw [pairRaw, readRow_eq ha, readRow_eq hb])])]
  rfl

/-! ### Polynomial running time -/

private theorem polyJob : IsPolyTime fun s =>
    jobRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
  have x := polyFirstFrame
  have b := polyAfterFrame.comp polyAfterFrame
  have t := b.comp polyAfterFrame
  have u := t.comp polyAfterFrame
  have c := u.comp polyAfterFrame
  have h₁ := polyNatLt (b.comp polyFirstFrame) (x.comp polyFirstFrame)
  have h₂ := polyAddEq (t.comp polyFirstFrame) (polyConst [true]) (u.comp polyFirstFrame)
  have h₃ := polyAddEq (u.comp polyFirstFrame) (polyAfterFrame.comp polyFirstFrame)
    (c.comp polyFirstFrame)
  have h₄ := polyNotB (polyNatLt (x.comp b) (c.comp polyAfterFrame))
  exact combine Bool.and (combine Bool.and (combine Bool.and h₁ h₂) h₃) h₄

private theorem polyStep : IsPolyTime fun s =>
    stepRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
  have a := polyAfterFrame.comp polyFirstFrame
  have b := polyAfterFrame.comp polyAfterFrame
  have drop3 := b.comp polyAfterFrame
  exact combine Bool.or (b.comp polyIsEmpty)
    (polyAddEq ((a.comp drop3).comp polyAfterFrame) ((b.comp drop3).comp polyFirstFrame)
      ((b.comp drop3).comp polyAfterFrame))

private theorem polyPairRaw : IsPolyTime fun s => pairRaw (firstFrame s) (afterFrame s) := by
  have a := polyFirstFrame
  have b := polyAfterFrame
  have ta := (a.comp b).comp a
  have tb := (b.comp b).comp a
  have drop3 := (b.comp b).comp b
  have ca := a.comp drop3
  have cb := b.comp drop3
  exact combine Bool.or (polyNatEq (ca.comp b) (cb.comp b))
    (combine Bool.and (polyNotB (polyNatEq ta tb))
      (combine Bool.or (combine Bool.or (polyNotB (polyNatEq (a.comp a) (b.comp a)))
        (polyNotB (polyNatLt tb (ca.comp a)))) (polyNotB (polyNatLt ta (cb.comp a)))))

private theorem polyCheckRaw {x w : List Bool → List Bool} (hx : IsPolyTime x)
    (hw : IsPolyTime w) : IsPolyTime fun s => checkRaw (x s) (w s) := by
  have pos := polyNatLt (polyConst []) (hx.comp polyFirstFrame)
  have jobs := polyAll2 polyJob hx ((hx.comp polyAfterFrame).comp polyFirstFrame) hw
  have steps := polyAll2 polyStep (polyConst []) (polyPack (polyConst []) hw)
    (polyAppend hw (polyConst (delimit [])))
  have pairs := polyAllF (P := fun rows a => allF pairRaw a rows)
    (polyAllF polyPairRaw polyAfterFrame polyFirstFrame) hw hw
  exact combine Bool.and (combine Bool.and (combine Bool.and pos jobs) steps) pairs

private theorem polyVerify : IsPolyTime verify := by
  have input : PolyDecodable SingleServerUnitSetupTotalCompletionInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      polyDecodable_nat)
  have row : PolyDecodable Row := polyDecodable_prod polyDecodable_nat (polyDecodable_prod
    polyDecodable_nat (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
      polyDecodable_nat)))
  have unpack : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp unpack
  have w := polyAfterFrame.comp unpack
  refine polyFromRaw (combine Bool.and (combine Bool.and (input _ x)
    (polyDecodable_list row _ w)) (polyCheckRaw x w)) ?_
  rintro ⟨a, b⟩
  simp only [show bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b from rfl,
    Function.comp_apply, firstFrame_delimit, afterFrame_delimit, StreamScan.unframeBits_encode,
    verify]

/-! ### Certificate length and membership -/

private theorem rows_length_le (rs : List Row) (b : ℕ)
    (h : ∀ r ∈ rs, (bitEncode r).length ≤ 9 * b + 4) :
    (bitEncode rs).length ≤ rs.length * (18 * b + 9) := by
  induction rs with
  | nil => exact Nat.zero_le _
  | cons r rs ih =>
    have hr := h r List.mem_cons_self
    have ht := ih fun a ha => h a (List.mem_cons_of_mem _ ha)
    change (delimit (bitEncode r) ++ bitEncode rs).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul]
    omega

private theorem certificate_length {x : List Bool}
    {i : SingleServerUnitSetupTotalCompletionInstance} (hx : bitDecode x = some i)
    {f : Fin i.2.1.length → Row}
    (h : check i (List.ofFn f) = true) :
    (bitEncode (List.ofFn f)).length ≤ x.length * (18 * (x.length + 1) + 9) := by
  have hn := decoded_middle_list_length_le hx
  have sizes : i.1.size ≤ x.length + 1 ∧ i.2.2.size ≤ x.length + 1 := by
    obtain ⟨m, ps, K⟩ := i
    obtain ⟨a, y, rfl, ha, hy⟩ := decoded_pair_parts hx
    obtain ⟨p, b, rfl, _, hb⟩ := decoded_pair_parts hy
    have h₁ := size_decodeNat_le a
    have h₂ := size_decodeNat_le b
    rw [Option.some.inj ha] at h₁
    rw [Option.some.inj hb] at h₂
    simp only [List.length_append, length_delimit]
    omega
  refine le_trans (rows_length_le _ (x.length + 1) ?_)
    (Nat.mul_le_mul_right _ (by simpa using hn))
  intro r hr
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
  obtain ⟨_, hj, hu, _⟩ := (check_ofFn f).mp h
  obtain ⟨hm, ht, hc, hK⟩ := hj j
  have hle : finish (f j) ≤ total (f j) := by
    rw [hu, subtotal]
    have hsingle := Finset.single_le_sum (f := fun k => if k ≤ j then finish (f k) else 0)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    simpa using hsingle
  have hsize {v : ℕ} (hv : v ≤ i.2.2) := (Nat.size_le_size hv).trans sizes.2
  have h₁ := (Nat.size_le_size hm.le).trans sizes.1
  have h₂ := hsize (v := start (f j)) (by omega)
  have h₃ := hsize (v := processing (f j)) (by omega)
  have h₄ := hsize (hle.trans hK)
  have h₅ := hsize hK
  change (delimit (bitEncode (f j).1) ++ (delimit (bitEncode (start (f j))) ++
    (delimit (bitEncode (processing (f j))) ++ (delimit (bitEncode (finish (f j))) ++
      bitEncode (total (f j)))))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  omega

/-- **PARALLEL MACHINES WITH A SINGLE SERVER, unit setups, total completion time
(`P;S1|s_i=1|ΣC_i`) belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem singleServerUnitSetupTotalCompletion_mem_NP :
    singleServerUnitSetupTotalCompletionDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.X * (Polynomial.C 18 * (Polynomial.X + 1) + Polynomial.C 9),
    verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := SingleServerUnitSetupTotalCompletionInstance) x with
  | none => simp [singleServerUnitSetupTotalCompletionDec, hx, verify]
  | some i =>
    simp only [singleServerUnitSetupTotalCompletionDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hs⟩
      obtain ⟨f, hf⟩ := check_complete hw hs
      refine ⟨bitEncode (List.ofFn f), ?_, ?_⟩
      · simpa using certificate_length hx hf
      · simp [verify, hx, bitDecode_bitEncode, checkRaw_eq hx (bitDecode_bitEncode _), hf]
    · rintro ⟨w, _, hv⟩
      cases hw : bitDecode (α := List Row) w with
      | none => simp [verify, hw] at hv
      | some rs =>
        apply check_sound (rs := rs)
        simpa [verify, hx, hw, checkRaw_eq hx hw] using hv

end MetaMathlibExt.Complexity.NPComplete.SingleServerUnitSetupTotalCompletion
