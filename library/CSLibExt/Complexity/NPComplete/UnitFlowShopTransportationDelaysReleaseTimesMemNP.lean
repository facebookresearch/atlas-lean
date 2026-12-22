/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnitFlowShopTransportationDelaysReleaseTimesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.BigOperators.Fin

/-!
# Unit flow shop with transportation delays and release dates belongs to NP

In input order, each job reports its two starts `a, b`, its earliest possible second start
`d = a + t + 1` given the first start, and the running total `p` of second completions. The
running total serves two purposes: adjacent rows certify the sum, and since each completion
is positive, the total uniquely identifies a row even when two jobs have identical input data.
Thus two nested loops can check that different jobs never report equal starts on one machine.

Both additions have the form `x + y + 1 = z`, tested by selecting all three summands in the
SUBSET-SUM verifier. All four numbers per job are bounded by the binary input bound.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnitFlowShopTransportationDelaysReleaseTimes

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.Karp
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Input := UnitFlowShopTransportationDelaysReleaseTimesInstance
private abbrev Row := ℕ × ℕ × ℕ × ℕ
private abbrev total (r : Row) := r.2.2.2

private def fits (j : ℕ × ℕ) (r : Row) : Bool :=
  !decide (r.1 < j.1) && decide (r.1 + j.2 + 1 = r.2.2.1) && !decide (r.2.1 < r.2.2.1)

private def apart (r s : Row) : Bool :=
  decide (total r = total s) || (!decide (r.1 = s.1) && !decide (r.2.1 = s.2.1))

-- Starting from `p`, read the running totals up to the final comparison with `k`.
private def Chain (k : ℕ) : ℕ → List Row → Prop
  | p, [] => p ≤ k
  | p, r :: rs => p + r.2.1 + 1 = total r ∧ Chain k (total r) rs

private theorem chain_bounds {n k p : ℕ} {r : Fin n → Row} (h : Chain k p (List.ofFn r)) :
    p + ∑ j, ((r j).2.1 + 1) ≤ k ∧ (∀ j, p < total (r j) ∧ total (r j) ≤ k) ∧
      Function.Injective (fun j => total (r j)) := by
  induction n generalizing p with
  | zero =>
    simp only [List.ofFn_zero, Chain] at h
    exact ⟨by simpa using h, fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
  | succ n ih =>
    rw [List.ofFn_succ, Chain] at h
    obtain ⟨hs, hb, hi⟩ := ih h.2
    have hfirst := h.1
    refine ⟨?_, ?_, ?_⟩
    · rw [Fin.sum_univ_succ]
      omega
    · intro j
      cases j using Fin.cases with
      | zero => omega
      | succ j => have := hb j; omega
    · intro j l he
      cases j using Fin.cases <;> cases l using Fin.cases
      · rfl
      · exact False.elim ((hb _).1.ne he)
      · exact False.elim ((hb _).1.ne' he)
      · exact congrArg Fin.succ (hi he)

private theorem supply_totals {n k p : ℕ} (a b d : Fin n → ℕ)
    (hs : p + ∑ j, (b j + 1) ≤ k) :
    ∃ t : Fin n → ℕ, Chain k p (List.ofFn fun j => (a j, b j, d j, t j)) := by
  induction n generalizing p with
  | zero => exact ⟨Fin.elim0, by simpa [Chain] using hs⟩
  | succ n ih =>
    rw [Fin.sum_univ_succ] at hs
    obtain ⟨t, ht⟩ := ih (p := p + b 0 + 1) (fun j => a j.succ) (fun j => b j.succ)
      (fun j => d j.succ) (by omega)
    refine ⟨Fin.cons (p + b 0 + 1) t, ?_⟩
    simp only [List.ofFn_succ, Chain, total, Fin.cons_zero, Fin.cons_succ, true_and]
    exact ht

private def Pass (i : Input) (r : Job i → Row) : Prop :=
  (∀ j, fits (i.1.get j) (r j) = true) ∧ Chain i.2 0 (List.ofFn r) ∧
    ∀ j l, apart (r j) (r l) = true

private theorem feasible_iff (i : Input) :
    UnitFlowShopTransportationDelaysReleaseTimesFeasible i ↔ ∃ r, Pass i r := by
  constructor
  · rintro ⟨σ, ⟨hm, hd⟩, hr, hs⟩
    let d := fun j => σ 0 j + delay i j + 1
    obtain ⟨t, ht⟩ := supply_totals (p := 0) (σ 0) (σ 1) d (by simpa using hs :
      0 + ∑ j, (σ 1 j + 1) ≤ i.2)
    refine ⟨fun j => (σ 0 j, σ 1 j, d j, t j), fun j => ?_, ht, fun j l => ?_⟩
    · simp only [fits, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        decide_eq_true_eq, not_lt]
      refine ⟨⟨hr j, rfl⟩, ?_⟩
      unfold d
      rw [Nat.add_right_comm]
      exact hd j
    · by_cases e : j = l
      · simp [apart, e]
      · simp [apart, (hm 0).1.ne e, (hm 1).1.ne e]
  · rintro ⟨r, hfit, hc, ha⟩
    obtain ⟨hs, -, hi⟩ := chain_bounds hc
    simp only [fits, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq, not_lt] at hfit
    have hne (j l : Job i) (e : j ≠ l) :
        (r j).1 ≠ (r l).1 ∧ (r j).2.1 ≠ (r l).2.1 := by
      have ht : total (r j) ≠ total (r l) := hi.ne e
      simpa [apart, ht] using ha j l
    let σ : Fin 2 → Job i → ℕ := fun m j => if m = 0 then (r j).1 else (r j).2.1
    refine ⟨σ, ⟨fun m => ⟨?_, fun _ _ h => h⟩, fun j => ?_⟩, fun j => (hfit j).1.1, ?_⟩
    · intro j l he
      by_contra e
      unfold σ at he
      split at he
      · exact (hne j l e).1 he
      · exact (hne j l e).2 he
    · change (r j).1 + 1 + (i.1.get j).2 ≤ (r j).2.1
      have := hfit j
      omega
    · rw [Nat.zero_add] at hs
      exact hs

/-! ## Reading the certificate on raw bit strings -/

private def readRow (s : List Bool) : Row :=
  (decodeNat (firstFrame s), decodeNat (firstFrame (afterFrame s)),
    decodeNat (firstFrame (afterFrame (afterFrame s))),
    decodeNat (afterFrame (afterFrame (afterFrame s))))

private theorem readRow_eq {s : List Bool} {r : Row} (h : bitDecode s = some r) :
    readRow s = r := by
  obtain ⟨a, b, d, p⟩ := r
  obtain ⟨ha, h'⟩ := decode_pair_fields h
  obtain ⟨hb, h''⟩ := decode_pair_fields h'
  obtain ⟨hd, hp⟩ := decode_pair_fields h''
  exact Prod.ext (Option.some.inj ha) (Prod.ext (Option.some.inj hb)
    (Prod.ext (Option.some.inj hd) (Option.some.inj hp)))

private def jobTest (_ x y : List Bool) : Bool :=
  fits (decodeNat (firstFrame x), decodeNat (afterFrame x)) (readRow y)

-- The empty payload marks the end. No row has this encoding, even a row of zeros.
private def step (bound u v : List Bool) : Bool :=
  if v.isEmpty then !decide (decodeNat bound < total (readRow u))
  else decide (total (readRow u) + (readRow v).2.1 + 1 = total (readRow v))

private def conflictsFree (w u : List Bool) : Bool :=
  allF (fun x y => apart (readRow x) (readRow y)) u w

private def verify (q : List Bool × List Bool) : Bool :=
  let (x, w) := q
  (bitDecode (α := Input) x).isSome && (bitDecode (α := List Row) w).isSome &&
    all2 jobTest [] (firstFrame x) w &&
    all2 step (afterFrame x) (delimit [] ++ w) (w ++ delimit []) &&
    allF conflictsFree w w

private theorem steps_iff {w : List Bool} {rs : List Row} (hw : bitDecode w = some rs)
    (bound : List Bool) :
    all2 step bound (delimit [] ++ w) (w ++ delimit []) = true ↔ Chain (decodeNat bound) 0 rs := by
  change (undelimitBlocks w).bind (List.mapM bitDecode) = some rs at hw
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hw
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  have hs (u : List Bool) :
      (((u :: bs).zip (bs ++ [[]])).all fun z => step bound z.1 z.2) = true ↔
        Chain (decodeNat bound) (total (readRow u)) rs := by
    clear hb hm hw
    induction hf generalizing u with
    | nil => simp [step, Chain]
    | @cons b r bs rs h _ ih =>
      have hn : b ≠ [] := by
        intro he
        subst b
        contradiction
      simp only [List.cons_append, List.zip_cons_cons, List.all_cons, Bool.and_eq_true, ih,
        Chain, readRow_eq h]
      simp [step, hn, readRow_eq h]
  have he := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb
  have ht := all2_frames step bound ([] :: bs) (bs ++ [[]])
  simp only [List.map_cons, List.map_append, List.map_nil, List.flatten_cons, List.flatten_append,
    List.flatten_nil, List.append_nil, ← he, List.length_cons, List.length_append, List.length_nil,
    Nat.zero_add, decide_true, Bool.true_and] at ht
  rw [ht]
  exact hs []

private theorem verify_iff {x w : List Bool} {i : Input} {rs : List Row}
    (hx : bitDecode x = some i) (hw : bitDecode w = some rs) :
    verify (x, w) = true ↔ ∃ r : Job i → Row, List.ofFn r = rs ∧ Pass i r := by
  obtain ⟨hj, hk⟩ := decode_pair_fields hx
  have hk' : decodeNat (afterFrame x) = i.2 := Option.some.inj hk
  have hjobs := all2_decode (P := jobTest) (Q := fits) (c := []) hj hw fun a b j r ha hb => by
    obtain ⟨hu, hv⟩ := decode_pair_fields ha
    rw [jobTest, readRow_eq hb, (Option.some.inj hu : decodeNat (firstFrame a) = j.1),
      (Option.some.inj hv : decodeNat (afterFrame a) = j.2)]
  have hpairs : allF conflictsFree w w = rs.all (fun r => rs.all (apart r)) := by
    apply allF_decode hw
    intro u r hu
    exact allF_decode hw fun v s hv => by simp [readRow_eq hu, readRow_eq hv]
  simp only [verify, hx, hw, Option.isSome_some, hjobs, hpairs, Bool.and_eq_true, true_and,
    decide_eq_true_eq, steps_iff hw, hk', List.all_eq_true]
  have hz (r : Job i → Row) : i.1.zip (List.ofFn r) = List.ofFn (fun j => (i.1.get j, r j)) := by
    apply List.ext_getElem
    · simp
    · intro j h₁ h₂
      rw [List.getElem_zip, List.getElem_ofFn, List.getElem_ofFn]
      rfl
  constructor
  · rintro ⟨⟨⟨hl, hjr⟩, hc⟩, ha⟩
    let r : Job i → Row := fun j => rs.get (Fin.cast hl j)
    have he : List.ofFn r = rs := (List.ofFn_congr hl.symm rs.get).symm.trans (List.ofFn_get rs)
    rw [← he, hz] at hjr
    rw [← he] at hc ha
    exact ⟨r, he, fun j => hjr _ (List.mem_ofFn.mpr ⟨j, rfl⟩), hc,
      fun j l => ha _ (List.mem_ofFn.mpr ⟨j, rfl⟩) _ (List.mem_ofFn.mpr ⟨l, rfl⟩)⟩
  · rintro ⟨r, rfl, hf, hc, ha⟩
    rw [hz]
    refine ⟨⟨⟨by simp, fun z hz' => ?_⟩, hc⟩, fun a ha' b hb' => ?_⟩
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hz'
      exact hf j
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha'
      obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hb'
      exact ha j l

/-! ## Polynomial running time -/

-- Normalise every operand: a noncanonical payload need not be a valid SUBSET-SUM numeral.
private theorem polyAddOne {a b c : List Bool → List Bool} (ha : IsPolyTime a)
    (hb : IsPolyTime b) (hc : IsPolyTime c) :
    IsPolyTime fun x => decide (decodeNat (a x) + decodeNat (b x) + 1 = decodeNat (c x)) := by
  have hn := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have he : IsPolyTime fun x =>
      encodeSS [decodeNat (a x), decodeNat (b x), 1] (decodeNat (c x)) := by
    have h := polyPack (hc.comp hn) (polyPack (ha.comp hn)
      (polyPack (hb.comp hn) (polyConst (delimit (encodeNat 1)))))
    simpa [encodeSS, Function.comp_def,
      Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode] using h
  have h := (polyPair he (polyConst [true, true, true])).comp isPolyTime_ssCheck
  convert h using 2 with x
  rw [Bool.eq_iff_iff]
  simp [SSVerify.ssCheck_encode, SSVerify.pick, Nat.add_assoc]

private theorem polyVerify : IsPolyTime verify := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have u := g.comp f
  have v := g.comp g
  have hjob : IsPolyTime fun s => jobTest (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.and (combine Bool.and (polyNotB (polyNatLt (v.comp f) (u.comp f)))
      (polyAddOne (v.comp f) (u.comp g) (v.comp (g.comp u))))
      (polyNotB (polyNatLt (v.comp u) (v.comp (g.comp u))))
  have hstep : IsPolyTime fun s => step (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyIteB (v.comp polyIsEmpty) (polyNotB (polyNatLt f (u.comp (g.comp v))))
      (polyAddOne (u.comp (g.comp v)) (v.comp u) (v.comp (g.comp v)))
  have hcmp : IsPolyTime fun s => apart (readRow (firstFrame s)) (readRow (afterFrame s)) :=
    combine Bool.or (polyNatEq (f.comp (g.comp v)) (g.comp (g.comp v)))
      (combine Bool.and (polyNotB (polyNatEq (f.comp f) u))
        (polyNotB (polyNatEq (f.comp u) (g.comp u))))
  have hrow : IsPolyTime fun s => conflictsFree (firstFrame s) (afterFrame s) :=
    polyAllF (P := fun x y => apart (readRow x) (readRow y)) hcmp g f
  have hpair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hi : PolyDecodable Input := polyDecodable_prod (polyDecodable_list hpair) polyDecodable_nat
  have hr : PolyDecodable (List Row) := polyDecodable_list
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat hpair))
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := f.comp hu
  have w := g.comp hu
  have ht := combine Bool.and (hi _ x) (hr _ w)
  have hl := combine Bool.and ht (polyAll2 hjob (polyConst []) (x.comp f) w)
  have hc := polyAll2 hstep (x.comp g) (polyPack (polyConst []) w)
    (polyAppend w (polyConst (delimit [])))
  refine polyFromRaw (combine Bool.and (combine Bool.and hl hc) (polyAllF hrow w w)) ?_
  rintro ⟨a, b⟩
  have he : bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

/-! ## Certificate size -/

private theorem short {x : List Bool} {i : Input} (hx : bitDecode x = some i)
    {r : Job i → Row} (h : Pass i r) :
    (bitEncode (List.ofFn r)).length ≤ 21 * (x.length + 1) ^ 2 := by
  have hn := Cslib.Complexity.PolynomialEncoding.decoded_fst_list_length_le hx
  have hk : i.2.size ≤ x.length + 1 := by
    have hd : decodeNat (afterFrame x) = i.2 := Option.some.inj (decode_pair_fields hx).2
    have hs := Cslib.Complexity.FramedCNF.length_normalizeNat_le (afterFrame x)
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, hd,
      BinaryNatEncoding.length_encodeNat] at hs
    exact hs.trans (Nat.add_le_add_right (length_afterFrame_le x) 1)
  obtain ⟨hs, hb, -⟩ := chain_bounds h.2.1
  have hrow (y : Row) (hy : y ∈ List.ofFn r) : (bitEncode y).length ≤ 7 * i.2.size + 3 := by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy
    have hf := h.1 j
    simp only [fits, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq, not_lt] at hf
    have hj : (r j).2.1 + 1 ≤ ∑ l, ((r l).2.1 + 1) :=
      Finset.single_le_sum (f := fun l => (r l).2.1 + 1) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j)
    rw [Nat.zero_add] at hs
    have hjk : (r j).2.1 + 1 ≤ i.2 := hj.trans hs
    have ha := Nat.size_le_size (show (r j).1 ≤ i.2 by omega)
    have hb' := Nat.size_le_size (show (r j).2.1 ≤ i.2 by omega)
    have hd := Nat.size_le_size (show (r j).2.2.1 ≤ i.2 by omega)
    have hp := Nat.size_le_size (hb j).2
    change (delimit (bitEncode (r j).1) ++ (delimit (bitEncode (r j).2.1) ++
      (delimit (bitEncode (r j).2.2.1) ++ bitEncode (total (r j))))).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    omega
  have hl (rs : List Row) (hr : ∀ y ∈ rs, (bitEncode y).length ≤ 7 * i.2.size + 3) :
      (bitEncode rs).length ≤ rs.length * (14 * i.2.size + 7) := by
    induction rs with
    | nil => simp; rfl
    | cons y rs ih =>
      change (delimit (bitEncode y) ++ bitEncode rs).length ≤ _
      rw [List.length_append, length_delimit, List.length_cons, Nat.add_mul, Nat.one_mul]
      have := hr y List.mem_cons_self
      have := ih fun z hz => hr z (List.mem_cons_of_mem _ hz)
      omega
  apply (hl _ hrow).trans
  rw [List.length_ofFn]
  calc
    _ ≤ x.length * (14 * (x.length + 1) + 7) := Nat.mul_le_mul hn (by omega)
    _ ≤ _ := by nlinarith

/-- **FLOW SHOP WITH TRANSPORTATION DELAYS `F2|p_ij=1;t_i;r_i|∑ C_i` belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem unitFlowShopTransportationDelaysReleaseTimes_mem_NP :
    unitFlowShopTransportationDelaysReleaseTimesDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 21 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Input) x with
  | none => simp [unitFlowShopTransportationDelaysReleaseTimesDec, hx, verify]
  | some i =>
    simp only [unitFlowShopTransportationDelaysReleaseTimesDec, hx, decide_eq_true_eq,
      WellFormed, true_and, feasible_iff]
    constructor
    · rintro ⟨r, hr⟩
      exact ⟨bitEncode (List.ofFn r), by simpa using short hx hr,
        (verify_iff hx (bitDecode_bitEncode _)).2 ⟨r, rfl, hr⟩⟩
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := List Row) w with
      | none => simp [verify, hw] at hv
      | some rs =>
        obtain ⟨r, -, hr⟩ := (verify_iff hx hw).1 hv
        exact ⟨r, hr⟩

end MetaMathlibExt.Complexity.NPComplete.UnitFlowShopTransportationDelaysReleaseTimes
