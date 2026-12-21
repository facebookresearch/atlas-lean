/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoMachineOpenShopEqualDelaysDefs
public import CSLibExt.Computability.Complexity.Defs
import MathlibExt.Computability.TuringMachine.Iteration
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# TWO-MACHINE OPEN SHOP WITH EQUAL DELAYS belongs to NP

The certificate lists the two processing intervals of each job, in input order, and the
end of the compulsory wait after its first operation. All five times are at most the deadline.
The same binary addition and comparison test checks processing and waiting intervals.

The verifier reads jobs and entries in lockstep. To check machine conflicts it compares each
entry with its strict suffix, removing the entry only on success. This compares distinct
positions even when their contents agree, without a job numbering in the certificate.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TwoMachineOpenShopEqualDelays

open TwoMachineFlowShopTwoDelayValues (TwoMachineFlowShopTwoDelayValuesInstance)
open TwoMachineOpenShopTwoDelayValues (TwoMachineOpenShopTwoDelayValuesFeasible)
open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private abbrev Job := ℕ × ℕ × ℕ
private abbrev Entry := (ℕ × ℕ) × (ℕ × ℕ) × ℕ
private abbrev Bits := List Bool

/-! ### The certificate on decoded instances -/

private def fits (s p f k : ℕ) : Bool := decide (s + p = f) && !decide (k < f)

private def jobOK (t k : ℕ) (j : Job) (e : Entry) : Bool :=
  decide (j.2.2 = t) && fits e.1.1 j.1 e.1.2 k && fits e.2.1.1 j.2.1 e.2.1.2 k &&
    (fits e.1.2 t e.2.2 e.2.1.1 || fits e.2.1.2 t e.2.2 e.1.1)

private def apart (a b : ℕ × ℕ) : Bool := !decide (b.1 < a.2) || !decide (a.1 < b.2)

private def separate (a b : Entry) : Bool := apart a.1 b.1 && apart a.2.1 b.2.1

private def Valid (i : TwoMachineFlowShopTwoDelayValuesInstance) (C : List Entry) : Prop :=
  i.1 = i.2.1 ∧ i.2.2.1.length = C.length ∧
    ((i.2.2.1.zip C).all fun p => jobOK i.1 i.2.2.2 p.1 p.2) = true ∧
    C.Pairwise (fun a b => separate a b = true)

private def atJob (C : List Entry) (j : ℕ) := C.getD j ((0, 0), (0, 0), 0)

private theorem Valid.job {i C} (h : Valid i C) (j : ℕ) (hj : j < i.2.2.1.length) :
    jobOK i.1 i.2.2.2 (i.2.2.1.getD j (0, 0, 0)) (atJob C j) = true := by
  have hc : j < C.length := h.2.1 ▸ hj
  have hz : j < (i.2.2.1.zip C).length := by simp [hj, hc]
  have hp := List.all_eq_true.mp h.2.2.1 _ (List.getElem_mem hz)
  rw [List.getElem_zip] at hp
  rw [atJob, List.getD_eq_getElem _ _ hc, List.getD_eq_getElem _ _ hj]
  exact hp

private theorem Valid.sound {i C} (h : Valid i C) :
    WellFormed i ∧ TwoMachineOpenShopTwoDelayValuesFeasible i := by
  have hj := h.job
  simp only [jobOK, fits, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt] at hj
  have hm (j k : ℕ) (hj' : j < i.2.2.1.length) (hk : k < i.2.2.1.length) (hne : j ≠ k) :
      separate (atJob C j) (atJob C k) = true := by
    have hjc : j < C.length := h.2.1 ▸ hj'
    have hkc : k < C.length := h.2.1 ▸ hk
    rw [atJob, atJob, List.getD_eq_getElem _ _ hjc, List.getD_eq_getElem _ _ hkc]
    have hp := List.pairwise_iff_getElem.mp h.2.2.2
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hp j k hjc hkc hlt
    · simpa only [separate, apart, Bool.or_comm] using hp k j hkc hjc hlt
  simp only [separate, apart, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, Nat.not_lt] at hm
  refine ⟨⟨h.1, ?_⟩, fun j => (atJob C j).1.1, fun j => (atJob C j).2.1.1, ?_, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨j, hj', rfl⟩ := List.getElem_of_mem ha
    left
    simpa only [List.getD_eq_getElem _ _ hj'] using (hj j hj').1.1.1
  · intro j h₁
    specialize hj j h₁
    dsimp only
    omega
  · intro j h₁ k h₂ hne
    have ha := (hj j h₁).1.1.2.1
    have hb := (hj k h₂).1.1.2.1
    rw [ha, hb]
    exact (hm j k h₁ h₂ hne).1
  · intro j h₁ k h₂ hne
    rw [(hj j h₁).1.2.1, (hj k h₂).1.2.1]
    exact (hm j k h₁ h₂ hne).2
  · intro j h₁
    specialize hj j h₁
    dsimp only
    omega

private def record (j : Job) (a b : ℕ) : Entry :=
  ((a, a + j.1), (b, b + j.2.1),
    if a + j.1 + j.2.2 ≤ b then a + j.1 + j.2.2 else b + j.2.1 + j.2.2)

private theorem complete {i} (hw : WellFormed i) (hf : TwoMachineOpenShopTwoDelayValuesFeasible i) :
    ∃ C, Valid i C := by
  obtain ⟨a, b, hK, ha, hb, hd⟩ := hf
  let C := List.ofFn fun j : Fin i.2.2.1.length => record i.2.2.1[j.val] (a j) (b j)
  refine ⟨C, hw.1, by simp [C], List.all_eq_true.mpr ?_, List.pairwise_iff_getElem.mpr ?_⟩
  · intro p hp
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
    have hj' : j < i.2.2.1.length := by simpa [C] using hj
    have ht := hw.2 _ (List.getElem_mem hj')
    have he := hw.1
    specialize hK j hj'
    specialize hd j hj'
    rw [List.getD_eq_getElem _ _ hj'] at hK hd
    simp only [List.getElem_zip, C, List.getElem_ofFn, record, jobOK, fits, Bool.and_eq_true,
      Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
    have hdelay : i.2.2.1[j].2.2 = i.1 := ht.elim id (fun h => h.trans he.symm)
    rw [← hdelay]
    split <;> simp only [true_and, Nat.not_lt] <;> omega
  · intro j k hj hk hlt
    have hj' : j < i.2.2.1.length := by simpa [C] using hj
    have hk' : k < i.2.2.1.length := by simpa [C] using hk
    specialize ha j hj' k hk' hlt.ne
    specialize hb j hj' k hk' hlt.ne
    rw [List.getD_eq_getElem _ _ hj', List.getD_eq_getElem _ _ hk'] at ha hb
    simpa only [C, List.getElem_ofFn, record, separate, apart, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt] using And.intro ha hb

/-! ### Certificate size -/

private theorem Valid.small {i C} (h : Valid i C) {x : Bits} (hx : bitDecode x = some i) :
    (bitEncode C).length ≤ 39 * (x.length + 1) ^ 2 := by
  obtain ⟨t, u, js, k⟩ := i
  obtain ⟨p, r, rfl, -, hr⟩ := decoded_pair_parts hx
  obtain ⟨q, s, rfl, -, hs⟩ := decoded_pair_parts hr
  obtain ⟨b, d, rfl, hb, hd⟩ := decoded_pair_parts hs
  set n := (delimit p ++ (delimit q ++ (delimit b ++ d))).length + 1
  have hn : 0 < n := Nat.zero_lt_succ _
  have hk : k.size ≤ n := by
    have he : decodeNat d = k := Option.some.inj hd
    have hl := Cslib.Complexity.FramedCNF.length_normalizeNat_le d
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, he,
      BinaryNatEncoding.length_encodeNat] at hl
    simp only [n, List.length_append]
    omega
  have he : js.length = C.length := h.2.1
  have hc : C.length ≤ n := by
    have := decoded_list_length_le hb
    simp only [n, List.length_append, length_delimit]
    omega
  have bound : ∀ e ∈ C, (delimit (bitEncode e)).length ≤ 39 * n := by
    intro e hem
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hem
    have hj' : j < js.length := he.symm ▸ hj
    have hjob := h.job j hj'
    simp only [jobOK, atJob, List.getD_eq_getElem _ _ hj, fits, Bool.and_eq_true,
      Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at hjob
    have h₁ := (Nat.size_le_size (show C[j].1.1 ≤ k by omega)).trans hk
    have h₂ := (Nat.size_le_size (show C[j].1.2 ≤ k by omega)).trans hk
    have h₃ := (Nat.size_le_size (show C[j].2.1.1 ≤ k by omega)).trans hk
    have h₄ := (Nat.size_le_size (show C[j].2.1.2 ≤ k by omega)).trans hk
    have h₅ := (Nat.size_le_size (show C[j].2.2 ≤ k by omega)).trans hk
    change (delimit (delimit (bitEncode C[j].1) ++ (delimit (bitEncode C[j].2.1) ++
      bitEncode C[j].2.2))).length ≤ _
    simp only [length_delimit, List.length_append, BinaryNatEncoding.bitEncode_pair_nat_length,
      BinaryNatEncoding.length_bitEncode]
    omega
  suffices hl : (bitEncode C).length ≤ C.length * (39 * n) by
    calc
      _ ≤ n * (39 * n) := hl.trans (Nat.mul_le_mul_right _ hc)
      _ = 39 * n ^ 2 := by ring
  clear h he hc
  induction C with
  | nil => exact Nat.zero_le _
  | cons e C ih =>
    have hf := bound e (by simp)
    have hr := ih (fun a ha => bound a (List.mem_cons_of_mem _ ha))
    change (delimit (bitEncode e) ++ bitEncode C).length ≤ _
    rw [List.length_append, List.length_cons, Nat.succ_mul]
    omega

/-! ### The verifier on bit strings -/

private def readInterval (p : Bits) : ℕ × ℕ := (decodeNat (firstFrame p), decodeNat (afterFrame p))

private def readEntry (p : Bits) : Entry :=
  (readInterval (firstFrame p), readInterval (firstFrame (afterFrame p)),
    decodeNat (afterFrame (afterFrame p)))

private theorem readInterval_eq {p : Bits} {a : ℕ × ℕ} (h : bitDecode p = some a) :
    readInterval p = a := by
  obtain ⟨hs, hf⟩ := decode_pair_fields h
  exact Prod.ext (Option.some.inj hs) (Option.some.inj hf)

private theorem readEntry_eq {p : Bits} {e : Entry} (h : bitDecode p = some e) :
    readEntry p = e := by
  obtain ⟨ha, hr⟩ := decode_pair_fields h
  obtain ⟨hb, hd⟩ := decode_pair_fields hr
  exact Prod.ext (readInterval_eq ha) (Prod.ext (readInterval_eq hb) (Option.some.inj hd))

private def compatible (p q : Bits) : Bool := separate (readEntry p) (readEntry q)

/-- A conflicting head stays in place, so no later iteration can erase the conflict. -/
private def peel (w : Bits) : Bits :=
  if allF compatible (firstFrame w) (afterFrame w) then afterFrame w else w

private theorem peel_iff {bs : List Bits} {C : List Entry}
    (h : List.Forall₂ (fun b e => bitDecode b = some e) bs C) (n : ℕ) (hn : C.length ≤ n) :
    peel^[n] (bs.map delimit).flatten = [] ↔ C.Pairwise (fun a b => separate a b = true) := by
  induction h generalizing n with
  | nil =>
    rw [List.map_nil, List.flatten_nil, Function.iterate_fixed (show peel [] = [] by rfl)]
    simp
  | @cons p e bs C hp hs ih =>
    have hC : bitDecode (α := List Entry) (bs.map delimit).flatten = some C := by
      change (undelimitBlocks (bs.map delimit).flatten).bind (List.mapM bitDecode) = some C
      rw [undelimitBlocks_flatten_delimit, Option.bind_some]
      exact List.mapM_eq_some_iff_forall₂.mpr hs
    let w := (bs.map delimit).flatten
    have ha : allF compatible p w = C.all (separate e) := by
      apply allF_decode hC
      intro q f hq
      rw [compatible, readEntry_eq hp, readEntry_eq hq]
    have step : peel (delimit p ++ w) =
        if C.all (separate e) then w else delimit p ++ w := by
      rw [peel, firstFrame_delimit, afterFrame_delimit, ha]
    rw [List.map_cons, List.flatten_cons, List.pairwise_cons, ← List.all_eq_true]
    by_cases ok : C.all (separate e) = true
    · rw [ite_eq_left ok] at step
      cases n with
      | zero => simp at hn
      | succ n =>
        rw [Function.iterate_succ_apply, step, ih n (by simpa using hn)]
        simp [ok]
    · rw [ite_eq_right ok] at step
      rw [Function.iterate_fixed step]
      have hne : delimit p ≠ [] := by cases p <;> simp [delimit]
      simp [ok, hne]

private def conflictFree (w : Bits) : Bool := (peel^[(bitEncode w).length + 1] w).isEmpty

private theorem conflictFree_iff {w : Bits} {C : List Entry} (hw : bitDecode w = some C) :
    conflictFree w = true ↔ C.Pairwise (fun a b => separate a b = true) := by
  have hlen := decoded_list_length_le hw
  change (undelimitBlocks w).bind (List.mapM bitDecode) = some C at hw
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hw
  have h := List.mapM_eq_some_iff_forall₂.mp hm
  have he := peel_iff h ((bitEncode w).length + 1) (by rw [length_bitEncode_bits]; omega)
  rw [← blocks_decode_sound hb] at he
  simpa only [conflictFree, List.isEmpty_iff] using he

private def localTest (c p q : Bits) : Bool :=
  jobOK (decodeNat (firstFrame c)) (decodeNat (afterFrame c))
    (decodeNat (firstFrame p), readInterval (afterFrame p)) (readEntry q)

private def verify (z : Bits × Bits) : Bool :=
  let x := z.1
  let r := afterFrame (afterFrame x)
  (bitDecode (α := TwoMachineFlowShopTwoDelayValuesInstance) x).isSome &&
    (bitDecode (α := List Entry) z.2).isSome &&
    decide (decodeNat (firstFrame x) = decodeNat (firstFrame (afterFrame x))) &&
    all2 localTest (delimit (firstFrame x) ++ afterFrame r) (firstFrame r) z.2 &&
    conflictFree z.2

private theorem verify_iff {x w : Bits} {i : TwoMachineFlowShopTwoDelayValuesInstance}
    {C : List Entry} (hx : bitDecode x = some i) (hw : bitDecode w = some C) :
    verify (x, w) = true ↔ Valid i C := by
  obtain ⟨t, u, js, k⟩ := i
  obtain ⟨ht, hr⟩ := decode_pair_fields hx
  obtain ⟨hu, hs⟩ := decode_pair_fields hr
  obtain ⟨hj, hk⟩ := decode_pair_fields hs
  have ht' : decodeNat (firstFrame x) = t := Option.some.inj ht
  have hu' : decodeNat (firstFrame (afterFrame x)) = u := Option.some.inj hu
  have hk' : decodeNat (afterFrame (afterFrame (afterFrame x))) = k := Option.some.inj hk
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, ht', hu']
  rw [all2_decode (Q := jobOK t k) hj hw (fun p q j e hp hq => by
    obtain ⟨ha, hb⟩ := decode_pair_fields hp
    have ha' : decodeNat (firstFrame p) = j.1 := Option.some.inj ha
    rw [localTest, firstFrame_delimit, afterFrame_delimit, ht', hk', ha', readInterval_eq hb,
      readEntry_eq hq])]
  simp only [Valid, Bool.and_eq_true, decide_eq_true_eq, conflictFree_iff hw, and_assoc]

/-! ### Polynomial time -/

open Cslib.Complexity.Karp Cslib.Complexity.FramedCNF

/-- Use both summands of a SUBSET-SUM instance to check an interval's end, then compare
it with the bound. Normalisation is needed even for successfully decoded inputs. -/
private theorem polyFits {s p f k : Bits → Bits} (hs : IsPolyTime s) (hp : IsPolyTime p)
    (hf : IsPolyTime f) (hk : IsPolyTime k) :
    IsPolyTime fun x => fits (decodeNat (s x)) (decodeNat (p x)) (decodeNat (f x))
      (decodeNat (k x)) := by
  have norm {g : Bits → Bits} (hg : IsPolyTime g) :
      IsPolyTime fun x => encodeNat (decodeNat (g x)) := by
    simpa only [Function.comp_def, normalizeNat_eq_encode_decode] using
      hg.comp NormalizeMachine.isPolyTime_normalizeNat
  have instanceTime : IsPolyTime fun x => encodeSS [decodeNat (s x), decodeNat (p x)]
      (decodeNat (f x)) := by
    simpa [encodeSS, Function.comp_def] using
      polyPack (norm hf) (polyPack (norm hs) ((norm hp).comp StreamScan.polyDelimit))
  have sumTime :=
    (StreamScan.polyPair instanceTime (polyConst [true, true])).comp isPolyTime_ssCheck
  convert combine Bool.and sumTime (polyNotB (polyNatLt hk hf)) using 2 with x
  rw [Bool.eq_iff_iff]
  simp [fits, SSVerify.ssCheck_encode, SSVerify.pick]

private theorem polyLocal : IsPolyTime fun x => localTest (firstFrame x)
    (firstFrame (afterFrame x)) (afterFrame (afterFrame x)) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have ht := F.comp F
  have hk := F.comp A
  have j := A.comp F
  have e := A.comp A
  have a := e.comp F
  have b := (e.comp A).comp F
  have waitEnd := (e.comp A).comp A
  exact combine Bool.and (combine Bool.and (combine Bool.and (polyNatEq ((j.comp A).comp A) ht)
    (polyFits (a.comp F) (j.comp F) (a.comp A) hk))
    (polyFits (b.comp F) ((j.comp A).comp F) (b.comp A) hk))
    (combine Bool.or (polyFits (a.comp A) ht waitEnd (b.comp F))
      (polyFits (b.comp A) ht waitEnd (a.comp F)))

private theorem polyConflictFree : IsPolyTime conflictFree := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have hApart {p q : Bits → Bits} (hp : IsPolyTime p) (hq : IsPolyTime q) :
      IsPolyTime fun x => apart (readInterval (p x)) (readInterval (q x)) :=
    combine Bool.or (polyNotB (polyNatLt (hq.comp F) (hp.comp A)))
      (polyNotB (polyNatLt (hp.comp F) (hq.comp A)))
  have hc : IsPolyTime fun x => compatible (firstFrame x) (afterFrame x) :=
    combine Bool.and (hApart (F.comp F) (A.comp F))
      (hApart ((F.comp A).comp F) ((A.comp A).comp F))
  have hstep : IsPolyTime peel := polyIte (polyAllF hc F A) A ⟨Turing.idComputableInPolyTime _⟩
  refine (IsPolyTime.iterate hstep 0 ?_).comp polyIsEmpty
  intro w
  rw [length_bitEncode_bits, length_bitEncode_bits]
  have := length_afterFrame_le w
  unfold peel
  split <;> omega

private theorem polyVerify : IsPolyTime verify := by
  have nat := polyDecodable_nat
  have interval := polyDecodable_prod nat nat
  have job := polyDecodable_prod nat interval
  have entry := polyDecodable_prod interval (polyDecodable_prod interval nat)
  have inst := polyDecodable_prod nat (polyDecodable_prod nat
    (polyDecodable_prod (polyDecodable_list job) nat))
  have unpack : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have x := polyFirstFrame.comp unpack
  have w := polyAfterFrame.comp unpack
  have t := x.comp polyFirstFrame
  have u := (x.comp polyAfterFrame).comp polyFirstFrame
  have r := (x.comp polyAfterFrame).comp polyAfterFrame
  have h := combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (inst _ x) (polyDecodable_list entry _ w)) (polyNatEq t u))
    (polyAll2 polyLocal (polyPack t (r.comp polyAfterFrame)) (r.comp polyFirstFrame) w))
    (w.comp polyConflictFree)
  refine polyFromRaw h ?_
  rintro ⟨a, b⟩
  rw [show bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-- **TWO-MACHINE OPEN SHOP WITH EQUAL DELAYS belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem twoMachineOpenShopEqualDelays_mem_NP :
    twoMachineOpenShopEqualDelaysDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 39 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := TwoMachineFlowShopTwoDelayValuesInstance) x with
  | none => simp [twoMachineOpenShopEqualDelaysDec, hx, verify]
  | some i =>
    simp only [twoMachineOpenShopEqualDelaysDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨C, h⟩ := complete hw hf
      exact ⟨bitEncode C, by simpa using h.small hx, (verify_iff hx (bitDecode_bitEncode C)).mpr h⟩
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := List Entry) w with
      | none => simp [verify, hw] at hv
      | some C => exact ((verify_iff hx hw).mp hv).sound

end MetaMathlibExt.Complexity.NPComplete.TwoMachineOpenShopEqualDelays
