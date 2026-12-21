/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UetUctUnboundedMakespanSixDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.List.Sort

/-!
# UET-UCT scheduling with unrestricted processors and makespan at most six belongs to NP

The witness lists the job indices, start times and processors in job order. The first list
lets the verifier loop over all pairs of jobs. It checks that this list has the right length,
is strictly increasing and contains only job indices. For the other two lists we just need a
total lookup: even default values on malformed tables must pass all scheduling constraints.

An arc forces a strict increase in time, which also proves acyclicity. On distinct processors
we check for an intervening slot among `1, …, 4`. No loop depends on the number of processors.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UetUctUnboundedMakespanSix

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open UetUctScheduling (UetUctSchedulingInstance UetUctSchedulingFeasible Arc)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private abbrev Bits := List Bool

/-! ### Certifying the loop domain -/

/-- Compare each index with the next, using the processor count as the final upper bound. -/
private def ordered (m ids : Bits) : Bool :=
  all2 (fun _ a b => decide (decodeNat a < decodeNat b)) [] ids
    (afterFrame (ids ++ delimit m))

private theorem ordered_iff {ids : Bits} {js : List ℕ} (h : bitDecode ids = some js) (m : Bits) :
    ordered m ids = true ↔ (js ++ [decodeNat m]).Pairwise (· < ·) := by
  rw [decode_list_nat] at h
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp h
  have shift : afterFrame ((bs.map delimit).flatten ++ delimit m) =
      ((bs ++ [m]).tail.map delimit).flatten := by
    cases bs with
    | nil => simpa using afterFrame_delimit m []
    | cons b bs => simp [List.append_assoc]
  rw [ordered, blocks_decode_sound hb, shift, all2_frames, ← List.isChain_iff_pairwise,
    List.isChain_iff_forall₂, List.dropLast_concat, List.forall₂_iff_zip]
  rw [show bs.map decodeNat ++ [decodeNat m] = (bs ++ [m]).map decodeNat by simp,
    ← List.map_tail, List.zip_map]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.length_map]
  constructor
  · rintro ⟨hl, ha⟩
    refine ⟨hl, fun {a b} hab => ?_⟩
    obtain ⟨p, hp, he⟩ := List.mem_map.mp hab
    rw [← show decodeNat p.1 = a from congrArg Prod.fst he,
      ← show decodeNat p.2 = b from congrArg Prod.snd he]
    exact ha p hp
  · rintro ⟨hl, ha⟩
    exact ⟨hl, fun p hp => ha (List.mem_map_of_mem (f := Prod.map decodeNat decodeNat) hp)⟩

/-- Match one bounded index to each unit processing time. -/
private def indices (m jobs ids : Bits) : Bool :=
  ordered m ids && all2 (fun c j p => frameLt j c && decide (decodeNat p = 1)) jobs ids jobs

private theorem indices_iff {ids jobs : Bits} {js ps : List ℕ} (hi : bitDecode ids = some js)
    (hp : bitDecode jobs = some ps) (m : Bits) (hn : ps.length ≤ decodeNat m) :
    indices m jobs ids = true ↔ js = List.range ps.length ∧ ∀ p ∈ ps, p = 1 := by
  rw [indices, Bool.and_eq_true, ordered_iff hi, List.pairwise_append,
    all2_decode (Q := fun j p => decide (j < ps.length) && decide (p = 1)) hi hp
      (fun j p a b hj hp' => by
        rw [frameLt_decode hp, show decodeNat j = a from Option.some.inj hj,
          show decodeNat p = b from Option.some.inj hp'])]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨⟨hs, -, -⟩, hl, hz⟩
    have hzip : List.Forall₂ (fun j p => j < ps.length ∧ p = 1) js ps :=
      List.forall₂_iff_zip.mpr ⟨hl, fun {_ _} h => hz _ h⟩
    have hbounds : (∀ j ∈ js, j < ps.length) ∧ ∀ p ∈ ps, p = 1 := by
      generalize ps.length = n at hzip ⊢
      clear hs hl hz hn hi hp
      induction hzip with
      | nil => simp
      | cons h _ ih => simpa [h] using ih
    have hperm : js.Perm (List.range ps.length) :=
      (hs.nodup.subperm (fun j hj => List.mem_range.mpr (hbounds.1 j hj))).perm_of_length_le
        (by simp [hl])
    exact ⟨hperm.eq_of_pairwise' hs List.pairwise_lt_range, hbounds.2⟩
  · rintro ⟨rfl, hall⟩
    refine ⟨⟨List.pairwise_lt_range, by simp, ?_⟩, List.length_range, fun p h => ?_⟩
    · rintro j hj b hb
      rw [List.mem_singleton.mp hb]
      exact (List.mem_range.mp hj).trans_le hn
    · exact ⟨List.mem_range.mp (List.of_mem_zip h).1, hall _ (List.of_mem_zip h).2⟩

/-! ### The verifier -/

private def start (w : Bits) (j : ℕ) : ℕ := decodeNat (frameAt (encodeNat j) (firstFrame w))

private def machine (w : Bits) (j : ℕ) : ℕ := decodeNat (frameAt (encodeNat j) (afterFrame w))

private def between (s t u : ℕ) : Bool := decide (s < u) && decide (u < t)

private def gap (s t : ℕ) : Bool :=
  between s t 1 || between s t 2 || between s t 3 || between s t 4

private theorem gap_iff {s t : ℕ} (ht : t < 6) : gap s t = true ↔ s + 1 + 1 ≤ t := by
  simp only [gap, between, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  omega

private def separate (w : Bits) (j k : ℕ) : Bool :=
  decide (j = k) || !decide (machine w j = machine w k) || !decide (start w j = start w k)

private def precedes (w : Bits) (j k : ℕ) : Bool :=
  decide (start w j < start w k) &&
    (decide (machine w j = machine w k) || gap (start w j) (start w k))

private def checkArc (c a : Bits) : Bool :=
  frameLt (firstFrame a) (firstFrame c) && frameLt (afterFrame a) (firstFrame c) &&
    precedes (afterFrame c) (decodeNat (firstFrame a)) (decodeNat (afterFrame a))

private def checkRow (c j : Bits) : Bool :=
  allF (fun r k => separate (afterFrame r) (decodeNat (firstFrame r)) (decodeNat k))
    (delimit j ++ afterFrame c) (firstFrame c)

private def check (x ids w : Bits) : Bool :=
  let m := firstFrame x
  let jobs := firstFrame (afterFrame x)
  let rest := afterFrame (afterFrame x)
  decide (0 < decodeNat m) && !frameLt m jobs && decide (decodeNat (afterFrame rest) = 6) &&
    indices m jobs ids &&
    allF (fun c j => decide (start (afterFrame c) (decodeNat j) < 6) &&
      decide (machine (afterFrame c) (decodeNat j) < decodeNat (firstFrame c)))
      (delimit m ++ w) ids &&
    allF checkRow (delimit ids ++ w) ids && allF checkArc (delimit jobs ++ w) (firstFrame rest)

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := UetUctSchedulingInstance) q.1).isSome &&
    (bitDecode (α := List ℕ) (firstFrame q.2)).isSome &&
    check q.1 (firstFrame q.2) (afterFrame q.2)

/-- Scheduling constraints on the two tables, with all quantifiers bounded by explicit lists. -/
private def Valid (i : UetUctSchedulingInstance) (w : Bits) : Prop :=
  0 < i.1 ∧ i.2.1.length ≤ i.1 ∧ i.2.2.2 = 6 ∧ (∀ p ∈ i.2.1, p = 1) ∧
    (∀ j < i.2.1.length, start w j < 6 ∧ machine w j < i.1) ∧
    (∀ j < i.2.1.length, ∀ k < i.2.1.length, separate w j k = true) ∧
    ∀ a ∈ i.2.2.1, a.1 < i.2.1.length ∧ a.2 < i.2.1.length ∧ precedes w a.1 a.2 = true

private theorem check_iff {x ids : Bits} {i : UetUctSchedulingInstance} {js : List ℕ}
    (hx : bitDecode x = some i) (hi : bitDecode ids = some js) (w : Bits) :
    check x ids w = true ↔ js = List.range i.2.1.length ∧ Valid i w := by
  obtain ⟨m, ps, arcs, d⟩ := i
  obtain ⟨hm, hr⟩ := decode_pair_fields hx
  obtain ⟨hp, hr'⟩ := decode_pair_fields hr
  obtain ⟨ha, hd⟩ := decode_pair_fields hr'
  have hm' : decodeNat (firstFrame x) = m := Option.some.inj hm
  have hd' : decodeNat (afterFrame (afterFrame (afterFrame x))) = d := Option.some.inj hd
  simp only [check, Valid, Bool.and_eq_true, frameLt_decode hp, hm', hd', Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, not_lt]
  by_cases hn : ps.length ≤ m
  · rw [indices_iff hi hp _ (hm'.symm ▸ hn),
      allF_decode (Q := fun j => decide (start w j < 6) && decide (machine w j < m)) hi
        (fun b j h => by simp only [firstFrame_delimit, afterFrame_delimit, hm',
          show decodeNat b = j from Option.some.inj h]),
      allF_decode (Q := fun j => js.all (separate w j)) hi (fun b j h => by
        simp only [checkRow, firstFrame_delimit, afterFrame_delimit]
        rw [allF_decode (Q := separate w j) hi (fun k a hk => by
          simp only [firstFrame_delimit, afterFrame_delimit, show decodeNat b = j from
            Option.some.inj h, show decodeNat k = a from Option.some.inj hk])]),
      allF_decode (Q := fun a => decide (a.1 < ps.length) && decide (a.2 < ps.length) &&
        precedes w a.1 a.2) ha (fun b a h => by
          obtain ⟨hu, hv⟩ := decode_pair_fields h
          simp only [checkArc, firstFrame_delimit, afterFrame_delimit, frameLt_decode hp,
            show decodeNat (firstFrame b) = a.1 from Option.some.inj hu,
            show decodeNat (afterFrame b) = a.2 from Option.some.inj hv])]
    by_cases he : js = List.range ps.length
    · simp only [he, true_and, List.all_eq_true, List.mem_range, Bool.and_eq_true,
        decide_eq_true_eq, and_assoc]
    · simp [he]
  · simp [hn]

/-! ### Soundness and completeness -/

private theorem Valid.sound {i : UetUctSchedulingInstance} {w : Bits} (h : Valid i w) :
    WellFormed i ∧ UetUctSchedulingFeasible i := by
  obtain ⟨hm, hn, hd, hu, hb, hc, ha⟩ := h
  let S (j : Fin i.2.1.length) := start w j
  let P (j : Fin i.2.1.length) : Fin i.1 := ⟨machine w j, (hb j j.isLt).2⟩
  have step (j k) (hjk : Arc i j k) : S j < S k ∧ (P j = P k ∨ S j + 1 + 1 ≤ S k) := by
    have hh := (ha (j.val, k.val) hjk).2.2
    simp only [precedes, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      gap_iff (hb k k.isLt).1] at hh
    exact ⟨hh.1, hh.2.imp_left Fin.ext⟩
  have inc (j k) (hjk : Relation.TransGen (Arc i) j k) : S j < S k := by
    induction hjk with
    | single h => exact (step _ _ h).1
    | tail _ h ih => exact ih.trans (step _ _ h).1
  refine ⟨⟨⟨hm, hu, fun a h => ⟨(ha a h).1, (ha a h).2.1⟩,
    fun j h => (lt_irrefl _ (inc j j h))⟩, hn, hd⟩, S, P, ?_,
    fun j k h _ => (step j k h).1, fun j k h hp => (step j k h).2.resolve_left hp, ?_⟩
  · intro j k hne hp hs
    have hh := hc j j.isLt k k.isLt
    simp only [separate, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not] at hh
    exact (hh.resolve_right (not_not.mpr hs)).elim (fun e => hne (Fin.ext e))
      (fun h => h (congrArg Fin.val hp))
  · intro j
    rw [hd]
    exact (hb j j.isLt).1

private def tables {n m : ℕ} (S : Fin n → ℕ) (P : Fin n → Fin m) : Bits :=
  bitEncode (List.ofFn S, List.ofFn fun j => (P j).val)

private theorem readTable {n : ℕ} (f : Fin n → ℕ) (j : Fin n) :
    decodeNat (frameAt (encodeNat j) (bitEncode (List.ofFn f))) = f j := by
  have h : decodeNat (encodeNat j) < (List.ofFn f).length := by simp
  have he := frameAt_decode (bitDecode_bitEncode (List.ofFn f)) h
  have hh : decodeNat (frameAt (encodeNat j) (bitEncode (List.ofFn f))) =
      (List.ofFn f)[decodeNat (encodeNat j)] := Option.some.inj he
  simpa using hh

private theorem tables_valid {i : UetUctSchedulingInstance} (h : WellFormed i)
    {S : Fin i.2.1.length → ℕ} {P : Fin i.2.1.length → Fin i.1}
    (hc : ∀ j k, j ≠ k → P j = P k → S j ≠ S k)
    (hs : ∀ j k, Arc i j k → P j = P k → S j + 1 ≤ S k)
    (hd : ∀ j k, Arc i j k → P j ≠ P k → S j + 1 + 1 ≤ S k)
    (ht : ∀ j, S j + 1 ≤ i.2.2.2) : Valid i (tables S P) := by
  obtain ⟨⟨hm, hu, ha, -⟩, hn, he⟩ := h
  rw [he] at ht
  have st (j : Fin i.2.1.length) : start (tables S P) j = S j := by
    unfold start tables
    change decodeNat (frameAt _ (firstFrame (delimit (bitEncode (List.ofFn S)) ++
      bitEncode (List.ofFn fun j => (P j).val)))) = _
    rw [firstFrame_delimit, readTable]
  have pr (j : Fin i.2.1.length) : machine (tables S P) j = (P j).val := by
    unfold machine tables
    change decodeNat (frameAt _ (afterFrame (delimit (bitEncode (List.ofFn S)) ++
      bitEncode (List.ofFn fun j => (P j).val)))) = _
    rw [afterFrame_delimit, readTable]
  refine ⟨hm, hn, he, hu, ?_, ?_, ?_⟩
  · intro j hj
    rw [st ⟨j, hj⟩, pr ⟨j, hj⟩]
    exact ⟨ht _, (P _).isLt⟩
  · intro j hj k hk
    simp only [separate, st ⟨j, hj⟩, st ⟨k, hk⟩, pr ⟨j, hj⟩, pr ⟨k, hk⟩, Bool.or_eq_true,
      decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
    by_cases h : j = k
    · exact Or.inl (Or.inl h)
    by_cases hp : P ⟨j, hj⟩ = P ⟨k, hk⟩
    · exact Or.inr (hc _ _ (fun e => h (congrArg Fin.val e)) hp)
    · exact Or.inl (Or.inr (fun e => hp (Fin.ext e)))
  · intro a h
    obtain ⟨hj, hk⟩ := ha a h
    let j : Fin i.2.1.length := ⟨a.1, hj⟩
    let k : Fin i.2.1.length := ⟨a.2, hk⟩
    refine ⟨hj, hk, ?_⟩
    change precedes (tables S P) j k = true
    simp only [precedes, st, pr, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
      gap_iff (show S k < 6 from ht k)]
    by_cases hp : P j = P k
    · exact ⟨hs j k h hp, Or.inl (congrArg Fin.val hp)⟩
    · have hh := hd j k h hp
      exact ⟨by omega, Or.inr hh⟩

/-! ### Polynomial running time on raw inputs -/

/-- Canonicalising a lookup index has no effect, even for a malformed table. -/
private theorem polyLookup {j w : Bits → Bits} (hj : IsPolyTime j) (hw : IsPolyTime w) :
    IsPolyTime fun s => frameAt (encodeNat (decodeNat (j s))) (w s) := by
  simpa only [frameAt, decode_encodeNat] using polyFrameAt hj hw

private theorem polyGap {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => gap (decodeNat (a s)) (decodeNat (b s)) := by
  have mid (u : ℕ) : IsPolyTime fun s => between (decodeNat (a s)) (decodeNat (b s)) u := by
    have hu := polyConst (encodeNat u)
    simpa only [between, decode_encodeNat] using
      combine Bool.and (polyNatLt ha hu) (polyNatLt hu hb)
  exact combine Bool.or (combine Bool.or (combine Bool.or (mid 1) (mid 2)) (mid 3)) (mid 4)

private theorem polyRow : IsPolyTime fun s => checkRow (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have t := (f.comp a).comp f
  have p := (f.comp a).comp a
  have j := f.comp f
  have pair := combine Bool.or (combine Bool.or (polyNatEq j a)
    (polyNotB (polyNatEq (polyLookup j p) (polyLookup a p))))
    (polyNotB (polyNatEq (polyLookup j t) (polyLookup a t)))
  exact polyAllF (P := fun r k => separate (afterFrame r) (decodeNat (firstFrame r)) (decodeNat k))
    pair (polyPack a (f.comp a)) (f.comp f)

private theorem polyArc : IsPolyTime fun s => checkArc (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have jobs := f.comp f
  have p := (f.comp a).comp a
  have j := a.comp f
  have k := a.comp a
  have sj := polyLookup j ((f.comp a).comp f)
  have sk := polyLookup k ((f.comp a).comp f)
  exact combine Bool.and (combine Bool.and (polyFrameLt j jobs) (polyFrameLt k jobs))
    (combine Bool.and (polyNatLt sj sk) (combine Bool.or
      (polyNatEq (polyLookup j p) (polyLookup k p)) (polyGap sj sk)))

private theorem polyIndices {m jobs ids : Bits → Bits} (hm : IsPolyTime m)
    (hp : IsPolyTime jobs) (hi : IsPolyTime ids) :
    IsPolyTime fun s => indices (m s) (jobs s) (ids s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have j := a.comp f
  have k := a.comp a
  have hshift := (StreamScan.polyAppend hi (hm.comp StreamScan.polyDelimit)).comp a
  have ho := polyAll2 (P := fun _ x y => decide (decodeNat x < decodeNat y))
    (polyNatLt j k) (polyConst []) hi hshift
  have hunit := polyNatEq k (polyConst (encodeNat 1))
  exact combine Bool.and ho (polyAll2
    (P := fun c x y => frameLt x c && decide (decodeNat y = 1))
    (combine Bool.and (polyFrameLt j f) hunit) hp hi hp)

private theorem polyCheck {x ids w : Bits → Bits} (hx : IsPolyTime x) (hi : IsPolyTime ids)
    (hw : IsPolyTime w) : IsPolyTime fun s => check (x s) (ids s) (w s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have m := hx.comp f
  have jobs := (hx.comp a).comp f
  have rest := (hx.comp a).comp a
  have shape := combine Bool.and (combine Bool.and (polyNatLt (polyConst []) m)
    (polyNotB (polyFrameLt m jobs))) (polyNatEq (rest.comp a) (polyConst (encodeNat 6)))
  have bound := combine Bool.and (polyNatLt (polyLookup a ((f.comp a).comp f))
    (polyConst (encodeNat 6))) (polyNatLt (polyLookup a ((f.comp a).comp a)) (f.comp f))
  have entries := polyAllF (P := fun c j => decide (start (afterFrame c) (decodeNat j) < 6) &&
    decide (machine (afterFrame c) (decodeNat j) < decodeNat (firstFrame c)))
    bound (polyPack m hw) hi
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and shape
    (polyIndices m jobs hi)) entries) (polyAllF polyRow (polyPack hi hw) hi))
    (polyAllF polyArc (polyPack jobs hw) (rest.comp f))

private theorem polyVerify : IsPolyTime verify := by
  have hn := polyDecodable_nat
  have hl := polyDecodable_list hn
  have input : PolyDecodable UetUctSchedulingInstance := polyDecodable_prod hn
    (polyDecodable_prod hl (polyDecodable_prod (polyDecodable_list (polyDecodable_prod hn hn)) hn))
  have unframe : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have x := polyFirstFrame.comp unframe
  have cert := polyAfterFrame.comp unframe
  have ids := cert.comp polyFirstFrame
  have h := combine Bool.and (combine Bool.and (input _ x) (hl _ ids))
    (polyCheck x ids (cert.comp polyAfterFrame))
  refine polyFromRaw h ?_
  rintro ⟨u, v⟩
  simp only [show bitEncode (u, v) = delimit (bitEncode u) ++ bitEncode v from rfl,
    Function.comp_apply, firstFrame_delimit, afterFrame_delimit, StreamScan.unframeBits_encode,
    verify]

/-! ### Witness length and NP membership -/

private def certificate {n m : ℕ} (S : Fin n → ℕ) (P : Fin n → Fin m) : Bits :=
  delimit (bitEncode (List.range n)) ++ tables S P

private theorem length_certificate {x : Bits} {i : UetUctSchedulingInstance}
    (hx : bitDecode x = some i) (S : Fin i.2.1.length → ℕ) (P : Fin i.2.1.length → Fin i.1)
    (ht : ∀ j, S j < 6) : (certificate S P).length ≤ 16 * (x.length + 1) ^ 2 := by
  have hn : i.2.1.length ≤ x.length := decoded_middle_list_length_le hx
  have hm : i.1.size ≤ x.length + 1 := by
    have he : decodeNat (firstFrame x) = i.1 := Option.some.inj (decode_pair_fields hx).1
    have hs := Cslib.Complexity.FramedCNF.length_normalizeNat_le (firstFrame x)
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, he,
      BinaryNatEncoding.length_encodeNat] at hs
    have := length_frames x
    omega
  have hi := bounded_nat_list_encode_length_le (List.range i.2.1.length) x.length
    (by simpa using hn) (fun _ h => (List.mem_range.mp h).trans_le hn)
  have hs := list_nat_encode_length_le (List.ofFn S) 6 (by
    intro s h
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp h
    exact (Nat.size_le_size (ht j).le).trans (by decide))
  rw [List.length_ofFn] at hs
  have hp := list_nat_encode_length_le (List.ofFn fun j => (P j).val) (x.length + 1) (by
    intro p h
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp h
    exact (Nat.size_le_size (P j).isLt.le).trans hm)
  rw [List.length_ofFn] at hp
  change (delimit (bitEncode (List.range i.2.1.length)) ++
    (delimit (bitEncode (List.ofFn S)) ++ bitEncode (List.ofFn fun j => (P j).val))).length ≤ _
  simp only [List.length_append, length_delimit]
  nlinarith [Nat.mul_le_mul_right (2 * (x.length + 1) + 1) hn]

/-- **UET-UCT SCHEDULING ON UNBOUNDEDLY MANY PROCESSORS WITH MAKESPAN AT MOST 6 belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem uetUctUnboundedMakespanSix_mem_NP :
    uetUctUnboundedMakespanSixDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 16 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := UetUctSchedulingInstance) x with
  | none => simp [uetUctUnboundedMakespanSixDec, hx, verify]
  | some i =>
    simp only [uetUctUnboundedMakespanSixDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, S, P, hc, hs, hd, ht⟩
      have hv := tables_valid hw hc hs hd ht
      rw [hw.2.2] at ht
      refine ⟨certificate S P, ?_, ?_⟩
      · simpa using length_certificate hx S P ht
      · simp only [verify, hx, certificate, firstFrame_delimit, afterFrame_delimit,
          bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
        exact (check_iff hx (bitDecode_bitEncode _) _).mpr ⟨rfl, hv⟩
    · rintro ⟨w, -, hv⟩
      cases hi : bitDecode (α := List ℕ) (firstFrame w) with
      | none => simp [verify, hi] at hv
      | some js =>
        simp only [verify, hx, hi, Option.isSome_some, Bool.true_and] at hv
        exact ((check_iff hx hi _).mp hv).2.sound

end MetaMathlibExt.Complexity.NPComplete.UetUctUnboundedMakespanSix
