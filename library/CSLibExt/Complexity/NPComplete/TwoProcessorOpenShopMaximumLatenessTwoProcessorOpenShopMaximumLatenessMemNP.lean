/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TwoProcessorOpenShopMaximumLatenessDefs

import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import Mathlib.Data.List.OfFn
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# OPEN SHOP O2||Lmax belongs to NP

`twoProcessorOpenShopMaximumLateness_mem_NP` proves membership in NP using the two
binary starting times of each job as a certificate.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorOpenShopMaximumLateness

section Helpers

open BitstringEncoding ComplexityTheory Function
open Computability (decodeNat encodeNat decode_encodeNat)
open TwoProcessorFlowShopMaximumLateness
  (TwoProcessorFlowShopMaximumLatenessInstance Job time₁ time₂ dueDate WellFormed)
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open Cslib.Complexity.FramedCNF
open Partition (reduceToSubsetSum)

local notation "Bits" => List Bool
local notation "F" => firstFrame
local notation "A" => afterFrame
local notation "Inst" => TwoProcessorFlowShopMaximumLatenessInstance

private theorem polyAnd {p q : Bits → Bool} (hp : IsPolyTime p) (hq : IsPolyTime q) :
    IsPolyTime (fun x => p x && q x) :=
  IsPolyTime.combine Bool.and hp hq

private theorem polyOr {p q : Bits → Bool} (hp : IsPolyTime p) (hq : IsPolyTime q) :
    IsPolyTime (fun x => p x || q x) :=
  IsPolyTime.combine Bool.or hp hq

private theorem polyBitList {p : Bits → Bool} (hp : IsPolyTime p) :
    IsPolyTime (fun s => [p s]) :=
  hp.comp isPolyTime_singleton

/-- The target of the existing PARTITION reduction is the sum of its input numbers. -/
private def sumBits (x : Bits) : Bits := F (reduceToSubsetSum x)

private theorem polySum : IsPolyTime sumBits :=
  Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyFirstFrame

private theorem sumBits_frames (ps : List Bits) :
    sumBits (ps.map delimit).flatten = encodeNat (ps.map decodeNat).sum := by
  have hd : bitDecode (α := List ℕ) (ps.map delimit).flatten = some (ps.map decodeNat) := by
    change ((undelimitBlocks _).bind (List.mapM fun p => some (decodeNat p))) = _
    rw [undelimitBlocks_flatten_delimit]
    change ps.mapM (m := Option) (fun p => some (decodeNat p)) = _
    induction ps with
    | nil => rfl
    | cons p ps ih => simp [ih]
  simp [sumBits, reduceToSubsetSum, hd, Cslib.Complexity.Karp.encodeSS]

private def addBits (a b : Bits) : Bits := sumBits (delimit a ++ delimit b)

/-- Addition interprets operands with the same total decoder as the instance. -/
private theorem decode_addBits (a b : Bits) :
    decodeNat (addBits a b) = decodeNat a + decodeNat b := by
  have h := sumBits_frames [a, b]
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
  rw [addBits, h, decode_encodeNat]

private theorem polyAdd {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun s => addBits (a s) (b s)) := by
  simpa only [addBits, comp_def] using
    (polyPack ha (hb.comp polyDelimit)).comp polySum

private theorem polyLe {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun s => decide (decodeNat (a s) ≤ decodeNat (b s))) := by
  simpa only [← decide_not, Nat.not_lt] using polyNotB (polyNatLt hb ha)

private def fits (s p neg d pos : Bits) : Bool :=
  decide (decodeNat (addBits (addBits s p) neg) ≤ decodeNat (addBits d pos))

private theorem polyFits {s p neg d pos : Bits → Bits} (hs : IsPolyTime s) (hp : IsPolyTime p)
    (hn : IsPolyTime neg) (hd : IsPolyTime d) (hy : IsPolyTime pos) :
    IsPolyTime (fun x => fits (s x) (p x) (neg x) (d x) (pos x)) :=
  polyLe (polyAdd (polyAdd hs hp) hn) (polyAdd hd hy)

private def apart (s p t q : Bits) : Bool :=
  decide (decodeNat (addBits s p) ≤ decodeNat t) ||
    decide (decodeNat (addBits t q) ≤ decodeNat s)

private theorem polyApart {s p t q : Bits → Bits} (hs : IsPolyTime s) (hp : IsPolyTime p)
    (ht : IsPolyTime t) (hq : IsPolyTime q) :
    IsPolyTime (fun x => apart (s x) (p x) (t x) (q x)) :=
  polyOr (polyLe (polyAdd hs hp) ht) (polyLe (polyAdd ht hq) hs)

private abbrev Times := ℕ × ℕ
private abbrev JobData := ℕ × ℕ × ℕ

private def localOK (bound job times : Bits) : Bool :=
  apart (F times) (F job) (A times) (F (A job)) &&
    fits (F times) (F job) (A bound) (A (A job)) (F bound) &&
    fits (A times) (F (A job)) (A bound) (A (A job)) (F bound)

private def apartOK (job times other otherTimes : Bits) : Bool :=
  apart (F times) (F job) (F otherTimes) (F other) &&
    apart (A times) (F (A job)) (A otherTimes) (F (A other))

private theorem polyLocal {b j s : Bits → Bits} (hb : IsPolyTime b) (hj : IsPolyTime j)
    (hs : IsPolyTime s) : IsPolyTime (fun x => localOK (b x) (j x) (s x)) :=
  polyAnd (polyAnd (polyApart (hs.comp polyFirstFrame) (hj.comp polyFirstFrame)
    (hs.comp polyAfterFrame) ((hj.comp polyAfterFrame).comp polyFirstFrame))
    (polyFits (hs.comp polyFirstFrame) (hj.comp polyFirstFrame) (hb.comp polyAfterFrame)
      ((hj.comp polyAfterFrame).comp polyAfterFrame) (hb.comp polyFirstFrame)))
    (polyFits (hs.comp polyAfterFrame) ((hj.comp polyAfterFrame).comp polyFirstFrame)
      (hb.comp polyAfterFrame) ((hj.comp polyAfterFrame).comp polyAfterFrame)
      (hb.comp polyFirstFrame))

private theorem polyApartOK {j s k t : Bits → Bits} (hj : IsPolyTime j) (hs : IsPolyTime s)
    (hk : IsPolyTime k) (ht : IsPolyTime t) :
    IsPolyTime (fun x => apartOK (j x) (s x) (k x) (t x)) :=
  polyAnd (polyApart (hs.comp polyFirstFrame) (hj.comp polyFirstFrame)
    (ht.comp polyFirstFrame) (hk.comp polyFirstFrame))
    (polyApart (hs.comp polyAfterFrame) ((hj.comp polyAfterFrame).comp polyFirstFrame)
      (ht.comp polyAfterFrame) ((hk.comp polyAfterFrame).comp polyFirstFrame))

private def state (ok : Bool) (jobs times : Bits) : Bits :=
  delimit [ok] ++ (delimit jobs ++ times)

/-- Compare the current job with each remaining job, then advance both lists by one frame. -/
private def advance (s : Bits) : Bits :=
  let jobs := F (A s)
  let times := A (A s)
  let ok := all2 (fun c j t => apartOK (F c) (A c) j t)
    (delimit (F jobs) ++ F times) (A jobs) (A times)
  state ((F s).headD false && ok) (A jobs) (A times)

private theorem polyAdvance : IsPolyTime advance := by
  have hj := polyAfterFrame.comp polyFirstFrame
  have ht := polyAfterFrame.comp polyAfterFrame
  have hok := polyAll2 (P := fun c j t => apartOK (F c) (A c) j t)
    (polyApartOK (polyFirstFrame.comp polyFirstFrame) (polyFirstFrame.comp polyAfterFrame)
      hj ht)
    (polyPack (hj.comp polyFirstFrame) (ht.comp polyFirstFrame))
    (hj.comp polyAfterFrame) (ht.comp polyAfterFrame)
  exact polyPack (polyBitList (polyAnd (polyHead polyFirstFrame) hok))
    (polyPack (hj.comp polyAfterFrame) (ht.comp polyAfterFrame))

private theorem length_advance (s : Bits) : (advance s).length ≤ s.length + 4 := by
  have h₁ := length_frames s
  have h₂ := length_frames (A s)
  have h₃ := length_afterFrame_le (F (A s))
  have h₄ := length_afterFrame_le (A (A s))
  simp only [advance, state, List.length_append, length_delimit, List.length_cons, List.length_nil]
  omega

private def iterateAdvance (s : Bits) : Bits := advance^[(bitEncode s).length + 1] s

private theorem polyIterateAdvance : IsPolyTime iterateAdvance :=
  polyAdvance.iterate 12 fun s => by
    simp only [length_bitEncode_bits]
    have := length_advance s
    omega

private def check (x w : Bits) : Bool :=
  (bitDecode (α := Inst) x).isSome &&
    (bitDecode (α := List Times) w).isSome &&
    all2 localOK (A x) (F x) w &&
    (F (iterateAdvance (state true (F x) w))).headD false

private theorem polyCheck : IsPolyTime (fun s => check (F s) (A s)) := by
  have hnat := polyDecodable_nat
  have htimes := polyDecodable_prod hnat hnat
  have hi := polyDecodable_prod (polyDecodable_list (polyDecodable_prod hnat htimes)) htimes
  have hlocal := polyAll2 (P := localOK)
    (polyLocal polyFirstFrame (polyAfterFrame.comp polyFirstFrame)
      (polyAfterFrame.comp polyAfterFrame))
    (polyFirstFrame.comp polyAfterFrame) (polyFirstFrame.comp polyFirstFrame) polyAfterFrame
  have hinit : IsPolyTime (fun s => state true (F (F s)) (A s)) :=
    polyPack (polyConst [true]) (polyPack (polyFirstFrame.comp polyFirstFrame) polyAfterFrame)
  exact polyAnd (polyAnd (polyAnd (hi _ polyFirstFrame)
    (polyDecodable_list htimes _ polyAfterFrame)) hlocal)
    (polyHead ((hinit.comp polyIterateAdvance).comp polyFirstFrame))

private theorem encode_bits_append (x y : Bits) :
    bitEncode (x ++ y) = bitEncode x ++ bitEncode y := by
  change (((x ++ y).map bitEncode).map delimit).flatten =
    ((x.map bitEncode).map delimit).flatten ++ ((y.map bitEncode).map delimit).flatten
  simp

private theorem polyVerify : IsPolyTime (fun q : Bits × Bits => check q.1 q.2) := by
  have happ : IsPolyTime (fun q : Bits × Bits => q.1 ++ q.2) := by
    apply polyEncoded (polyField true true)
    rintro ⟨x, y⟩
    change field true true (delimit (bitEncode x) ++ bitEncode y) = bitEncode (x ++ y)
    rw [field_delimit, encode_bits_append]
    simp
  have h := (polyDelimit.map_fst.comp happ).comp polyCheck
  simpa only [comp_def, firstFrame_delimit, afterFrame_delimit] using h

private def localDataOK (bound : Times) (j : JobData) (s : Times) : Bool :=
  decide ((s.1 + j.1 ≤ s.2 ∨ s.2 + j.2.1 ≤ s.1) ∧
    s.1 + j.1 + bound.2 ≤ j.2.2 + bound.1 ∧
    s.2 + j.2.1 + bound.2 ≤ j.2.2 + bound.1)

private def apartDataOK (a b : JobData × Times) : Bool :=
  decide ((a.2.1 + a.1.1 ≤ b.2.1 ∨ b.2.1 + b.1.1 ≤ a.2.1) ∧
    (a.2.2 + a.1.2.1 ≤ b.2.2 ∨ b.2.2 + b.1.2.1 ≤ a.2.2))

private theorem apartDataOK_symm {a b : JobData × Times} (h : apartDataOK a b = true) :
    apartDataOK b a = true := by
  simpa only [apartDataOK, decide_eq_true_eq, or_comm] using h

private theorem nat_of_decode {p : Bits} {n : ℕ} (h : bitDecode p = some n) :
    decodeNat p = n :=
  Option.some.inj h

private theorem times_of_decode {p : Bits} {a : Times} (h : bitDecode p = some a) :
    (decodeNat (F p), decodeNat (A p)) = a := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h
  exact Prod.ext (nat_of_decode h₁) (nat_of_decode h₂)

private theorem job_of_decode {p : Bits} {a : JobData} (h : bitDecode p = some a) :
    (decodeNat (F p), decodeNat (F (A p)), decodeNat (A (A p))) = a := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h
  exact Prod.ext (nat_of_decode h₁) (times_of_decode h₂)

private theorem localOK_decode {r p q : Bits} {b : Times} {j : JobData} {s : Times}
    (hr : bitDecode r = some b) (hp : bitDecode p = some j) (hq : bitDecode q = some s) :
    localOK r p q = localDataOK b j s := by
  rw [← times_of_decode hr, ← job_of_decode hp, ← times_of_decode hq]
  simp only [localOK, localDataOK, apart, fits, decode_addBits, ← Bool.decide_or, ← Bool.decide_and,
    and_assoc]

private theorem apartOK_decode {p q r u : Bits} {j k : JobData} {s t : Times}
    (hp : bitDecode p = some j) (hq : bitDecode q = some s)
    (hr : bitDecode r = some k) (hu : bitDecode u = some t) :
    apartOK p q r u = apartDataOK (j, s) (k, t) := by
  rw [← job_of_decode hp, ← times_of_decode hq, ← job_of_decode hr, ← times_of_decode hu]
  simp only [apartOK, apartDataOK, apart, decode_addBits, ← Bool.decide_or, ← Bool.decide_and]

private theorem decode_list_parts {α : Type} [BitstringEncoding α] {x : Bits}
    {xs : List α} (h : bitDecode x = some xs) :
    ∃ bs : List Bits, x = (bs.map delimit).flatten ∧
      List.Forall₂ (fun p (a : α) => bitDecode p = some a) bs xs := by
  change ((undelimitBlocks x).bind (List.mapM bitDecode)) = _ at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨bs, blocks_decode_sound hb, List.mapM_eq_some_iff_forall₂.mp hm⟩

private theorem decode_list_nil {α : Type} [BitstringEncoding α] {x : Bits}
    (h : bitDecode x = some ([] : List α)) : x = [] := by
  obtain ⟨bs, rfl, hh⟩ := decode_list_parts h
  cases hh
  rfl

private theorem decode_list_cons {α : Type} [BitstringEncoding α] {x : Bits}
    {a : α} {as : List α} (h : bitDecode x = some (a :: as)) :
    ∃ p r, x = delimit p ++ r ∧ bitDecode p = some a ∧ bitDecode r = some as := by
  obtain ⟨bs, rfl, hh⟩ := decode_list_parts h
  cases hh with
  | cons ha ht =>
    refine ⟨_, _, rfl, ha, ?_⟩
    change ((undelimitBlocks _).bind (List.mapM bitDecode)) = _
    rw [undelimitBlocks_flatten_delimit]
    exact List.mapM_eq_some_iff_forall₂.mpr ht

private theorem advance_nil (ok : Bool) : advance (state ok [] []) = state ok [] [] := by
  have h0 (c : Bits) : all2 (fun c j t => apartOK (F c) (A c) j t) c [] [] = true := by
    simpa using all2_frames (fun c j t => apartOK (F c) (A c) j t) c [] []
  simp only [advance, state, firstFrame_delimit, afterFrame_delimit, firstFrame_nil,
    afterFrame_nil, List.headD_cons, h0, Bool.and_true]

private theorem advance_cons (ok : Bool) (p r q u : Bits) :
    advance (state ok (delimit p ++ r) (delimit q ++ u)) =
      state (ok && all2 (fun c j t => apartOK (F c) (A c) j t) (delimit p ++ q) r u) r u := by
  simp [advance, state]

private theorem iterate_iff (k : ℕ) (ok : Bool) {x w : Bits}
    {jobs : List JobData} {times : List Times} (hx : bitDecode x = some jobs)
    (hw : bitDecode w = some times) (hlen : jobs.length = times.length)
    (hk : jobs.length ≤ k) :
    (F (advance^[k] (state ok x w))).headD false = true ↔
      ok = true ∧ (jobs.zip times).Pairwise (fun a b => apartDataOK a b = true) := by
  induction k generalizing ok x w jobs times with
  | zero =>
    have hj : jobs = [] := List.eq_nil_of_length_eq_zero (by omega)
    have ht : times = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst jobs times
    simp [state]
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases jobs with
    | nil =>
      have ht : times = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen.symm)
      subst times
      obtain rfl := decode_list_nil hx
      obtain rfl := decode_list_nil hw
      rw [advance_nil]
      exact ih ok hx hw rfl (by simp)
    | cons j jobs =>
      cases times with
      | nil => simp at hlen
      | cons s times =>
        obtain ⟨p, r, rfl, hp, hr⟩ := decode_list_cons hx
        obtain ⟨q, u, rfl, hq, hu⟩ := decode_list_cons hw
        have hlen' : jobs.length = times.length := by simpa using hlen
        rw [advance_cons, ih _ hr hu hlen' (by simpa using hk)]
        rw [all2_decode hr hu (Q := fun j' s' => apartDataOK (j, s) (j', s'))]
        · simp only [hlen', decide_true, Bool.true_and, Bool.and_eq_true, List.all_eq_true,
            List.zip_cons_cons, List.pairwise_cons]
          exact and_assoc
        · intro p' q' j' s' hp' hq'
          simpa using apartOK_decode hp hq hp' hq'

private theorem check_iff {x w : Bits} {i : Inst} {times : List Times}
    (hx : bitDecode x = some i) (hw : bitDecode w = some times) :
    check x w = true ↔ i.1.length = times.length ∧
      (∀ a ∈ i.1.zip times, localDataOK i.2 a.1 a.2 = true) ∧
      (i.1.zip times).Pairwise (fun a b => apartDataOK a b = true) := by
  obtain ⟨hj, hb⟩ := decode_pair_fields hx
  simp only [check, hx, hw, Option.isSome_some, Bool.true_and]
  rw [all2_decode hj hw (fun _ _ _ _ h₁ h₂ => localOK_decode hb h₁ h₂)]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  have hk : i.1.length ≤ (bitEncode (state true (F x) w)).length + 1 := by
    have h := decoded_list_length_le hj
    simp only [length_bitEncode_bits, state, List.length_append, length_delimit,
      List.length_cons, List.length_nil]
    omega
  constructor
  · rintro ⟨⟨hlen, hl⟩, ha⟩
    exact ⟨hlen, hl, ((iterate_iff _ true hj hw hlen hk).mp ha).2⟩
  · rintro ⟨hlen, hl, ha⟩
    exact ⟨⟨hlen, hl⟩, (iterate_iff _ true hj hw hlen hk).mpr ⟨rfl, ha⟩⟩

private def start (i : Inst) (times : List Times) (hlen : i.1.length = times.length)
    (j : Job i) : Times :=
  times[j.val]'(hlen ▸ j.isLt)

private theorem zip_length (i : Inst) (times : List Times) (hlen : i.1.length = times.length) :
    (i.1.zip times).length = i.1.length := by
  simp [List.length_zip, ← hlen]

private theorem zip_lt (i : Inst) (times : List Times) (hlen : i.1.length = times.length)
    (n : ℕ) (h : n < i.1.length) : n < (i.1.zip times).length := by
  rw [zip_length i times hlen]
  exact h

private theorem zip_get (i : Inst) (times : List Times) (hlen : i.1.length = times.length)
    (j : Job i) :
    (i.1.zip times)[j.val]'(zip_lt i times hlen _ j.isLt) =
      (i.1.get j, start i times hlen j) := by
  simp [start]

private theorem rows_iff (i : Inst) (times : List Times) (hlen : i.1.length = times.length) :
    ((∀ a ∈ i.1.zip times, localDataOK i.2 a.1 a.2 = true) ∧
      (i.1.zip times).Pairwise (fun a b => apartDataOK a b = true)) ↔
    (∀ j, localDataOK i.2 (i.1.get j) (start i times hlen j) = true) ∧
      ∀ j k : Job i, j ≠ k →
        apartDataOK (i.1.get j, start i times hlen j)
          (i.1.get k, start i times hlen k) = true := by
  rw [List.pairwise_iff_getElem]
  constructor
  · rintro ⟨hl, ha⟩
    refine ⟨fun j => ?_, fun j k hjk => ?_⟩
    · simpa only [zip_get i times hlen j] using
        hl _ (List.getElem_mem (l := i.1.zip times) (zip_lt i times hlen _ j.isLt))
    · have compare : ∀ (a b : Job i), a < b →
          apartDataOK (i.1.get a, start i times hlen a)
            (i.1.get b, start i times hlen b) = true := by
        intro a b hab
        simpa only [zip_get i times hlen a, zip_get i times hlen b] using
          ha a.val b.val (zip_lt i times hlen _ a.isLt)
            (zip_lt i times hlen _ b.isLt) hab
      rcases lt_or_gt_of_ne hjk with hlt | hgt
      · exact compare j k hlt
      · exact apartDataOK_symm (compare k j hgt)
  · rintro ⟨hl, ha⟩
    refine ⟨?_, ?_⟩
    · intro a hm
      obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp hm
      let j : Job i := ⟨n, by simpa only [zip_length i times hlen] using hn⟩
      rw [show (i.1.zip times)[n] = _ from zip_get i times hlen j]
      exact hl j
    · intro n m hn hm hlt
      let j : Job i := ⟨n, by simpa only [zip_length i times hlen] using hn⟩
      let k : Job i := ⟨m, by simpa only [zip_length i times hlen] using hm⟩
      rw [show (i.1.zip times)[n] = _ from zip_get i times hlen j,
        show (i.1.zip times)[m] = _ from zip_get i times hlen k]
      exact ha j k (ne_of_lt hlt)

private theorem size_nat_of_decode {p : Bits} {n : ℕ} (h : bitDecode p = some n) :
    n.size ≤ p.length + 1 := by
  have hb := length_normalizeNat_le p
  rwa [normalizeNat_eq_encode_decode, BinaryNatEncoding.length_encodeNat, nat_of_decode h] at hb

private theorem size_due_of_decode {p : Bits} {j : JobData} (h : bitDecode p = some j) :
    j.2.2.size - 1 ≤ p.length := by
  obtain ⟨_, hr⟩ := decode_pair_fields h
  obtain ⟨_, hd⟩ := decode_pair_fields hr
  have hs : j.2.2.size ≤ (A (A p)).length + 1 := size_nat_of_decode hd
  have h₁ := length_afterFrame_le p
  have h₂ := length_afterFrame_le (A p)
  omega

private theorem input_bounds {x : Bits} {i : Inst} (hx : bitDecode x = some i) :
    i.1.length ≤ x.length ∧ i.2.1.size ≤ x.length + 1 ∧
      ∀ j : Job i, (dueDate i j).size ≤ x.length + 1 := by
  obtain ⟨hj, hb⟩ := decode_pair_fields hx
  obtain ⟨hp, _⟩ := decode_pair_fields hb
  have hpos := size_nat_of_decode hp
  have h₁ := length_frames x
  have h₂ := length_frames (A x)
  refine ⟨decoded_fst_list_length_le hx, hpos.trans (by omega), fun j => ?_⟩
  have hsum := sum_le_of_decode (fun a : JobData => a.2.2.size - 1)
    (fun _ _ => size_due_of_decode) hj
  have hjmem : (dueDate i j).size - 1 ∈ i.1.map (fun a => a.2.2.size - 1) :=
    List.mem_map_of_mem (List.get_mem _ _)
  have hsmall := (List.le_sum_of_mem hjmem).trans hsum
  omega

private theorem times_size {s d y n : ℕ} (hs : s ≤ d + y)
    (hd : d.size ≤ n + 1) (hy : y.size ≤ n + 1) : s.size ≤ n + 2 := by
  have h₁ := Nat.size_le.mp hd
  have h₂ := Nat.size_le.mp hy
  apply Nat.size_le.mpr
  rw [show n + 2 = (n + 1) + 1 by omega, pow_succ]
  omega

private theorem encode_times_length (times : List Times) (n : ℕ)
    (h : ∀ a ∈ times, a.1.size ≤ n ∧ a.2.size ≤ n) :
    (bitEncode times).length ≤ times.length * (6 * n + 3) := by
  induction times with
  | nil => change 0 ≤ 0 * (6 * n + 3); simp
  | cons a times ih =>
    have ha := h a (by simp)
    have ht := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    change (delimit (bitEncode a) ++ bitEncode times).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length,
      List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private theorem accept_iff (x : Bits) :
    twoProcessorOpenShopMaximumLatenessDec x ↔
      ∃ w : Bits, w.length ≤ x.length * (6 * (x.length + 2) + 3) ∧ check x w := by
  cases hx : bitDecode (α := Inst) x with
  | none => simp [twoProcessorOpenShopMaximumLatenessDec, check, hx]
  | some i =>
    have hfeasible : twoProcessorOpenShopMaximumLatenessDec x = true ↔
        TwoProcessorOpenShopMaximumLatenessFeasible i := by
      simp only [twoProcessorOpenShopMaximumLatenessDec, hx]
      classical
      exact ⟨fun h => (of_decide_eq_true h).2, fun h => decide_eq_true ⟨trivial, h⟩⟩
    rw [hfeasible]
    constructor
    · rintro ⟨s₁, s₂, hm₁, hm₂, ho, hl⟩
      let times : List Times := List.ofFn fun j : Job i => (s₁ j, s₂ j)
      have hlen : i.1.length = times.length := by simp [times]
      have hstart (j : Job i) : start i times hlen j = (s₁ j, s₂ j) := by
        simp [start, times]
      refine ⟨bitEncode times, ?_, (check_iff hx (bitDecode_bitEncode times)).mpr ⟨hlen, ?_⟩⟩
      · obtain ⟨hn, hy, hd⟩ := input_bounds hx
        refine (encode_times_length times _ ?_).trans (Nat.mul_le_mul_right _ (hlen ▸ hn))
        intro a ha
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
        obtain ⟨h₁, h₂⟩ := hl j
        exact ⟨times_size (by omega) (hd j) hy, times_size (by omega) (hd j) hy⟩
      · apply (rows_iff i times hlen).mpr
        refine ⟨fun j => ?_, fun j k hjk => ?_⟩
        · simpa only [hstart, localDataOK, decide_eq_true_eq, time₁, time₂, dueDate] using
            (show _ ∧ _ ∧ _ from ⟨ho j, (hl j).1, (hl j).2⟩)
        · simpa only [hstart, apartDataOK, decide_eq_true_eq, time₁, time₂] using
            And.intro (hm₁ j k hjk) (hm₂ j k hjk)
    · rintro ⟨w, _, hok⟩
      cases hw : bitDecode (α := List Times) w with
      | none => simp [check, hw] at hok
      | some times =>
        obtain ⟨hlen, hlocal, hapart⟩ := (check_iff hx hw).mp hok
        obtain ⟨hl, ha⟩ := (rows_iff i times hlen).mp ⟨hlocal, hapart⟩
        simp only [localDataOK, decide_eq_true_eq] at hl
        simp only [apartDataOK, decide_eq_true_eq] at ha
        exact ⟨fun j => (start i times hlen j).1, fun j => (start i times hlen j).2,
          fun j k hjk => (ha j k hjk).1, fun j k hjk => (ha j k hjk).2,
          fun j => (hl j).1, fun j => (hl j).2⟩

end Helpers

/-- **OPEN SHOP O2||Lmax belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem twoProcessorOpenShopMaximumLateness_mem_NP :
    twoProcessorOpenShopMaximumLatenessDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.X * (6 * (Polynomial.X + 2) + 3), fun q => check q.1 q.2,
    polyVerify, fun x => ?_⟩
  simpa using accept_iff x

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorOpenShopMaximumLateness
