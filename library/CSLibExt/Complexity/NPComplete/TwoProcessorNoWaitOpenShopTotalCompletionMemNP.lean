/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorNoWaitOpenShopTotalCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn
import Mathlib.Order.Interval.Set.Disjoint
import Mathlib.Tactic.FinCases

/-!
# NO-WAIT OPEN SHOP `O2|no-wait|ΣC_i` belongs to NP

Each job carries a positive serial number, the running sum of completion times, and a pair
of start and finish times on each machine. The verifier scans jobs and entries in lockstep,
checks successive entries against a one-frame shift, and compares all pairs of entries.
The serial numbers distinguish different jobs even when they have identical processing times.
Testing binary sums uses the SUBSET-SUM verifier with both summands selected.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitOpenShopTotalCompletion

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.OpenShopScheduling (OpenShopSchedulingInstance)
open MetaMathlibExt.Complexity.NPComplete.NoWaitFlowShopScheduling (IsOpenShopSchedule taskLength)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private abbrev Times := ℕ × ℕ
private abbrev Entry := (ℕ × ℕ) × Times × Times
private abbrev Jobs := List (List ℕ)

private def sentinel : Entry := ((0, 0), (0, 0), (0, 0))

private def finish (e : Entry) : ℕ := max e.2.1.2 e.2.2.2

private def fits (K a b : ℕ) (e : Entry) : Bool :=
  decide (0 < e.1.1) && !decide (K < e.1.2) &&
  decide (e.2.1.1 + a = e.2.1.2) && decide (e.2.2.1 + b = e.2.2.2) &&
  (decide (e.2.1.2 = e.2.2.1) || decide (e.2.2.2 = e.2.1.1))

private def row (K : ℕ) (r : List ℕ) (e : Entry) : Bool :=
  decide (r.length = 2) && fits K (r.getD 0 0) (r.getD 1 0) e

-- Only the final padding entry may have serial number zero.
private def step (p q : Entry) : Bool :=
  decide (q.1.1 = 0) ||
    (decide (p.1.1 + 1 = q.1.1) && decide (p.1.2 + finish q = q.1.2))

private def apart (a b : Times) : Bool :=
  (decide (a.1 < b.1) && !decide (b.1 < a.2)) ||
  (decide (b.1 < a.1) && !decide (a.1 < b.2))

private def compatible (p q : Entry) : Bool :=
  decide (p.1.1 = q.1.1) || (apart p.2.1 q.2.1 && apart p.2.2 q.2.2)

private def check (i : OpenShopSchedulingInstance) (c : List Entry) : Bool :=
  decide (i.1 = 2) && (decide (i.2.1.length = c.length) &&
    (i.2.1.zip c).all fun z => row i.2.2 z.1 z.2) &&
  (((sentinel :: c).zip (c ++ [sentinel])).all fun z => step z.1 z.2) &&
  c.all fun p => c.all (compatible p)

/-! ### Reading the two simultaneous list scans by job index -/

private def ledger {n : ℕ} (e : Fin n → Entry) : Fin (n + 1) → Entry :=
  Fin.cons (α := fun _ => Entry) sentinel e

private theorem check_iff (J : Jobs) (K : ℕ) (e : Fin J.length → Entry) :
    check (2, J, K) (List.ofFn e) = true ↔
      (∀ j, row K (J.get j) (e j) = true) ∧
      (∀ j, step (ledger e j.castSucc) (e j) = true) ∧
      ∀ j k, compatible (e j) (e k) = true := by
  have rows : J.zip (List.ofFn e) = List.ofFn fun j => (J.get j, e j) := by
    apply List.ext_getElem
    · simp
    · intro j hj hj'
      simp only [List.getElem_zip, List.getElem_ofFn, List.get_eq_getElem]
  have shifted : (sentinel :: List.ofFn e).zip (List.ofFn e ++ [sentinel]) =
      (List.ofFn fun j => (ledger e j.castSucc, e j)) ++ [(ledger e (Fin.last _), sentinel)] := by
    have h : sentinel :: List.ofFn e = List.ofFn (ledger e) := by
      rw [List.ofFn_succ]
      simp [ledger]
    rw [h]
    apply List.ext_getElem
    · simp
    · intro j hj hj'
      by_cases hlt : j < J.length
      · rw [List.getElem_zip, List.getElem_ofFn, List.getElem_append_left (by simpa using hlt),
          List.getElem_ofFn, List.getElem_append_left (by simpa using hlt), List.getElem_ofFn]
        rfl
      · simp only [List.length_append, List.length_cons, List.length_nil, List.length_ofFn] at hj'
        obtain rfl : j = J.length := by omega
        rw [List.getElem_zip, List.getElem_ofFn]
        simp [List.getElem_append_right, Fin.last]
  simp only [check, rows, shifted, List.length_ofFn, decide_true, Bool.true_and,
    Bool.and_eq_true, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
    List.all_eq_true, List.forall_mem_ofFn_iff]
  simp [step, sentinel, and_assoc]

private def running {n : ℕ} (f : Fin n → ℕ) (k : ℕ) := ((List.ofFn f).take k).sum

private theorem running_succ {n : ℕ} (f : Fin n → ℕ) (j : Fin n) :
    running f (j.val + 1) = running f j.val + f j := by
  unfold running
  rw [List.take_succ_eq_append_getElem (by simp)]
  simp

private theorem running_total {n : ℕ} (f : Fin n → ℕ) : running f n = ∑ j, f j := by
  rw [running, List.take_of_length_le (by simp), Fin.sum_ofFn]

private theorem running_le {n : ℕ} (f : Fin n → ℕ) (k : ℕ) : running f k ≤ ∑ j, f j := by
  rw [← Fin.sum_ofFn]
  apply Nat.le.intro (k := ((List.ofFn f).drop k).sum)
  rw [running, ← List.sum_append, List.take_append_drop]

private theorem row_iff (K : ℕ) (r : List ℕ) (e : Entry) :
    row K r e = true ↔ r.length = 2 ∧ 0 < e.1.1 ∧ e.1.2 ≤ K ∧
      e.2.1.1 + r.getD 0 0 = e.2.1.2 ∧ e.2.2.1 + r.getD 1 0 = e.2.2.2 ∧
      (e.2.1.2 = e.2.2.1 ∨ e.2.2.2 = e.2.1.1) := by
  simp [row, fits, and_assoc]

private theorem ledger_spec {J : Jobs} {K : ℕ} {e : Fin J.length → Entry}
    (hr : ∀ j, row K (J.get j) (e j) = true)
    (hs : ∀ j, step (ledger e j.castSucc) (e j) = true) (i : Fin (J.length + 1)) :
    (ledger e i).1 = (i.val, running (finish ∘ e) i.val) ∧ (ledger e i).1.2 ≤ K := by
  induction i using Fin.induction with
  | zero => simp [ledger, sentinel, running]
  | succ j ih =>
    obtain ⟨-, hp, hk, -⟩ := (row_iff _ _ _).mp (hr j)
    have h := hs j
    simp only [step, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ih.1,
      Fin.val_castSucc, Nat.ne_of_gt hp, false_or] at h
    rw [Fin.val_succ, running_succ]
    simp only [ledger, Fin.cons_succ, Function.comp_apply]
    exact ⟨Prod.ext h.1.symm h.2.symm, hk⟩

private theorem apart_iff (a b : Times) :
    apart a b = true ↔ (a.1 < b.1 ∧ a.2 ≤ b.1) ∨ (b.1 < a.1 ∧ b.2 ≤ a.1) := by
  simp [apart]

private theorem sup_two (f : Fin 2 → ℕ) : Finset.univ.sup f = max (f 0) (f 1) := by
  rw [Finset.univ_fin2, Finset.sup_insert, Finset.sup_singleton]

private def operation (e : Entry) (p : Fin 2) : Times := if p = 0 then e.2.1 else e.2.2

private theorem sound_two {J : Jobs} {K : ℕ} {e : Fin J.length → Entry}
    (hc : check (2, J, K) (List.ofFn e) = true) :
    WellFormed (2, J, K) ∧ TwoProcessorNoWaitOpenShopTotalCompletionFeasible (2, J, K) := by
  obtain ⟨hr, hs, hp⟩ := (check_iff _ _ _).mp hc
  have hrow := fun j => (row_iff _ _ _).mp (hr j)
  have ht (j : Fin J.length) : (e j).1.1 = j.val + 1 := by
    simpa [ledger] using congrArg Prod.fst (ledger_spec hr hs j.succ).1
  have hsep (p : Fin 2) (j k : Fin J.length) (hne : j ≠ k) :
      apart (operation (e j) p) (operation (e k) p) = true := by
    have h := hp j k
    simp only [compatible, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, ht] at h
    have ha := h.resolve_left (fun eq => hne (Fin.ext (Nat.succ.inj eq)))
    unfold operation
    split
    · exact ha.1
    · exact ha.2
  let σ := fun (p : Fin 2) (j : Fin J.length) => (operation (e j) p).1
  have hend (p : Fin 2) (j : Fin J.length) :
      σ p j + taskLength (2, J, K) p j = (operation (e j) p).2 := by
    obtain ⟨-, -, -, ha, hb, -⟩ := hrow j
    fin_cases p
    · exact ha
    · exact hb
  have htotal : (∑ j, finish (e j)) ≤ K := by
    obtain ⟨he, hk⟩ := ledger_spec hr hs (Fin.last _)
    rw [he, Fin.val_last, running_total] at hk
    exact hk
  have hnw (j : Fin J.length) : (e j).2.1.2 = (e j).2.2.1 ∨ (e j).2.2.2 = (e j).2.1.1 :=
    (hrow j).2.2.2.2.2
  refine ⟨⟨rfl, ?_⟩, σ, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact List.forall_mem_iff_get.mpr fun j => (hrow j).1
  · intro p j k he
    by_contra hne
    have h := (apart_iff _ _).mp (hsep p j k hne)
    change (operation (e j) p).1 = (operation (e k) p).1 at he
    omega
  · intro p j k hlt
    rw [hend]
    have h := (apart_iff _ _).mp (hsep p k j (ne_of_apply_ne (σ p) hlt.ne))
    change (operation (e k) p).1 < (operation (e j) p).1 at hlt
    exact (h.resolve_right fun h' => hlt.not_ge h'.1.le).2
  · intro j p q hne
    rw [Set.Ico_disjoint_Ico, hend, hend]
    have h := hnw j
    change Fin 2 at p q
    fin_cases p <;> fin_cases q <;> simp [σ, operation] at hne ⊢ <;> omega
  · intro p j
    rw [hend]
    have h := (Finset.single_le_sum (f := fun k => finish (e k))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans htotal
    exact le_trans (by unfold operation finish; split <;> omega) h
  · intro j
    rcases hnw j with h | h
    · exact ⟨0, 1, zero_ne_one, ((hend 0 j).trans h).symm⟩
    · exact ⟨1, 0, one_ne_zero, ((hend 1 j).trans h).symm⟩
  · simp only [sup_two, hend]
    exact htotal

private theorem sound {i : OpenShopSchedulingInstance} {c : List Entry} (h : check i c = true) :
    WellFormed i ∧ TwoProcessorNoWaitOpenShopTotalCompletionFeasible i := by
  obtain ⟨m, J, K⟩ := i
  have h' := h
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h'
  obtain ⟨⟨⟨rfl, hl, -⟩, -⟩, -⟩ := h'
  let e := fun j : Fin J.length => c.get (j.cast hl)
  have he : List.ofFn e = c := by
    apply List.ext_getElem
    · simpa using hl
    · intro j hj hj'
      rw [List.getElem_ofFn]
      rfl
  apply sound_two (e := e)
  rwa [he]

private theorem complete {J : Jobs} {K : ℕ} (hw : WellFormed (2, J, K))
    (hf : TwoProcessorNoWaitOpenShopTotalCompletionFeasible (2, J, K)) :
    ∃ e : Fin J.length → Entry, check (2, J, K) (List.ofFn e) = true := by
  obtain ⟨σ, ⟨hinj, hbefore, -, -⟩, hnw, hsum⟩ := hf
  let op := fun (p : Fin 2) (j : Fin J.length) => (σ p j, σ p j + taskLength (2, J, K) p j)
  let cost := fun j => max (op 0 j).2 (op 1 j).2
  let e := fun j => ((j.val + 1, running cost (j.val + 1)), op 0 j, op 1 j)
  have hbound : (∑ j, cost j) ≤ K := by
    simp only [sup_two] at hsum
    exact hsum
  have hprev (j : Fin (J.length + 1)) : (ledger e j).1 = (j.val, running cost j.val) := by
    induction j using Fin.cases with
    | zero => simp [ledger, sentinel, running]
    | succ j => simp [ledger, e]
  refine ⟨e, (check_iff _ _ _).mpr ⟨?_, ?_, ?_⟩⟩
  · intro j
    refine (row_iff _ _ _).mpr ⟨hw.2 _ (List.get_mem _ _), Nat.succ_pos _,
      (running_le cost _).trans hbound, rfl, rfl, ?_⟩
    obtain ⟨p, q, hne, heq⟩ := hnw j
    change Fin 2 at p q
    fin_cases p <;> fin_cases q
    · exact (hne rfl).elim
    · exact Or.inl heq.symm
    · exact Or.inr heq.symm
    · exact (hne rfl).elim
  · intro j
    simp only [step, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, hprev,
      Fin.val_castSucc]
    exact Or.inr ⟨rfl, (running_succ cost j).symm⟩
  · intro j k
    by_cases hj : j = k
    · simp [compatible, hj]
    have ha (p : Fin 2) : apart (op p j) (op p k) = true := by
      apply (apart_iff _ _).mpr
      rcases lt_or_gt_of_ne ((hinj p).ne hj) with h | h
      · exact Or.inl ⟨h, hbefore p k j h⟩
      · exact Or.inr ⟨h, hbefore p j k h⟩
    simp only [compatible, Bool.or_eq_true, Bool.and_eq_true]
    exact Or.inr ⟨ha 0, ha 1⟩

/-! ### The verifier on arbitrary bit strings -/

private abbrev Bits := List Bool

private def readPair (x : Bits) : Times := (decodeNat (firstFrame x), decodeNat (afterFrame x))

private def readEntry (x : Bits) : Entry :=
  (readPair (firstFrame x), readPair (firstFrame (afterFrame x)),
    readPair (afterFrame (afterFrame x)))

private def readRow (d r w : Bits) : Bool :=
  frameCountEq (encodeNat 2) r && fits (decodeNat d) (decodeNat (frameAt [] r))
    (decodeNat (frameAt (encodeNat 1) r)) (readEntry w)

private def readStep (_d p q : Bits) : Bool := step (readEntry p) (readEntry q)

private def readCompatible (p q : Bits) : Bool := compatible (readEntry p) (readEntry q)

private def scanCheck (x w : Bits) : Bool :=
  decide (decodeNat (firstFrame x) = 2) &&
  all2 readRow (afterFrame (afterFrame x)) (firstFrame (afterFrame x)) w &&
  all2 readStep [] (delimit (bitEncode sentinel) ++ w) (w ++ bitEncode [sentinel]) &&
  allF (fun c p => allF readCompatible p c) w w

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := OpenShopSchedulingInstance) q.1).isSome &&
  (bitDecode (α := List Entry) q.2).isSome && scanCheck q.1 q.2

private theorem readPair_eq {x : Bits} {p : Times} (h : bitDecode x = some p) :
    readPair x = p := by
  obtain ⟨ha, hb⟩ := decode_pair_fields h
  exact Prod.ext (Option.some.inj ha) (Option.some.inj hb)

private theorem readEntry_eq {x : Bits} {e : Entry} (h : bitDecode x = some e) :
    readEntry x = e := by
  obtain ⟨ha, hbc⟩ := decode_pair_fields h
  obtain ⟨hb, hc⟩ := decode_pair_fields hbc
  rw [readEntry, readPair_eq ha, readPair_eq hb, readPair_eq hc]

private theorem readRow_eq {d r w : Bits} {K : ℕ} {a : List ℕ} {e : Entry}
    (hd : bitDecode d = some K) (hr : bitDecode r = some a) (hw : bitDecode w = some e) :
    readRow d r w = row K a e := by
  have hK : decodeNat d = K := Option.some.inj hd
  rw [readRow, frameCountEq_decode hr, row, readEntry_eq hw, hK]
  change (decide (a.length = 2) && _) = _
  by_cases ha : a.length = 2
  · have h0 : decodeNat (frameAt [] r) = a[0]'(by omega) :=
      Option.some.inj (frameAt_decode hr (j := []) (show 0 < a.length by omega))
    have h1 : decodeNat (frameAt (encodeNat 1) r) = a[1]'(by omega) :=
      Option.some.inj (frameAt_decode hr (j := encodeNat 1) (show 1 < a.length by omega))
    rw [h0, h1, List.getD_eq_getElem _ 0 (by omega), List.getD_eq_getElem _ 0 (by omega)]
  · simp [ha]

-- Append one padding entry without assuming that the witness itself is canonical.
private theorem decode_pad {w : Bits} {c : List Entry} (hw : bitDecode w = some c) :
    bitDecode (w ++ bitEncode [sentinel]) = some (c ++ [sentinel]) := by
  change (undelimitBlocks w).bind (List.mapM bitDecode) = some c at hw
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hw
  have eq : w ++ bitEncode [sentinel] = ((bs ++ [bitEncode sentinel]).map delimit).flatten := by
    rw [blocks_decode_sound hb, List.map_append, List.flatten_append]
    rfl
  rw [eq]
  change (undelimitBlocks _).bind (List.mapM bitDecode) = _
  rw [undelimitBlocks_flatten_delimit, Option.bind_some, List.mapM_append]
  simp [hm, bitDecode_bitEncode]

private theorem scanCheck_eq {x w : Bits} {i : OpenShopSchedulingInstance} {c : List Entry}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : scanCheck x w = check i c := by
  obtain ⟨hm, hJK⟩ := decode_pair_fields hx
  obtain ⟨hJ, hK⟩ := decode_pair_fields hJK
  have hleft : bitDecode (delimit (bitEncode sentinel) ++ w) = some (sentinel :: c) := by
    rw [decode_list_delimit, bitDecode_bitEncode, hw]
    rfl
  have hm' : decodeNat (firstFrame x) = i.1 := Option.some.inj hm
  unfold scanCheck check
  rw [hm', all2_decode (Q := row i.2.2) hJ hw (fun _ _ _ _ => readRow_eq hK),
    all2_decode (Q := step) hleft (decode_pad hw) (by
      intro p q a b ha hb
      rw [readStep, readEntry_eq ha, readEntry_eq hb]),
    allF_decode (Q := fun p => c.all (compatible p)) hw (by
      intro p a ha
      apply allF_decode hw
      intro q b hb
      rw [readCompatible, readEntry_eq ha, readEntry_eq hb])]
  simp only [List.length_append, List.length_cons, List.length_nil, decide_true, Bool.true_and]

/-! ### Polynomial time on the concrete encoding -/

open Cslib.Complexity Karp FramedCNF

-- Use a fixed two-bit mask. Normalization is essential for noncanonical input fields.
private theorem sumTest {a b t : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b)
    (ht : IsPolyTime t) :
    IsPolyTime fun s => decide (decodeNat (a s) + decodeNat (b s) = decodeNat (t s)) := by
  have hn := NormalizeMachine.isPolyTime_normalizeNat
  have hdata := polyPack (ht.comp hn) (polyPack (ha.comp hn)
    ((hb.comp hn).comp StreamScan.polyDelimit))
  have htest := (StreamScan.polyPair hdata (polyConst [true, true])).comp isPolyTime_ssCheck
  convert htest using 2 with s
  simp only [Function.comp_apply, normalizeNat_eq_encode_decode]
  have h := SSVerify.ssCheck_encode [decodeNat (a s), decodeNat (b s)] (decodeNat (t s))
    [true, true]
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  simpa [encodeSS, SSVerify.pick] using h.symm

private theorem polyRow : IsPolyTime fun s => readRow (firstFrame s) (firstFrame (afterFrame s))
    (afterFrame (afterFrame s)) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have job := a.comp f
  have w := a.comp a
  have left := (w.comp a).comp f
  have right := (w.comp a).comp a
  have ht := polyNatLt (polyConst []) ((w.comp f).comp f)
  have hk := polyNotB (polyNatLt f ((w.comp f).comp a))
  have hl := sumTest (left.comp f) (polyFrameAt (polyConst []) job) (left.comp a)
  have hr := sumTest (right.comp f) (polyFrameAt (polyConst (encodeNat 1)) job) (right.comp a)
  have hw := combine Bool.or (polyNatEq (left.comp a) (right.comp f))
    (polyNatEq (right.comp a) (left.comp f))
  exact combine Bool.and (polyFrameCountEq (polyConst (encodeNat 2)) job)
    (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and ht hk) hl) hr) hw)

private theorem polyStep : IsPolyTime fun s => readStep (firstFrame s) (firstFrame (afterFrame s))
    (afterFrame (afterFrame s)) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have p := (a.comp f).comp f
  have q := a.comp a
  have t := q.comp f
  have l := ((q.comp a).comp f).comp a
  have r := ((q.comp a).comp a).comp a
  have hm := polyIte (polyNatLt l r) r l
  have hsum := sumTest (p.comp a) hm (t.comp a)
  have hnext := sumTest (p.comp f) (polyConst (encodeNat 1)) (t.comp f)
  have h := combine Bool.or (polyNatEq (t.comp f) (polyConst [])) (combine Bool.and hnext hsum)
  convert h using 2 with s
  rw [Bool.eq_iff_iff]
  simp only [readStep, step, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  simp only [Function.comp_apply, readEntry, readPair, finish]
  split <;> rename_i hlt
  · rw [max_eq_right hlt.le]
    rfl
  · rw [max_eq_left (not_lt.mp hlt)]
    rfl

private theorem polyApart {x y : Bits → Bits} (hx : IsPolyTime x) (hy : IsPolyTime y) :
    IsPolyTime fun s => apart (readPair (x s)) (readPair (y s)) := by
  have l := hx.comp polyFirstFrame
  have r := hy.comp polyFirstFrame
  exact combine Bool.or
    (combine Bool.and (polyNatLt l r) (polyNotB (polyNatLt r (hx.comp polyAfterFrame))))
    (combine Bool.and (polyNatLt r l) (polyNotB (polyNatLt l (hy.comp polyAfterFrame))))

private theorem polyScanCheck {x w : Bits → Bits} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun s => scanCheck (x s) (w s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hp : IsPolyTime fun s => readCompatible (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNatEq ((f.comp f).comp f) ((a.comp f).comp f)) (combine Bool.and
      (polyApart ((f.comp a).comp f) ((a.comp a).comp f))
      (polyApart ((f.comp a).comp a) ((a.comp a).comp a)))
  have hall := polyAllF (P := fun c p => allF readCompatible p c) (polyAllF hp a f) hw hw
  have he := polyAll2 polyRow ((hx.comp a).comp a) ((hx.comp a).comp f) hw
  have hs := polyAll2 polyStep (polyConst []) (polyPack (polyConst (bitEncode sentinel)) hw)
    (StreamScan.polyAppend hw (polyConst (bitEncode [sentinel])))
  exact combine Bool.and (combine Bool.and (combine Bool.and
    (polyNatEq (hx.comp f) (polyConst (encodeNat 2))) he) hs) hall

private theorem polyVerify : IsPolyTime verify := by
  have hn := polyDecodable_nat
  have pair := polyDecodable_prod hn hn
  have hc := polyDecodable_list (polyDecodable_prod pair (polyDecodable_prod pair pair))
  have hi := polyDecodable_prod hn
    (polyDecodable_prod (polyDecodable_list (polyDecodable_list hn)) hn)
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have x := polyFirstFrame.comp hu
  have w := polyAfterFrame.comp hu
  apply polyFromRaw (combine Bool.and (combine Bool.and (hi _ x) (hc _ w)) (polyScanCheck x w))
  rintro ⟨u, v⟩
  rw [show bitEncode (u, v) = delimit (bitEncode u) ++ bitEncode v from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-! ### A quadratic bound on the canonical witness -/

private theorem encoded_bound (c : List Entry) (m : ℕ)
    (h : ∀ p ∈ c, p.1.1.size ≤ m ∧ p.1.2.size ≤ m ∧ p.2.1.1.size ≤ m ∧
      p.2.1.2.size ≤ m ∧ p.2.2.1.size ≤ m ∧ p.2.2.2.size ≤ m) :
    (bitEncode c).length ≤ c.length * (30 * m + 15) := by
  induction c with
  | nil => exact Nat.zero_le _
  | cons p c ih =>
    have hp := h p (by simp)
    have hc := ih fun q hq => h q (by simp [hq])
    change (delimit (delimit (bitEncode p.1) ++ (delimit (bitEncode p.2.1) ++
      bitEncode p.2.2)) ++ bitEncode c).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length,
      List.length_cons, Nat.add_mul]
    omega

private theorem witness_bound {x : Bits} {J : Jobs} {K : ℕ} {e : Fin J.length → Entry}
    (hx : bitDecode x = some (2, J, K)) (hc : check (2, J, K) (List.ofFn e) = true) :
    (bitEncode (List.ofFn e)).length ≤ x.length * (30 * (x.length + 1) + 15) := by
  have hn := decoded_middle_list_length_le hx
  have hK : K.size ≤ x.length + 1 := by
    have hk : decodeNat (afterFrame (afterFrame x)) = K :=
      Option.some.inj (decode_pair_fields (decode_pair_fields hx).2).2
    rw [← hk, ← BinaryNatEncoding.length_encodeNat, ← normalizeNat_eq_encode_decode]
    exact (length_normalizeNat_le _).trans (Nat.add_le_add_right
      ((length_afterFrame_le _).trans (length_afterFrame_le _)) _)
  obtain ⟨hr, hs, -⟩ := (check_iff _ _ _).mp hc
  apply le_trans (encoded_bound _ (x.length + 1) ?_)
  · rw [List.length_ofFn]
    exact Nat.mul_le_mul_right _ hn
  rw [List.forall_mem_ofFn_iff]
  intro j
  obtain ⟨-, hpos, ht, ha, hb, -⟩ := (row_iff _ _ _).mp (hr j)
  have htag : (e j).1.1 = j.val + 1 := by
    simpa [ledger] using congrArg Prod.fst (ledger_spec hr hs j.succ).1
  have hsum := hs j
  simp only [step, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, Nat.ne_of_gt hpos,
    false_or] at hsum
  have hfin := hsum.2
  unfold finish at hfin
  have small (a : ℕ) (ha : a ≤ K) := (Nat.size_le_size ha).trans hK
  refine ⟨?_, small _ ht, small _ (by omega), small _ (by omega), small _ (by omega),
    small _ (by omega)⟩
  rw [htag]
  exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)

/-- **NO-WAIT OPEN SHOP `O2|no-wait|ΣC_i` belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem twoProcessorNoWaitOpenShopTotalCompletion_mem_NP :
    twoProcessorNoWaitOpenShopTotalCompletionDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.X * (Polynomial.C 30 * (Polynomial.X + 1) + Polynomial.C 15),
    verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := OpenShopSchedulingInstance) x with
  | none => simp [twoProcessorNoWaitOpenShopTotalCompletionDec, hx, verify]
  | some i =>
    simp only [twoProcessorNoWaitOpenShopTotalCompletionDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨m, J, K⟩ := i
      have hm : m = 2 := hw.1
      subst m
      obtain ⟨e, hc⟩ := complete hw hf
      refine ⟨bitEncode (List.ofFn e), ?_, ?_⟩
      · simpa using witness_bound hx hc
      · simp [verify, hx, bitDecode_bitEncode, scanCheck_eq hx (bitDecode_bitEncode _), hc]
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := List Entry) w with
      | none => simp [verify, hw] at hv
      | some c => exact sound (c := c) (by simpa [verify, hx, hw, scanCheck_eq hx hw] using hv)

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitOpenShopTotalCompletion
