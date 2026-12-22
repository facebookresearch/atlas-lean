/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorOpenShopMeanFlowTimeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Interval.Set.Disjoint
import Mathlib.Tactic.FinCases

/-!
# NP membership for two-processor open-shop mean flow time

In job order, record the two start and finish times, the remaining job count and the
remaining sum of completion times. Comparing consecutive records with a final zero record
checks both suffix statistics. The count gives distinct labels even for zero-duration jobs,
so an all-pairs test can enforce injectivity without confusing a job with another copy.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorOpenShopMeanFlowTime

open OpenShopScheduling (OpenShopSchedulingInstance)
open NoWaitFlowShopScheduling (IsOpenShopSchedule taskLength)
open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

-- A slot holds (start, end) on processor 0 and (start, end) on processor 1.
private abbrev Slot := (ℕ × ℕ) × (ℕ × ℕ)
-- The two suffix statistics include the current job.
private abbrev Row := ℕ × ℕ × Slot
private abbrev Bits := List Bool

private def finish (s : Slot) := max s.1.2 s.2.2

private def localOK (a b : ℕ) (s : Slot) : Bool :=
  decide (s.1.1 + a = s.1.2) && decide (s.2.1 + b = s.2.2) &&
    !decide (max s.1.1 s.2.1 < min s.1.2 s.2.2)

private def jobOK (j : List ℕ) (s : Slot) : Bool :=
  decide (j.length = 2) && localOK (j.getD 0 0) (j.getD 1 0) s

-- For an ordered pair of different jobs, it suffices to test the forward implication.
private def ordered (u v : ℕ × ℕ) : Bool :=
  !decide (u.1 = v.1) && (!decide (u.1 < v.1) || !decide (v.1 < u.2))

private def compatible (s t : Slot) : Bool := ordered s.1 t.1 && ordered s.2 t.2

private def Valid (jobs : List (List ℕ)) (K : ℕ) (d : Fin jobs.length → Slot) : Prop :=
  0 < jobs.length ∧ (∀ j, jobOK (jobs.get j) (d j) = true) ∧
    (∀ j k, j ≠ k → compatible (d j) (d k) = true) ∧ (∑ j, finish (d j)) ≤ K

private theorem job_spec (j : List ℕ) (s : Slot) : jobOK j s = true ↔
    j.length = 2 ∧ s.1.1 + j.getD 0 0 = s.1.2 ∧ s.2.1 + j.getD 1 0 = s.2.2 ∧
    Disjoint (Set.Ico s.1.1 s.1.2) (Set.Ico s.2.1 s.2.2) := by
  simp only [jobOK, localOK, Set.Ico_disjoint_Ico, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not, not_lt, and_assoc]

private theorem ordered_spec (u v : ℕ × ℕ) : ordered u v = true ↔
    u.1 ≠ v.1 ∧ (u.1 < v.1 → u.2 ≤ v.1) := by
  simp [ordered, imp_iff_not_or]

private theorem sup_two (f : Fin 2 → ℕ) : Finset.univ.sup f = max (f 0) (f 1) := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le (Finset.le_sup (Finset.mem_univ _)) (Finset.le_sup (Finset.mem_univ _))

private theorem valid_iff (J : List (List ℕ)) (K : ℕ) :
    (∃ d, Valid J K d) ↔
      WellFormed (2, J, K) ∧ TwoProcessorOpenShopMeanFlowTimeFeasible (2, J, K) := by
  constructor
  · rintro ⟨d, hn, hj, hp, hs⟩
    have h j := (job_spec _ _).mp (hj j)
    simp only [compatible, Bool.and_eq_true, ordered_spec] at hp
    let σ : Fin 2 → Fin J.length → ℕ := fun p j => if p = 0 then (d j).1.1 else (d j).2.1
    have h₀ (j : Fin J.length) : σ 0 j + taskLength (2, J, K) 0 j = (d j).1.2 :=
      (h j).2.1
    have h₁ (j : Fin J.length) : σ 1 j + taskLength (2, J, K) 1 j = (d j).2.2 :=
      (h j).2.2.1
    have hsum : (∑ j, Finset.univ.sup (fun p => σ p j + taskLength (2, J, K) p j)) ≤ K := by
      simpa only [sup_two, h₀, h₁, finish] using hs
    refine ⟨⟨rfl, ?_, hn⟩, σ, ⟨?_, ?_, ?_, ?_⟩, hsum⟩
    · intro job hm
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hm
      exact (h j).1
    · intro p j k he
      by_contra hne
      change Fin 2 at p
      fin_cases p
      · exact (hp j k hne).1.1 he
      · exact (hp j k hne).2.1 he
    · intro p j k hlt
      have hne : k ≠ j := fun e => (ne_of_lt hlt) (congrArg (σ p) e)
      change Fin 2 at p
      fin_cases p
      · exact (h₀ k).le.trans ((hp k j hne).1.2 hlt)
      · exact (h₁ k).le.trans ((hp k j hne).2.2 hlt)
    · intro j p q hne
      change Fin 2 at p q
      have hd := (h j).2.2.2
      rw [← h₀ j, ← h₁ j] at hd
      fin_cases p <;> fin_cases q
      · exact (hne rfl).elim
      · exact hd
      · exact hd.symm
      · exact (hne rfl).elim
    · intro p j
      exact (Finset.le_sup (f := fun q => σ q j + taskLength (2, J, K) q j)
        (Finset.mem_univ p)).trans ((Finset.single_le_sum (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ j)).trans hsum)
  · rintro ⟨⟨_, hw, hn⟩, σ, ⟨hi, ho, hd, _⟩, hs⟩
    let t (p : Fin 2) (j : Fin J.length) := (σ p j, σ p j + taskLength (2, J, K) p j)
    refine ⟨fun j => (t 0 j, t 1 j), hn, fun j => (job_spec _ _).mpr ?_, ?_, ?_⟩
    · exact ⟨hw _ (List.get_mem _ _), rfl, rfl, hd j 0 1 (show (0 : Fin 2) ≠ 1 by decide)⟩
    · intro j k hne
      have h (p : Fin 2) : ordered (t p j) (t p k) = true :=
        (ordered_spec _ _).mpr ⟨(hi p).ne hne, ho p k j⟩
      exact Bool.and_eq_true_iff.mpr ⟨h 0, h 1⟩
    · simpa only [sup_two, finish, t] using hs

/-! ### Suffix counts and sums -/

private def stopRow : Row := (0, 0, (0, 0), (0, 0))

private def record : List Slot → List Row
  | [] => []
  | s :: ss => (ss.length + 1, finish s + (ss.map finish).sum, s) :: record ss

private def step (r t : Row) : Bool :=
  decide (t.1 + 1 = r.1) && decide (finish r.2.2 + t.2.1 = r.2.1)

private def links (rs : List Row) : Bool :=
  (rs.zip (rs.tail ++ [stopRow])).all fun p => step p.1 p.2

private theorem links_cons (r : Row) (rs : List Row) :
    links (r :: rs) = (step r (rs.headD stopRow) && links rs) := by
  cases rs <;> simp [links]

private theorem record_head (ss : List Slot) :
    ((record ss).headD stopRow).1 = ss.length ∧
    ((record ss).headD stopRow).2.1 = (ss.map finish).sum := by
  cases ss <;> simp [record, stopRow]

private theorem links_iff (rs : List Row) : links rs = true ↔ ∃ ss, rs = record ss := by
  induction rs with
  | nil => exact iff_of_true rfl ⟨[], rfl⟩
  | cons r rs ih =>
    rw [links_cons, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hl, ss, rfl⟩
      simp only [step, Bool.and_eq_true, decide_eq_true_eq, (record_head ss).1,
        (record_head ss).2] at hl
      exact ⟨r.2.2 :: ss, congrArg (· :: record ss) (Prod.ext hl.1.symm
        (Prod.ext hl.2.symm rfl))⟩
    · rintro ⟨_ | ⟨s, ss⟩, he⟩
      · contradiction
      simp only [record, List.cons.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      refine ⟨?_, ss, rfl⟩
      simp only [step, (record_head ss).1, (record_head ss).2, decide_true, Bool.and_self]

private theorem length_record (ss : List Slot) : (record ss).length = ss.length := by
  induction ss <;> simp_all [record]

private theorem record_get (ss : List Slot) (i : ℕ) (hi : i < ss.length) :
    ((record ss)[i]'(by rwa [length_record])).1 = ss.length - i ∧
    ((record ss)[i]'(by rwa [length_record])).2.2 = ss[i] := by
  induction ss generalizing i with
  | nil => contradiction
  | cons s ss ih =>
    cases i with
    | zero => simp [record]
    | succ i => simpa [record] using ih i (Nat.lt_of_succ_lt_succ hi)

private def pairOK (r t : Row) := decide (r.1 = t.1) || compatible r.2.2 t.2.2

private def Accept (J : List (List ℕ)) (K : ℕ) (rs : List Row) : Prop :=
  J.length = rs.length ∧ 0 < rs.length ∧ links rs = true ∧
  (rs.headD stopRow).2.1 ≤ K ∧
  (∀ p ∈ J.zip rs, jobOK p.1 p.2.2.2 = true) ∧
  ∀ r ∈ rs, ∀ t ∈ rs, pairOK r t = true

private theorem accept_record (J : List (List ℕ)) (K : ℕ) (d : Fin J.length → Slot) :
    Accept J K (record (List.ofFn d)) ↔ Valid J K d := by
  let rs := record (List.ofFn d)
  have hl : rs.length = J.length := by simp [rs, length_record]
  let row (j : Fin J.length) := rs[j.val]'(by rw [hl]; exact j.isLt)
  have hr (j : Fin J.length) : (row j).1 = J.length - j.val ∧ (row j).2.2 = d j := by
    simpa [row, rs] using record_get (List.ofFn d) j.val (by simp)
  have hm (r : Row) : r ∈ rs ↔ ∃ j, row j = r := by
    constructor
    · intro h
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h
      exact ⟨⟨i, by rwa [← hl]⟩, rfl⟩
    · rintro ⟨j, rfl⟩
      exact List.getElem_mem _
  have hz (p : List ℕ × Row) : p ∈ J.zip rs ↔ ∃ j, (J.get j, row j) = p := by
    have hh : (J.zip rs).length = J.length := by simp [hl]
    constructor
    · intro h
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h
      exact ⟨⟨i, by rwa [← hh]⟩, (List.getElem_zip (h := hi)).symm⟩
    · rintro ⟨j, rfl⟩
      have hi : j.val < (J.zip rs).length := by rw [hh]; exact j.isLt
      exact List.mem_iff_getElem.mpr ⟨_, hi, List.getElem_zip⟩
  have hp (j k : Fin J.length) : pairOK (row j) (row k) = true ↔
      (j ≠ k → compatible (d j) (d k) = true) := by
    have he : J.length - j.val = J.length - k.val ↔ j = k := by omega
    simp only [pairOK, Bool.or_eq_true, decide_eq_true_eq, (hr j).1, (hr k).1,
      (hr j).2, (hr k).2, he, imp_iff_not_or, not_not]
  have hlink : links rs = true := (links_iff _).mpr ⟨_, rfl⟩
  have hsum : (rs.headD stopRow).2.1 = ∑ j, finish (d j) := by
    rw [(record_head (List.ofFn d)).2, List.map_ofFn, List.sum_ofFn]; rfl
  change Accept J K rs ↔ _
  simp only [Accept, Valid, hl, hlink, hsum, hz, hm, true_and]
  constructor
  · rintro ⟨hn, hs, hj, hpair⟩
    refine ⟨hn, fun j => ?_, fun j k => (hp j k).mp
      (hpair _ ⟨j, rfl⟩ _ ⟨k, rfl⟩), hs⟩
    rw [← (hr j).2]
    exact hj _ ⟨j, rfl⟩
  · rintro ⟨hn, hj, hpair, hs⟩
    refine ⟨hn, hs, ?_, ?_⟩
    · rintro _ ⟨j, rfl⟩
      simpa only [(hr j).2] using hj j
    · rintro _ ⟨j, rfl⟩ _ ⟨k, rfl⟩
      exact (hp j k).mpr (hpair j k)

/-! ### On the input and certificate bit strings -/

private def readTimes (x : Bits) := (decodeNat (firstFrame x), decodeNat (afterFrame x))

private def readRow (x : Bits) : Row :=
  let y := afterFrame x
  let z := afterFrame y
  (decodeNat (firstFrame x), decodeNat (firstFrame y), readTimes (firstFrame z),
    readTimes (afterFrame z))

private theorem readRow_eq {x : Bits} {r : Row} (h : bitDecode x = some r) : readRow x = r := by
  obtain ⟨hi, hy⟩ := decode_pair_fields h
  obtain ⟨hs, hz⟩ := decode_pair_fields hy
  obtain ⟨hu, hv⟩ := decode_pair_fields hz
  obtain ⟨ha, hb⟩ := decode_pair_fields hu
  obtain ⟨hc, hd⟩ := decode_pair_fields hv
  exact Prod.ext (Option.some.inj hi) (Prod.ext (Option.some.inj hs)
    (Prod.ext (Prod.ext (Option.some.inj ha) (Option.some.inj hb))
      (Prod.ext (Option.some.inj hc) (Option.some.inj hd))))

private def rawJob (_ : Bits) (x y : Bits) : Bool :=
  frameCountEq (bitEncode 2) x && localOK (decodeNat (frameAt [] x))
    (decodeNat (frameAt [true] x)) (readRow y).2.2

private def rawStep (_ : Bits) (x y : Bits) := step (readRow x) (readRow y)
private def rawPair (x y : Bits) := pairOK (readRow x) (readRow y)

-- The second zip compares the witness with its tail followed by the stop row.
-- Requiring equal lengths here also rejects the empty schedule: zero rows versus one.
private def raw (x w : Bits) : Bool :=
  let jobs := firstFrame (afterFrame x)
  let K := afterFrame (afterFrame x)
  decide (decodeNat (firstFrame x) = 2) && all2 rawJob [] jobs w &&
    all2 rawStep [] w (afterFrame w ++ bitEncode [stopRow]) &&
    !decide (decodeNat K < (readRow (firstFrame w)).2.1) &&
    allF (fun ws r => allF rawPair r ws) w w

private def verify (p : Bits × Bits) : Bool :=
  (bitDecode (α := OpenShopSchedulingInstance) p.1).isSome &&
    (bitDecode (α := List Row) p.2).isSome && raw p.1 p.2

private theorem rawJob_eq {x y : Bits} {j : List ℕ} {r : Row}
    (hx : bitDecode x = some j) (hy : bitDecode y = some r) :
    rawJob [] x y = jobOK j r.2.2 := by
  have h₂ : decodeNat (bitEncode 2) = 2 := Option.some.inj (bitDecode_bitEncode (2 : ℕ))
  rw [rawJob, frameCountEq_decode hx, h₂, readRow_eq hy, jobOK]
  by_cases h : j.length = 2
  · have h₀ : decodeNat (frameAt [] x) = j.getD 0 0 := by
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact Option.some.inj (frameAt_decode hx (j := []) (show 0 < j.length by omega))
    have h₁ : decodeNat (frameAt [true] x) = j.getD 1 0 := by
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact Option.some.inj (frameAt_decode hx (j := [true]) (show 1 < j.length by omega))
    rw [h₀, h₁]
  · simp [h]

private theorem split_rows {w : Bits} {rs : List Row} (h : bitDecode w = some rs) :
    (w = [] ∧ rs = []) ∨ ∃ p t r ts, w = delimit p ++ t ∧ rs = r :: ts ∧
      bitDecode p = some r ∧ bitDecode t = some ts := by
  by_cases hw : w = []
  · subst w
    exact .inl ⟨rfl, (Option.some.inj h).symm⟩
  right
  cases hu : undelimit w with
  | none => rw [decode_list_none_of_undelimit_none hw hu] at h; contradiction
  | some z =>
    obtain ⟨p, t⟩ := z
    have he := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu
    rw [he, decode_list_delimit] at h
    cases hp : bitDecode (α := Row) p <;> cases ht : bitDecode (α := List Row) t <;>
      simp [hp, ht] at h
    exact ⟨p, t, _, _, he, h.symm, hp, ht⟩

private theorem append_stop {w : Bits} {rs : List Row} (h : bitDecode w = some rs) :
    bitDecode (w ++ bitEncode [stopRow]) = some (rs ++ [stopRow]) := by
  induction rs generalizing w with
  | nil =>
    rcases split_rows h with ⟨rfl, _⟩ | ⟨_, _, _, _, _, he, _⟩
    · exact bitDecode_bitEncode _
    · contradiction
  | cons r rs ih =>
    rcases split_rows h with ⟨_, he⟩ | ⟨p, t, a, as, rfl, he, hp, ht⟩
    · contradiction
    obtain ⟨rfl, rfl⟩ := List.cons.inj he
    rw [List.append_assoc, decode_list_delimit, hp, ih ht]
    rfl

private theorem raw_iff {x w : Bits} {m K : ℕ} {J : List (List ℕ)} {rs : List Row}
    (hx : bitDecode x = some (m, J, K)) (hw : bitDecode w = some rs) :
    raw x w = true ↔ m = 2 ∧ Accept J K rs := by
  obtain ⟨hm, hy⟩ := decode_pair_fields hx
  obtain ⟨hj, hk⟩ := decode_pair_fields hy
  have hm' : decodeNat (firstFrame x) = m := Option.some.inj hm
  have hk' : decodeNat (afterFrame (afterFrame x)) = K := Option.some.inj hk
  have ht : bitDecode (afterFrame w) = some rs.tail := by
    rcases split_rows hw with ⟨rfl, rfl⟩ | ⟨p, t, r, ts, rfl, rfl, _, ht⟩
    · rfl
    · simpa using ht
  have hpair : allF (fun ws r => allF rawPair r ws) w w =
      rs.all fun r => rs.all (pairOK r) := by
    apply allF_decode hw
    intro p r hp
    apply allF_decode hw
    intro q t hq
    rw [rawPair, readRow_eq hp, readRow_eq hq]
  have hstep := all2_decode (P := rawStep) (Q := step) (c := []) hw (append_stop ht)
    (fun _ _ _ _ hp hq => by rw [rawStep, readRow_eq hp, readRow_eq hq])
  have hjob := all2_decode (P := rawJob) (Q := fun j r => jobOK j r.2.2) (c := []) hj hw
    (fun _ _ _ _ => rawJob_eq)
  dsimp only [raw]
  rw [hm', hk', hjob, hstep, hpair]
  rcases split_rows hw with ⟨rfl, rfl⟩ | ⟨p, t, r, ts, rfl, rfl, hp, _⟩
  · simp [Accept]
  · rw [firstFrame_delimit, readRow_eq hp]
    simp only [Accept, links, List.tail_cons, List.headD_cons, List.length_cons,
      List.length_append, Nat.succ_pos, Bool.and_eq_true, List.all_eq_true,
      decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
    tauto

/-! ### Polynomial running time on arbitrary bit strings -/

open Cslib.Complexity.PolynomialEncoding.StreamScan (polyPair polyAppend unframeBits)

-- Select both terms of a two-item SUBSET-SUM instance. Normalisation matters because
-- natural-number fields in an arbitrary input need not be canonical.
private theorem polySumTest {u v z : Bits → Bits}
    (hu : IsPolyTime u) (hv : IsPolyTime v) (hz : IsPolyTime z) :
    IsPolyTime fun x => decide (decodeNat (u x) + decodeNat (v x) = decodeNat (z x)) := by
  have hn := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hi := polyPack (hz.comp hn) (polyPack (hu.comp hn) (polyPack (hv.comp hn) (polyConst [])))
  have h := (polyPair hi (polyConst [true, true])).comp Cslib.Complexity.Karp.isPolyTime_ssCheck
  convert h using 1
  funext x
  rw [Bool.eq_iff_iff]
  simp only [Function.comp_apply, Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
    List.append_nil]
  rw [show delimit (encodeNat (decodeNat (z x))) ++ (delimit (encodeNat (decodeNat (u x))) ++
      delimit (encodeNat (decodeNat (v x)))) = Cslib.Complexity.Karp.encodeSS
      [decodeNat (u x), decodeNat (v x)] (decodeNat (z x)) by simp [Cslib.Complexity.Karp.encodeSS],
    Cslib.Complexity.Karp.SSVerify.ssCheck_encode]
  simp [Cslib.Complexity.Karp.SSVerify.pick]

private theorem polyJob : IsPolyTime fun x => rawJob (firstFrame x) (firstFrame (afterFrame x))
    (afterFrame (afterFrame x)) := by
  have j := polyAfterFrame.comp polyFirstFrame
  have s := ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame
  have a := (s.comp polyFirstFrame).comp polyFirstFrame
  have b := (s.comp polyFirstFrame).comp polyAfterFrame
  have c := (s.comp polyAfterFrame).comp polyFirstFrame
  have d := (s.comp polyAfterFrame).comp polyAfterFrame
  have h := polyNotB (combine Bool.and
    (combine Bool.and (polyNatLt a b) (polyNatLt c b))
    (combine Bool.and (polyNatLt a d) (polyNatLt c d)))
  have t := combine Bool.and (polyFrameCountEq (polyConst (bitEncode 2)) j)
    (combine Bool.and (combine Bool.and (polySumTest a (polyFrameAt (polyConst []) j) b)
      (polySumTest c (polyFrameAt (polyConst [true]) j) d)) h)
  have hdisj (a b c d : ℕ) : (!decide (max a c < min b d)) =
      (!(decide (a < b) && decide (c < b) && (decide (a < d) && decide (c < d)))) := by
    apply congrArg Bool.not
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, lt_min_iff, max_lt_iff, Bool.and_eq_true]
  convert t using 1
  funext x
  exact congrArg (fun y => frameCountEq (bitEncode 2) (firstFrame (afterFrame x)) &&
      (_ && y)) (hdisj _ _ _ _)

private theorem polyStep : IsPolyTime fun x => rawStep (firstFrame x) (firstFrame (afterFrame x))
    (afterFrame (afterFrame x)) := by
  have r := polyAfterFrame.comp polyFirstFrame
  have t := polyAfterFrame.comp polyAfterFrame
  have s := (r.comp polyAfterFrame).comp polyAfterFrame
  have b := (s.comp polyFirstFrame).comp polyAfterFrame
  have d := (s.comp polyAfterFrame).comp polyAfterFrame
  have u := (t.comp polyAfterFrame).comp polyFirstFrame
  have v := (r.comp polyAfterFrame).comp polyFirstFrame
  have h := polyIteB (polyNatLt b d) (polySumTest d u v) (polySumTest b u v)
  have hcount := polySumTest (t.comp polyFirstFrame) (polyConst [true]) (r.comp polyFirstFrame)
  have hmax (b d u v : ℕ) : decide (max b d + u = v) =
      (if decide (b < d) then decide (d + u = v) else decide (b + u = v)) := by
    by_cases he : b < d
    · simp [he, max_eq_right he.le]
    · simp [he, max_eq_left (le_of_not_gt he)]
  convert combine Bool.and hcount h using 1
  funext x
  exact congrArg (Bool.and _) (hmax _ _ _ _)

private theorem polyOrdered {u v : Bits → Bits} (hu : IsPolyTime u) (hv : IsPolyTime v) :
    IsPolyTime fun x => ordered (readTimes (u x)) (readTimes (v x)) := by
  have a := hu.comp polyFirstFrame
  have b := hv.comp polyFirstFrame
  exact combine Bool.and (polyNotB (polyNatEq a b))
    (combine Bool.or (polyNotB (polyNatLt a b)) (polyNotB (polyNatLt b (hu.comp polyAfterFrame))))

private theorem polyRaw {x w : Bits → Bits} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun z => raw (x z) (w z) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have r := (f.comp a).comp a
  have t := (a.comp a).comp a
  have hp : IsPolyTime fun y => rawPair (firstFrame y) (afterFrame y) :=
    combine Bool.or (polyNatEq (f.comp f) (a.comp f)) (combine Bool.and
      (polyOrdered (r.comp f) (t.comp f)) (polyOrdered (r.comp a) (t.comp a)))
  have hpairs := polyAllF (P := fun ws y => allF rawPair y ws) (polyAllF hp a f) hw hw
  have hj := polyAll2 polyJob (polyConst []) ((hx.comp a).comp f) hw
  have hl := polyAll2 polyStep (polyConst []) hw
    (polyAppend (hw.comp a) (polyConst (bitEncode [stopRow])))
  have hb := polyNotB (polyNatLt ((hx.comp a).comp a) (((hw.comp f).comp a).comp f))
  have hm := polyNatEq (hx.comp f) (polyConst (bitEncode 2))
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and hm hj) hl) hb) hpairs

private theorem polyVerify : IsPolyTime verify := by
  have hbits : IsPolyTime unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hbits
  have hw := polyAfterFrame.comp hbits
  have n := polyDecodable_nat
  have p := polyDecodable_prod n n
  have i : PolyDecodable OpenShopSchedulingInstance :=
    polyDecodable_prod n (polyDecodable_prod (polyDecodable_list (polyDecodable_list n)) n)
  have rows : PolyDecodable (List Row) :=
    polyDecodable_list (polyDecodable_prod n (polyDecodable_prod n (polyDecodable_prod p p)))
  apply polyFromRaw (combine Bool.and (combine Bool.and (i _ hx) (rows _ hw)) (polyRaw hx hw))
  rintro ⟨x, w⟩
  rw [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-! ### A quadratic witness bound -/

-- Each field uses at most B bits. The nested products and outer list frame give
-- multiplicities 4, 4, 8, 4, 4, 2 for the six fields and thirteen delimiter bits per row.
private theorem record_bound (ss : List Slot) (B K : ℕ) (hn : ss.length ≤ B)
    (hk : K.size ≤ B) (hs : (ss.map finish).sum ≤ K)
    (ht : ∀ s ∈ ss, s.1.1 ≤ s.1.2 ∧ s.2.1 ≤ s.2.2) :
    (bitEncode (record ss)).length ≤ ss.length * (26 * B + 13) := by
  induction ss with
  | nil => exact Nat.zero_le _
  | cons s ss ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons] at hn hs
    have tail := ih (by omega) (by omega) fun t h => ht t (List.mem_cons_of_mem _ h)
    obtain ⟨ha, hc⟩ := ht s List.mem_cons_self
    have hcount : (ss.length + 1).size ≤ B :=
      (Nat.size_le.mpr Nat.lt_two_pow_self).trans hn
    have hsum := (Nat.size_le_size hs).trans hk
    have hb := (Nat.size_le_size ((le_max_left s.1.2 s.2.2).trans
      ((Nat.le_add_right (finish s) _).trans hs))).trans hk
    have hd := (Nat.size_le_size ((le_max_right s.1.2 s.2.2).trans
      ((Nat.le_add_right (finish s) _).trans hs))).trans hk
    have ha' := (Nat.size_le_size ha).trans hb
    have hc' := (Nat.size_le_size hc).trans hd
    change (delimit (delimit (bitEncode (ss.length + 1)) ++
      (delimit (bitEncode (finish s + (ss.map finish).sum)) ++
        (delimit (bitEncode s.1) ++ bitEncode s.2))) ++ bitEncode (record ss)).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
      BinaryNatEncoding.bitEncode_pair_nat_length, List.length_cons]
    rw [Nat.add_mul, one_mul]
    omega

private theorem witness_bound {x : Bits} {J : List (List ℕ)} {K : ℕ} {d : Fin J.length → Slot}
    (hx : bitDecode x = some ((2 : ℕ), J, K)) (h : Valid J K d) :
    (bitEncode (record (List.ofFn d))).length ≤ x.length * (26 * (x.length + 1) + 13) := by
  have hn := decoded_middle_list_length_le hx
  have hk : K.size ≤ x.length + 1 := by
    obtain ⟨a, b, rfl, _, hb⟩ := decoded_pair_parts hx
    obtain ⟨c, e, rfl, _, he⟩ := decoded_pair_parts hb
    have he' : decodeNat e = K := Option.some.inj he
    rw [← he', ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    apply (Cslib.Complexity.FramedCNF.length_normalizeNat_le _).trans
    simp only [List.length_append]
    omega
  have hd : (List.ofFn d).length ≤ x.length := by simpa using hn
  refine (record_bound _ _ K (hd.trans (Nat.le_succ _)) hk ?_ ?_).trans
    (Nat.mul_le_mul_right _ hd)
  · simpa only [List.map_ofFn, List.sum_ofFn, Function.comp_apply] using h.2.2.2
  · intro s hs
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hs
    obtain ⟨_, ha, hb, _⟩ := (job_spec _ _).mp (h.2.1 j)
    exact ⟨ha ▸ Nat.le_add_right _ _, hb ▸ Nat.le_add_right _ _⟩

/-- **TWO-PROCESSOR OPEN-SHOP MEAN FLOW TIME `O2||∑ C_i` belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem twoProcessorOpenShopMeanFlowTime_mem_NP :
    twoProcessorOpenShopMeanFlowTimeDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.X * (Polynomial.C 26 * (Polynomial.X + 1) + Polynomial.C 13),
    verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := OpenShopSchedulingInstance) x with
  | none => simp [twoProcessorOpenShopMeanFlowTimeDec, verify, hx]
  | some i =>
    obtain ⟨m, J, K⟩ := i
    simp only [twoProcessorOpenShopMeanFlowTimeDec, hx, decide_eq_true_eq]
    constructor
    · intro h
      have hm : m = 2 := h.1.1
      subst m
      obtain ⟨d, hd⟩ := (valid_iff J K).mpr h
      refine ⟨bitEncode (record (List.ofFn d)), ?_, ?_⟩
      · simpa using witness_bound hx hd
      · simp only [verify, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
        exact (raw_iff hx (bitDecode_bitEncode _)).mpr ⟨rfl, (accept_record J K d).mpr hd⟩
    · rintro ⟨w, _, hw⟩
      cases hr : bitDecode (α := List Row) w with
      | none => simp [verify, hr] at hw
      | some rs =>
        obtain ⟨rfl, h⟩ := (raw_iff hx hr).mp (Bool.and_eq_true_iff.mp hw).2
        obtain ⟨ss, rfl⟩ := (links_iff _).mp h.2.2.1
        have hl : ss.length = J.length := (length_record ss).symm.trans h.1.symm
        let d : Fin J.length → Slot := fun j => ss.get (j.cast hl.symm)
        have he : List.ofFn d = ss := by
          apply List.ext_getElem (by simpa using hl.symm)
          intro i hi hj
          rw [List.getElem_ofFn]
          rfl
        apply (valid_iff J K).mp
        exact ⟨d, (accept_record J K d).mp (by rwa [he])⟩

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorOpenShopMeanFlowTime
