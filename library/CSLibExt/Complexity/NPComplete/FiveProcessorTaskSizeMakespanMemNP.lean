/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FiveProcessorTaskSizeMakespanDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.Karp.SubsetSum
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.Tabulate
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Range
import Mathlib.Data.List.GetD

/-!
# Five-processor task scheduling with a makespan bound belongs to NP

A certificate gives one binary natural start time per task. The verifier checks
well-formedness, the completion deadline and the processor bound at the listed start times.
-/

namespace MetaMathlibExt.Complexity.NPComplete.FiveProcessorTaskSizeMakespan

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop FrameMap
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open RCPSP (RCPSPInstance RCPSPFeasible)

private abbrev Bits := List Bool
private abbrev pack (a b : Bits) := delimit a ++ b
private abbrev prec (x : Bits) := firstFrame (afterFrame x)
private abbrev capacity (x : Bits) := firstFrame (afterFrame (afterFrame x))
private abbrev deadline (x : Bits) := afterFrame (afterFrame (afterFrame x))

private def finish (job start : Bits) : Bits :=
  encodeNat (decodeNat start + decodeNat (firstFrame job))

private def jobOk (bound job start : Bits) : Bool :=
  decide (0 < decodeNat (firstFrame job)) && decide (0 < decodeNat (afterFrame job)) &&
    !decide (5 < decodeNat (afterFrame job)) &&
    !decide (decodeNat bound < decodeNat (finish job start))

-- The context contains the time under test, the jobs, and the start times.
private def demand (j c : Bits) : Bits :=
  let t := firstFrame c
  let job := frameAt j (firstFrame (afterFrame c))
  let start := frameAt j (afterFrame (afterFrame c))
  if !decide (decodeNat t < decodeNat start) && decide (decodeNat t < decodeNat (finish job start))
    then afterFrame job else []

-- The target field of the PARTITION-to-SUBSET-SUM map is the sum of its inputs.
private def load (c t : Bits) : Bits :=
  firstFrame (Partition.reduceToSubsetSum ((List.range (frameMarks (firstFrame c)).length).flatMap
    fun j => delimit (demand (encodeNat j) (pack t c))))

private def capacityAt (c t : Bits) : Bool := !decide (5 < decodeNat (load c t))

private def verify (q : Bits × Bits) : Bool :=
  let (x, w) := q
  (bitDecode (α := RCPSPInstance) x).isSome && (bitDecode (α := List ℕ) w).isSome &&
    !frameLt [] (prec x) && decide (decodeNat (capacity x) = 5) &&
    all2 jobOk (deadline x) (firstFrame x) w && allF capacityAt (pack (firstFrame x) w) w

/-! ### Polynomial time -/

private theorem polyFinish {j s : Bits → Bits} (hj : IsPolyTime j) (hs : IsPolyTime s) :
    IsPolyTime fun x => finish (j x) (s x) :=
  polyEncodeAdd hs (hj.comp polyFirstFrame)

private theorem polyJobOk : IsPolyTime fun x =>
    jobOk (firstFrame x) (firstFrame (afterFrame x)) (afterFrame (afterFrame x)) := by
  have j := polyAfterFrame.comp polyFirstFrame
  have s := polyAfterFrame.comp polyAfterFrame
  have d := j.comp polyAfterFrame
  exact combine Bool.and (combine Bool.and
    (combine Bool.and (polyNatLt (polyConst []) (j.comp polyFirstFrame))
      (polyNatLt (polyConst []) d)) (polyNotB (polyNatLt (polyConst (encodeNat 5)) d)))
    (polyNotB (polyNatLt polyFirstFrame (polyFinish j s)))

private theorem polyDemand {j c : Bits → Bits} (hj : IsPolyTime j) (hc : IsPolyTime c) :
    IsPolyTime fun x => demand (j x) (c x) := by
  have t := hc.comp polyFirstFrame
  have a := hc.comp polyAfterFrame
  have job := polyFrameAt hj (a.comp polyFirstFrame)
  have start := polyFrameAt hj (a.comp polyAfterFrame)
  exact polyIte
    (combine Bool.and (polyNotB (polyNatLt t start)) (polyNatLt t (polyFinish job start)))
    (job.comp polyAfterFrame) (polyConst [])

private theorem polyLoad {c t : Bits → Bits} (hc : IsPolyTime c) (ht : IsPolyTime t) :
    IsPolyTime fun x => load (c x) (t x) := by
  have marks : IsPolyTime frameMarks := StreamScan.polyScan _ _ _
  have first (p : Bits) : firstFrame (delimit p) = p := by
    simpa only [List.append_nil] using firstFrame_delimit p []
  have index : IsPolyTime fun x : Bits => encodeNat (firstFrame x).length := by
    simpa only [Function.comp_def, first] using
      ((polyFirstFrame.comp CardinalitySubsetSum.polyFramedLength).comp polyFirstFrame)
  have body := (polyDemand index polyAfterFrame).comp StreamScan.polyDelimit
  have h := polyTabulate ((hc.comp polyFirstFrame).comp marks) (polyPack ht hc)
    (f := fun i ctx => delimit (demand (encodeNat i.length) ctx)) body
  simpa only [Function.comp_def, List.length_replicate, load, pack] using
    (h.comp Partition.MembershipMachine.isPolyTime_reduceToSubsetSum).comp polyFirstFrame

private theorem polyVerify : IsPolyTime verify := by
  have raw : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have x := polyFirstFrame.comp raw
  have w := polyAfterFrame.comp raw
  have a := x.comp polyAfterFrame
  have b := a.comp polyAfterFrame
  have j := x.comp polyFirstFrame
  have job := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have jobs := polyDecodable_list job
  have inst : PolyDecodable RCPSPInstance := polyDecodable_prod jobs
    (polyDecodable_prod jobs (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have readable := combine Bool.and (inst _ x) (polyDecodable_list polyDecodable_nat _ w)
  have noPrec := polyNotB (polyFrameLt (polyConst []) (a.comp polyFirstFrame))
  have five := polyNatEq (b.comp polyFirstFrame) (polyConst (encodeNat 5))
  have jobChecks := polyAll2 polyJobOk (b.comp polyAfterFrame) j w
  have loads := polyAllF (P := capacityAt) (polyNotB (polyNatLt (polyConst (encodeNat 5))
    (polyLoad polyFirstFrame polyAfterFrame))) (polyPack j w) w
  apply polyFromRaw
    (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and readable noPrec)
      five) jobChecks) loads)
  rintro ⟨x, w⟩
  have enc : bitEncode (x, w) = pack (bitEncode x) (bitEncode w) := rfl
  simp only [enc, Function.comp_apply, verify, pack, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, decode_encodeNat]

/-! ### Correctness -/

private abbrev duration (i : RCPSPInstance) (j : ℕ) := (i.1.getD j (0, 0)).1
private abbrev size (i : RCPSPInstance) (j : ℕ) := (i.1.getD j (0, 0)).2
private abbrev startsAt (s : List ℕ) (j : ℕ) := s.getD j 0
private abbrev activeAt (i : RCPSPInstance) (s : List ℕ) (t j : ℕ) : Prop :=
  startsAt s j ≤ t ∧ t < startsAt s j + duration i j
private abbrev running (i : RCPSPInstance) (s : List ℕ) (t : ℕ) : Finset ℕ :=
  (Finset.range i.1.length).filter (activeAt i s t)
private abbrev finishesBy (i : RCPSPInstance) (s : List ℕ) : Prop :=
  ∀ j < i.1.length, startsAt s j + duration i j ≤ i.2.2.2
private abbrev validJob (p : ℕ × ℕ) : Prop := 0 < p.1 ∧ 1 ≤ p.2 ∧ p.2 ≤ 5

private theorem natVal {b : Bits} {n : ℕ} (h : bitDecode b = some n) : decodeNat b = n :=
  Option.some.inj h

private theorem jobs_iff {x w : Bits} {i : RCPSPInstance} {s : List ℕ}
    (hj : bitDecode (firstFrame x) = some i.1) (hd : decodeNat (deadline x) = i.2.2.2)
    (hs : bitDecode w = some s) :
    all2 jobOk (deadline x) (firstFrame x) w = true ↔ s.length = i.1.length ∧
      (∀ p ∈ i.1, validJob p) ∧ finishesBy i s := by
  rw [all2_decode (Q := fun p a => decide (validJob p ∧ a + p.1 ≤ i.2.2.2)) hj hs (by
    intro j b p a hp ha
    obtain ⟨hp₁, hp₂⟩ := decode_pair_fields hp
    rw [Bool.eq_iff_iff]
    simp only [jobOk, finish, decode_encodeNat, natVal hp₁, natVal hp₂, natVal ha, hd,
      Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
    omega)]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨hlen, h⟩
    have job (k : ℕ) (hk : k < i.1.length) :
        validJob (i.1.getD k (0, 0)) ∧ startsAt s k + duration i k ≤ i.2.2.2 := by
      have hks : k < s.length := hlen ▸ hk
      have hz : k < (i.1.zip s).length := by simp [List.length_zip, hk, hks]
      simpa only [List.getElem_zip, startsAt, duration, List.getD_eq_getElem _ _ hk,
        List.getD_eq_getElem _ _ hks] using h _ (List.getElem_mem hz)
    refine ⟨hlen.symm, ?_, fun k hk => (job k hk).2⟩
    intro p hp
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
    simpa only [List.getD_eq_getElem _ _ hk] using (job k hk).1
  · rintro ⟨hlen, hvalid, hdone⟩
    refine ⟨hlen.symm, fun p hp => ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
    have hj : k < i.1.length := by simpa [List.length_zip, hlen] using hk
    have hs' : k < s.length := hlen.symm ▸ hj
    simpa only [List.getElem_zip, startsAt, duration, List.getD_eq_getElem _ _ hj,
      List.getD_eq_getElem _ _ hs'] using And.intro (hvalid _ (List.getElem_mem hj)) (hdone k hj)

private theorem frameMarks_length {α : Type} [BitstringEncoding α] {x : Bits} {a : List α}
    (h : bitDecode x = some a) : (frameMarks x).length = a.length := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some a at h
  obtain ⟨bs, hb, ha⟩ := Option.bind_eq_some_iff.mp h
  rw [blocks_decode_sound hb, frameMarks_frames, List.length_replicate,
    length_eq_of_mapM_eq_some _ ha]

private theorem demand_value {x w t : Bits} {i : RCPSPInstance} {s : List ℕ}
    (hj : bitDecode x = some i.1) (hs : bitDecode w = some s) (hlen : s.length = i.1.length)
    {j : ℕ} (hk : j < i.1.length) :
    decodeNat (demand (encodeNat j) (pack t (pack x w))) =
      if activeAt i s (decodeNat t) j then size i j else 0 := by
  have hks : j < s.length := hlen.symm ▸ hk
  have job := frameAt_decode hj (j := encodeNat j) (by simpa using hk)
  have hs' := frameAt_decode hs (j := encodeNat j) (by simpa using hks)
  obtain ⟨hp, hr⟩ := decode_pair_fields job
  have hp' : decodeNat (firstFrame (frameAt (encodeNat j) x)) = duration i j := by
    simpa only [decode_encodeNat, duration, List.get_eq_getElem, List.getD_eq_getElem _ _ hk]
      using natVal hp
  have hr' : decodeNat (afterFrame (frameAt (encodeNat j) x)) = size i j := by
    simpa only [decode_encodeNat, size, List.get_eq_getElem, List.getD_eq_getElem _ _ hk]
      using natVal hr
  have hb : decodeNat (frameAt (encodeNat j) w) = startsAt s j := by
    simpa only [decode_encodeNat, startsAt, List.getD_eq_getElem _ _ hks] using natVal hs'
  simp only [demand, pack, firstFrame_delimit, afterFrame_delimit, finish, decode_encodeNat,
    hp', hb, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
    not_lt, activeAt]
  split <;> simp only [hr', show decodeNat [] = 0 from rfl]

private theorem load_value {x w t : Bits} {i : RCPSPInstance} {s : List ℕ}
    (hj : bitDecode x = some i.1) (hs : bitDecode w = some s) (hlen : s.length = i.1.length) :
    decodeNat (load (pack x w) t) = ∑ j ∈ running i s (decodeNat t), size i j := by
  rw [load, pack, firstFrame_delimit, frameMarks_length hj]
  let r := List.range i.1.length
  let b (j : ℕ) := demand (encodeNat j) (pack t (pack x w))
  change decodeNat (firstFrame (Partition.reduceToSubsetSum (r.flatMap fun j => delimit (b j)))) = _
  have h : bitDecode (α := List ℕ) (r.flatMap fun j => delimit (b j)) =
      some (r.map fun j => decodeNat (b j)) := by
    have he : (r.flatMap fun j => delimit (b j)) = ((r.map b).map delimit).flatten := by
      simp only [List.flatMap_def, List.map_map, Function.comp_def]
    rw [he, decode_list_nat, undelimitBlocks_flatten_delimit]
    simp [List.map_map, Function.comp_def]
  simp only [Partition.reduceToSubsetSum, h, Cslib.Complexity.Karp.encodeSS, firstFrame_delimit,
    decode_encodeNat]
  have hr : r.toFinset = Finset.range i.1.length := by ext j; simp [r]
  rw [List.map_congr_left (g := fun j => if activeAt i s (decodeNat t) j then size i j else 0)
    (fun j hj' => demand_value hj hs hlen (List.mem_range.mp hj')),
    ← List.sum_toFinset _ (List.nodup_range (n := i.1.length)), hr, Finset.sum_filter]

private theorem capacity_iff {i : RCPSPInstance} {s : List ℕ}
    (hlen : s.length = i.1.length) (hvalid : ∀ p ∈ i.1, validJob p) (hdone : finishesBy i s) :
    (∀ t ∈ s, (∑ j ∈ running i s t, size i j) ≤ 5) ↔
      ∀ t < i.2.2.2, ¬ ∃ a : List ℕ, a.Nodup ∧
        (∀ j ∈ a, j < i.1.length ∧ activeAt i s t j) ∧ 5 < (a.map (size i)).sum := by
  constructor
  · rintro h t _ ⟨a, hnd, ha, hov⟩
    have hne : a.toFinset.Nonempty := by
      cases a with
      | nil => simp at hov
      | cons j a => exact ⟨j, by simp⟩
    obtain ⟨k, hk, hmax⟩ := a.toFinset.exists_max_image (startsAt s) hne
    have ⟨hk', hkt, _⟩ := ha k (List.mem_toFinset.mp hk)
    have hks : k < s.length := hlen.symm ▸ hk'
    have hmem : startsAt s k ∈ s := by
      simpa only [startsAt, List.getD_eq_getElem _ _ hks] using List.getElem_mem hks
    have hsub : a.toFinset ⊆ running i s (startsAt s k) := by
      intro j hj
      have ⟨hj', _, hjt⟩ := ha j (List.mem_toFinset.mp hj)
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj', hmax j hj, hkt.trans_lt hjt⟩
    rw [← List.sum_toFinset _ hnd] at hov
    exact (not_lt_of_ge ((Finset.sum_le_sum_of_subset hsub).trans (h _ hmem))) hov
  · intro h t ht
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ht
    have hk' : k < i.1.length := hlen ▸ hk
    have hp := (hvalid _ (List.getElem_mem hk')).1
    have he := hdone k hk'
    simp only [startsAt, duration, List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hk'] at he
    have hlt : s[k] < i.2.2.2 := by omega
    by_contra! hov
    let a := (running i s s[k]).toList
    apply h _ hlt
    refine ⟨a, Finset.nodup_toList _, fun j hj => ?_, ?_⟩
    · simpa only [a, Finset.mem_toList, Finset.mem_filter, Finset.mem_range] using hj
    · simpa only [← List.sum_toFinset _ (Finset.nodup_toList (running i s s[k])), a,
        Finset.toList_toFinset] using hov

private theorem verify_iff {x w : Bits} {i : RCPSPInstance} {s : List ℕ}
    (hx : bitDecode x = some i) (hs : bitDecode w = some s) :
    verify (x, w) = true ↔ WellFormed i ∧ s.length = i.1.length ∧ finishesBy i s ∧
      ∀ t < i.2.2.2, ¬ ∃ a : List ℕ, a.Nodup ∧
        (∀ j ∈ a, j < i.1.length ∧ activeAt i s t j) ∧ i.2.2.1 < (a.map (size i)).sum := by
  obtain ⟨hj, htail⟩ := decode_pair_fields hx
  obtain ⟨hp, htail'⟩ := decode_pair_fields htail
  obtain ⟨hc, hd⟩ := decode_pair_fields htail'
  have hprec : (!frameLt [] (prec x)) = true ↔ i.2.1 = [] := by
    rw [frameLt_decode hp]
    simp [show decodeNat [] = 0 from rfl]
  have hloads (hlen : s.length = i.1.length) :
      allF capacityAt (pack (firstFrame x) w) w = true ↔
        ∀ t ∈ s, (∑ j ∈ running i s t, size i j) ≤ 5 := by
    rw [allF_decode (Q := fun t => decide ((∑ j ∈ running i s t, size i j) ≤ 5)) hs (by
      intro b t hb
      rw [Bool.eq_iff_iff]
      simp only [capacityAt, load_value hj hs hlen, natVal hb, Bool.not_eq_true',
        decide_eq_false_iff_not, decide_eq_true_eq, not_lt])]
    simp
  simp only [verify, hx, hs, Option.isSome_some, Bool.true_and, Bool.and_eq_true,
    decide_eq_true_eq, natVal hc, hprec, jobs_iff hj (natVal hd) hs]
  constructor
  · rintro ⟨⟨⟨hp', hc'⟩, hlen, hvalid, hdone⟩, hcap⟩
    refine ⟨⟨by simp [RCPSP.WellFormed, hp'], hp', hc', hvalid⟩, hlen, hdone, ?_⟩
    rw [hc']
    exact (capacity_iff hlen hvalid hdone).mp ((hloads hlen).mp hcap)
  · rintro ⟨⟨-, hp', hc', hvalid⟩, hlen, hdone, hcap⟩
    refine ⟨⟨⟨hp', hc'⟩, hlen, hvalid, hdone⟩, (hloads hlen).mpr ?_⟩
    rw [hc'] at hcap
    exact (capacity_iff hlen hvalid hdone).mpr hcap

private theorem short {x : Bits} {i : RCPSPInstance} {s : List ℕ}
    (hx : bitDecode x = some i) (hlen : s.length = i.1.length) (hdone : finishesBy i s) :
    (bitEncode s).length ≤ 3 * (x.length + 1) ^ 2 := by
  have hn := decoded_fst_list_length_le hx
  obtain ⟨-, ht⟩ := decode_pair_fields hx
  obtain ⟨-, ht'⟩ := decode_pair_fields ht
  obtain ⟨-, hd⟩ := decode_pair_fields ht'
  have hD := Cslib.Complexity.FramedCNF.length_normalizeNat_le (deadline x)
  rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, natVal hd,
    BinaryNatEncoding.length_encodeNat] at hD
  have hlenD : (deadline x).length ≤ x.length :=
    (length_afterFrame_le _).trans ((length_afterFrame_le _).trans (length_afterFrame_le _))
  have hs : ∀ a ∈ s, a.size ≤ x.length + 1 := by
    intro a ha
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
    have hend := hdone j (hlen ▸ hj)
    simp only [startsAt, List.getD_eq_getElem _ _ hj] at hend
    have htime : s[j] ≤ i.2.2.2 := by omega
    exact (Nat.size_le_size htime).trans (hD.trans (Nat.succ_le_succ hlenD))
  calc
    (bitEncode s).length ≤ s.length * (2 * (x.length + 1) + 1) := list_nat_encode_length_le _ _ hs
    _ ≤ (x.length + 1) * (3 * (x.length + 1)) :=
      Nat.mul_le_mul (by omega) (by omega)
    _ = 3 * (x.length + 1) ^ 2 := by
      simp only [pow_two, Nat.mul_assoc, Nat.mul_comm]

/-- **FIVE-PROCESSOR TASKS, MAKESPAN `P5|size_i|C_max` belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem fiveProcessorTaskSizeMakespan_mem_NP :
    fiveProcessorTaskSizeMakespanDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 3 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := RCPSPInstance) x with
  | none => simp [fiveProcessorTaskSizeMakespanDec, verify, hx]
  | some i =>
    simp only [fiveProcessorTaskSizeMakespanDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, s, hlen, hdone, -, hcap⟩
      exact ⟨bitEncode s, by simpa using short hx hlen hdone,
        (verify_iff hx (bitDecode_bitEncode s)).mpr ⟨hw, hlen, hdone, hcap⟩⟩
    · rintro ⟨w, -, hv⟩
      cases hs : bitDecode (α := List ℕ) w with
      | none => simp [verify, hs] at hv
      | some s =>
        obtain ⟨hw, hlen, hdone, hcap⟩ := (verify_iff hx hs).mp hv
        exact ⟨hw, s, hlen, hdone, by simp [hw.2.1], hcap⟩

end MetaMathlibExt.Complexity.NPComplete.FiveProcessorTaskSizeMakespan
