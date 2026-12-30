/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnboundedParallelBatchingWeightedLateJobsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.SerialBatchingTotalTardinessMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.BoolClosure
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max

/-!
# UNBOUNDED PARALLEL-BATCHING WEIGHTED NUMBER OF LATE JOBS belongs to NP

The certificate records each job's processing time, due date, weight, batch start, and a
bound on its batch length, together with a list of charged weights. Jobs with equal batch
starts share a batch. The instance and certificate use canonical binary natural-number codecs.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnboundedParallelBatchingWeightedLateJobs

open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open SerialBatchingTotalTardiness (asTable table_iff total total_eq polyTotal all2_iff
  table_length binary_bound)
open BoundedParallelBatchingReleaseCompletion (batchLength IsBatchSequence completion)
open UnboundedParallelBatchingReleaseWeightedTardiness
  (UnboundedParallelBatchingReleaseWeightedTardinessInstance Job proc release dueDate weight)
open UnboundedParallelBatchingReleaseWeightedLateJobs
  (UnboundedParallelBatchingReleaseWeightedLateJobsFeasible)
open UnboundedParallelBatchingWeightedTardiness (WellFormed)

private abbrev Inst := UnboundedParallelBatchingReleaseWeightedTardinessInstance
private abbrev JobData := ℕ × ℕ × ℕ × ℕ
private abbrev Row := (ℕ × ℕ × ℕ) × ℕ × ℕ
private abbrev Certificate := List Row × List ℕ

private def finish (r : Row) : ℕ := r.2.1 + r.2.2

private def Matches (a : JobData) (r : Row) : Prop :=
  (a.1, a.2.2) = r.1 ∧ (0 < a.1 ∧ a.2.1 = 0)

private def Compatible (r q : Row) : Prop :=
  (r.2.1 = q.2.1 → q.1.1 ≤ r.2.2) ∧ (r.2.1 < q.2.1 → finish r ≤ q.2.1)

private def charge (r : Row) : ℕ := if r.1.2.1 < finish r then r.1.2.2 else 0

private def Fits (rows : List Row) (r : Row) (t : ℕ) : Prop :=
  (∀ q ∈ rows, Compatible r q) ∧ t = charge r

private def Valid (i : Inst) (w : Certificate) : Prop :=
  List.Forall₂ Matches i.1 w.1 ∧ List.Forall₂ (Fits w.1) w.1 w.2 ∧ w.2.sum ≤ i.2

private theorem sound {i : Inst} {w : Certificate} (h : Valid i w) :
    WellFormed i ∧ UnboundedParallelBatchingReleaseWeightedLateJobsFeasible i := by
  obtain ⟨rows, ts⟩ := w
  obtain ⟨hm, hf, ht⟩ := h
  obtain ⟨r, rfl⟩ := asTable (n := i.1.length) (xs := rows) hm.length_eq.symm
  obtain ⟨t, rfl⟩ := asTable (n := i.1.length) (xs := ts)
    (hf.length_eq.symm.trans List.length_ofFn)
  have jobs : ∀ j, Matches (i.1.get j) (r j) := table_iff.mp (by
    simpa only [List.ofFn_get] using hm)
  have fits := table_iff.mp hf
  let b (j : Job i) := (r j).2.1
  have compat (j k) : Compatible (r j) (r k) := (fits j).1 _ (List.mem_ofFn.mpr ⟨k, rfl⟩)
  have hlen (j) : batchLength (proc i) b (b j) ≤ (r j).2.2 := by
    apply Finset.sup_le_iff.mpr
    intro k hk
    have hk' : b k = b j := (Finset.mem_filter.mp hk).2
    have hp : proc i k = (r k).1.1 := congrArg Prod.fst (jobs k).1
    rw [hp]
    exact (compat j k).1 hk'.symm
  have hc (j) : completion (proc i) b id j ≤ finish (r j) := Nat.add_le_add_left (hlen j) _
  have hw (a) (ha : a ∈ i.1) : 0 < a.1 ∧ a.2.1 = 0 := by
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ha
    exact (jobs j).2
  refine ⟨⟨fun a ha => (hw a ha).1, fun a ha => (hw a ha).2⟩,
    b, id, fun j k hjk => (hc j).trans ((compat j k).2 hjk), ?_, ?_⟩
  · intro j
    rw [release, (jobs j).2.2]
    exact Nat.zero_le _
  · change (List.ofFn t).sum ≤ i.2 at ht
    rw [List.sum_ofFn] at ht
    rw [Finset.sum_filter]
    refine (Finset.sum_le_sum fun j _ => ?_).trans ht
    rw [(fits j).2, charge]
    have hdw := congrArg Prod.snd (jobs j).1
    change (i.1.get j).2.2 = (r j).1.2 at hdw
    unfold dueDate weight
    rw [hdw]
    split
    · rename_i hj
      simp [hj.trans_le (hc j)]
    · exact Nat.zero_le _

private theorem proc_le_batch (i : Inst) (b : Job i → ℕ) (j : Job i) :
    proc i j ≤ batchLength (proc i) b (b j) :=
  Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩)

private abbrev earlier {i : Inst} (b : Job i → ℕ) (k : ℕ) :=
  (Finset.univ.image b).filter (· < k)

private def packedStart (i : Inst) (b : Job i → ℕ) (k : ℕ) : ℕ :=
  ∑ l ∈ earlier b k, batchLength (proc i) b l

private theorem packed_gap {i : Inst} {b : Job i → ℕ} {j k : Job i} (h : b j < b k) :
    completion (proc i) b (packedStart i b) j ≤ packedStart i b (b k) := by
  have hn : b j ∉ earlier b (b j) := by simp [earlier]
  have hi : insert (b j) (earlier b (b j)) ⊆ earlier b (b k) := by
    intro l hl
    rcases Finset.mem_insert.mp hl with rfl | hl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem b (Finset.mem_univ j), h⟩
    · obtain ⟨hmem, hlt⟩ := Finset.mem_filter.mp hl
      exact Finset.mem_filter.mpr ⟨hmem, hlt.trans h⟩
  rw [completion, packedStart, Nat.add_comm, ← Finset.sum_insert hn]
  exact Finset.sum_le_sum_of_subset hi

private theorem packed_le {i : Inst} {b : Job i → ℕ} {S : ℕ → ℕ}
    (hs : IsBatchSequence (proc i) b S) (j : Job i) : packedStart i b (b j) ≤ S (b j) := by
  suffices ∀ s : Finset ℕ, s ⊆ earlier b (b j) → ∑ l ∈ s, batchLength (proc i) b l ≤ S (b j) from
    this _ (Finset.Subset.refl _)
  intro s
  induction s using Finset.induction_on_max generalizing j with
  | empty => simp
  | insert a s ha ih =>
    intro hsub
    obtain ⟨ha', hak⟩ := Finset.mem_filter.mp (hsub (Finset.mem_insert_self a s))
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp ha'
    have hsub' : s ⊆ earlier b (b k) := fun l hl =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hsub (Finset.mem_insert_of_mem hl))).1,
        ha l hl⟩
    rw [Finset.sum_insert (fun hl => (lt_irrefl _ (ha _ hl))), Nat.add_comm]
    exact (Nat.add_le_add_right (ih k hsub') _).trans (hs k j hak)

private def row (i : Inst) (b : Job i → ℕ) (j : Job i) : Row :=
  ((proc i j, dueDate i j, weight i j), packedStart i b (b j), batchLength (proc i) b (b j))

private def certificate (i : Inst) (b : Job i → ℕ) : Certificate :=
  (List.ofFn (row i b), List.ofFn (charge ∘ row i b))

private theorem complete {i : Inst} {b : Job i → ℕ} {S : ℕ → ℕ}
    (hw : WellFormed i) (hs : IsBatchSequence (proc i) b S)
    (ht : ∑ j ∈ Finset.univ.filter (fun j => dueDate i j < completion (proc i) b S j),
      weight i j ≤ i.2) : Valid i (certificate i b) := by
  have strict (j k) (hjk : b j < b k) : (row i b j).2.1 < (row i b k).2.1 := by
    have hp := (hw.1 _ (List.get_mem _ j)).trans_le (proc_le_batch i b j)
    exact (Nat.lt_add_of_pos_right hp).trans_le (packed_gap hjk)
  simp only [Valid, certificate]
  refine ⟨?_, table_iff.mpr ?_, ?_⟩
  · simpa only [List.ofFn_get] using (table_iff (f := i.1.get) (g := row i b)
      (P := Matches)).mpr fun j => ⟨rfl, hw.1 _ (List.get_mem _ j), hw.2 _ (List.get_mem _ j)⟩
  · refine fun j => ⟨?_, rfl⟩
    simp only [List.mem_ofFn, forall_exists_index]
    rintro _ k rfl
    rcases lt_trichotomy (b j) (b k) with h | h | h
    · exact ⟨fun he => ((strict j k h).ne he).elim, fun _ => packed_gap h⟩
    · exact ⟨fun _ => by simpa only [row, h] using proc_le_batch i b k,
        fun he => (Nat.lt_irrefl _ (by simpa only [row, h] using he)).elim⟩
    · exact ⟨fun he => ((strict k j h).ne he.symm).elim,
        fun he => ((strict k j h).not_gt he).elim⟩
  · simp only [List.sum_ofFn, Function.comp_apply, charge]
    change ∑ j, (if dueDate i j < completion (proc i) b (packedStart i b) j then
      weight i j else 0) ≤ _
    rw [← Finset.sum_filter]
    refine (Finset.sum_le_sum_of_subset ?_).trans ht
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ j,
      (Finset.mem_filter.mp hj).2.trans_le (Nat.add_le_add_right (packed_le hs j) _)⟩

/-! ### Bit-string verifier -/

private abbrev Bits := List Bool

private def rawData (r : Bits) : Bits := firstFrame r
private def rawStart (r : Bits) : Bits := firstFrame (afterFrame r)
private def rawLength (r : Bits) : Bits := afterFrame (afterFrame r)
private def rawDue (a : Bits) : Bits := firstFrame (afterFrame a)
private def rawWeight (a : Bits) : Bits := afterFrame (afterFrame a)

private def rawFinish (r : Bits) : Bits :=
  encodeNat (decodeNat (rawStart r) + decodeNat (rawLength r))

private def sameJob (_ : Bits) (a r : Bits) : Bool :=
  let d := rawData r
  let tail := afterFrame a
  let p := decodeNat (firstFrame a)
  (decide (p = decodeNat (firstFrame d)) &&
    decide (decodeNat (rawDue tail) = decodeNat (rawDue d))) &&
  (decide (decodeNat (rawWeight tail) = decodeNat (rawWeight d)) &&
    (decide (0 < p) && decide (decodeNat (firstFrame tail) = 0)))

-- The context contains the current row's start, length bound and finish.
private def compareRow (c q : Bits) : Bool :=
  let s := decodeNat (firstFrame c)
  let u := decodeNat (rawStart q)
  let l := decodeNat (firstFrame (afterFrame c))
  let z := decodeNat (afterFrame (afterFrame c))
  (!decide (s = u) || !decide (l < decodeNat (firstFrame (rawData q)))) &&
    (!decide (s < u) || !decide (u < z))

private def checkRow (rows r t : Bits) : Bool :=
  let z := rawFinish r
  let d := rawData r
  allF compareRow (delimit (rawStart r) ++ (delimit (rawLength r) ++ z)) rows &&
    decide (decodeNat t = decodeNat (if decide (decodeNat (rawDue d) < decodeNat z) then
      rawWeight d else []))

private def check (x w : Bits) : Bool :=
  all2 sameJob [] (firstFrame x) (firstFrame w) &&
    all2 checkRow (firstFrame w) (firstFrame w) (afterFrame w) &&
    !decide (decodeNat (afterFrame x) < decodeNat (total (afterFrame w)))

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := Inst) q.1).isSome &&
  (bitDecode (α := Certificate) q.2).isSome && check q.1 q.2

private theorem data_fields {p : Bits} {a : ℕ × ℕ × ℕ} (hp : bitDecode p = some a) :
    decodeNat (firstFrame p) = a.1 ∧ decodeNat (rawDue p) = a.2.1 ∧
      decodeNat (rawWeight p) = a.2.2 := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields hp
  obtain ⟨h₃, h₄⟩ := decode_pair_fields h₂
  exact ⟨Option.some.inj h₁, Option.some.inj h₃, Option.some.inj h₄⟩

private theorem row_fields {b : Bits} {r : Row} (hb : bitDecode b = some r) :
    bitDecode (rawData b) = some r.1 ∧ decodeNat (rawStart b) = r.2.1 ∧
      decodeNat (rawLength b) = r.2.2 := by
  obtain ⟨hd, hr⟩ := decode_pair_fields hb
  obtain ⟨hs, hl⟩ := decode_pair_fields hr
  exact ⟨hd, Option.some.inj hs, Option.some.inj hl⟩

private theorem sameJob_iff {a b : Bits} {u : JobData} {r : Row}
    (ha : bitDecode a = some u) (hb : bitDecode b = some r) :
    sameJob [] a b = true ↔ Matches u r := by
  obtain ⟨hp, ht⟩ := decode_pair_fields ha
  obtain ⟨h₁, h₂⟩ := decode_pair_fields ht
  obtain ⟨h₃, h₄⟩ := decode_pair_fields h₂
  obtain ⟨hrp, hrd, hrw⟩ := data_fields (row_fields hb).1
  simp only [sameJob, rawDue, rawWeight, Bool.and_eq_true, decide_eq_true_eq,
    Option.some.inj hp, Option.some.inj h₁, Option.some.inj h₃, Option.some.inj h₄,
    hrp]
  simp [rawDue, rawWeight] at hrd hrw
  simp [Matches, hrd, hrw, Prod.ext_iff, and_assoc]

private theorem compareRow_iff {s l z q : Bits} {r u : Row}
    (hs : decodeNat s = r.2.1) (hl : decodeNat l = r.2.2) (hz : decodeNat z = finish r)
    (hq : bitDecode q = some u) :
    compareRow (delimit s ++ (delimit l ++ z)) q = true ↔ Compatible r u := by
  obtain ⟨hdata, hstart, _⟩ := row_fields hq
  simp [compareRow, Compatible, hs, hl, hz, hstart, (data_fields hdata).1,
    imp_iff_not_or, not_lt]

private theorem checkRow_iff {rows r t : Bits} {rs : List Row} {u : Row} {n : ℕ}
    (hrows : bitDecode rows = some rs) (hr : bitDecode r = some u) (ht : bitDecode t = some n) :
    checkRow rows r t = true ↔ Fits rs u n := by
  classical
  obtain ⟨hjob, hs, hl⟩ := row_fields hr
  obtain ⟨_, hd, hw⟩ := data_fields hjob
  have hz : decodeNat (rawFinish r) = finish u := by
    rw [rawFinish, decode_encodeNat, hs, hl, finish]
  simp only [checkRow, Fits, charge, Bool.and_eq_true]
  rw [allF_decode (Q := fun q => decide (Compatible u q)) hrows (fun _ _ hq => by
    apply Bool.eq_iff_iff.mpr
    rw [compareRow_iff hs hl hz hq, decide_eq_true_eq])]
  simp only [List.all_eq_true, decide_eq_true_eq, hd, hz, Option.some.inj ht]
  by_cases h : u.1.2.1 < finish u <;> simp [h, hw, show decodeNat [] = 0 from rfl]

private theorem check_iff {x w : Bits} {i : Inst} {v : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some v) : check x w = true ↔ Valid i v := by
  obtain ⟨hj, hk⟩ := decode_pair_fields hx
  obtain ⟨hr, ht⟩ := decode_pair_fields hw
  simp only [check, Bool.and_eq_true, Valid]
  rw [all2_iff (Q := Matches) hj hr (fun _ _ _ _ ha hb => sameJob_iff ha hb),
    all2_iff (Q := Fits v.1) hr ht (fun _ _ _ _ ha hb => checkRow_iff hr ha hb),
    total_eq ht, Option.some.inj hk]
  simp [and_assoc]

/-! ### Polynomial running time -/

private theorem polyRawStart : IsPolyTime rawStart := polyAfterFrame.comp polyFirstFrame
private theorem polyRawLength : IsPolyTime rawLength := polyAfterFrame.comp polyAfterFrame
private theorem polyRawFinish : IsPolyTime rawFinish := polyEncodeAdd polyRawStart polyRawLength

private theorem polySameJob : IsPolyTime fun x => sameJob (firstFrame x)
    (firstFrame (afterFrame x)) (afterFrame (afterFrame x)) := by
  have ha := polyAfterFrame.comp polyFirstFrame
  have hd := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  have hp := ha.comp polyFirstFrame
  have ht := ha.comp polyAfterFrame
  exact combine Bool.and
    (combine Bool.and (polyNatEq hp (hd.comp polyFirstFrame))
      (polyNatEq (ht.comp polyRawStart) (hd.comp polyRawStart)))
    (combine Bool.and (polyNatEq (ht.comp polyRawLength) (hd.comp polyRawLength))
      (combine Bool.and (polyNatLt (polyConst []) hp)
        (polyNatEq (ht.comp polyFirstFrame) (polyConst []))))

private theorem polyCompareRow : IsPolyTime fun x => compareRow (firstFrame x) (afterFrame x) := by
  have hs := polyFirstFrame.comp polyFirstFrame
  have hu := polyAfterFrame.comp polyRawStart
  have hl := (polyFirstFrame.comp polyAfterFrame).comp polyFirstFrame
  have hz := (polyFirstFrame.comp polyAfterFrame).comp polyAfterFrame
  have hp := (polyAfterFrame.comp polyFirstFrame).comp polyFirstFrame
  exact combine Bool.and
    (combine Bool.or (polyNotB (polyNatEq hs hu)) (polyNotB (polyNatLt hl hp)))
    (combine Bool.or (polyNotB (polyNatLt hs hu)) (polyNotB (polyNatLt hu hz)))

private theorem polyCheckRow : IsPolyTime fun x => checkRow (firstFrame x)
    (firstFrame (afterFrame x)) (afterFrame (afterFrame x)) := by
  have hr := polyAfterFrame.comp polyFirstFrame
  have hd := hr.comp polyFirstFrame
  have hz := hr.comp polyRawFinish
  exact combine Bool.and
    (polyAllF polyCompareRow (polyPack (hr.comp polyRawStart) (polyPack (hr.comp polyRawLength) hz))
      polyFirstFrame)
    (polyNatEq (polyAfterFrame.comp polyAfterFrame)
      (polyIte (polyNatLt (hd.comp polyRawStart) hz) (hd.comp polyRawLength) (polyConst [])))

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hxn := hx.comp polyFirstFrame
  have hr := hw.comp polyFirstFrame
  have ht := hw.comp polyAfterFrame
  have hn := polyDecodable_nat
  have hn₂ := polyDecodable_prod hn hn
  have hn₃ := polyDecodable_prod hn hn₂
  have hi : PolyDecodable Inst :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_prod hn hn₃)) hn
  have hv : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_prod hn₃ hn₂)) (polyDecodable_list hn)
  have hc := combine Bool.and
    (combine Bool.and (polyAll2 polySameJob (polyConst []) hxn hr) (polyAll2 polyCheckRow hr hr ht))
    (polyNotB (polyNatLt (hx.comp polyAfterFrame) (ht.comp polyTotal)))
  refine polyFromRaw (combine Bool.and (combine Bool.and (hi _ hx) (hv _ hw)) hc) ?_
  rintro ⟨x, w⟩
  simp only [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl,
    Function.comp_apply, firstFrame_delimit, afterFrame_delimit, StreamScan.unframeBits_encode,
    verify, check]

/-! ### Certificate length -/

private theorem input_bounds {x : Bits} {i : Inst} (hx : bitDecode x = some i) (j : Job i) :
    (proc i j).size ≤ x.length + 1 ∧ (dueDate i j).size ≤ x.length + 1 ∧
      (weight i j).size ≤ x.length + 1 := by
  let cost (a : JobData) := max a.1.size (max a.2.2.1.size a.2.2.2.size) - 1
  have hcost (b : Bits) (a : JobData) (hb : bitDecode b = some a) : cost a ≤ b.length := by
    obtain ⟨hp, ht⟩ := decode_pair_fields hb
    obtain ⟨_, hrest⟩ := decode_pair_fields ht
    obtain ⟨hd, hw⟩ := decode_pair_fields hrest
    have hpSize : a.1.size ≤ (firstFrame b).length + 1 := binary_bound hp
    have hdSize : a.2.2.1.size ≤ (firstFrame (afterFrame (afterFrame b))).length + 1 :=
      binary_bound hd
    have hwSize : a.2.2.2.size ≤ (afterFrame (afterFrame (afterFrame b))).length + 1 :=
      binary_bound hw
    have h₁ := length_frames b
    have h₂ := length_frames (afterFrame b)
    have h₃ := length_frames (afterFrame (afterFrame b))
    unfold cost
    omega
  have hsum := sum_le_of_decode cost hcost (decode_pair_fields hx).1
  have hj := List.le_sum_of_mem (List.mem_map_of_mem (f := cost) (List.get_mem _ j))
  have h := length_frames x
  have hcostj : cost (i.1.get j) ≤ x.length := hj.trans (hsum.trans (by omega))
  unfold cost at hcostj
  unfold proc dueDate weight
  omega

private theorem short {x : Bits} {i : Inst} (hx : bitDecode x = some i) (b : Job i → ℕ) :
    (bitEncode (certificate i b)).length ≤ 90 * (x.length + 1) ^ 2 := by
  let m := x.length + 1
  have hm : 1 ≤ m := Nat.succ_pos _
  have hn : i.1.length ≤ m := (decoded_fst_list_length_le hx).trans (Nat.le_succ _)
  have hlen (k) : batchLength (proc i) b k < 2 ^ m := by
    suffices batchLength (proc i) b k ≤ 2 ^ m - 1 by
      have : 0 < 2 ^ m := by positivity
      omega
    apply Finset.sup_le_iff.mpr
    intro j _
    have hp := Nat.size_le.mp (input_bounds hx j).1
    exact Nat.le_sub_one_of_lt hp
  have hstart (k) : (packedStart i b k).size ≤ 2 * m := by
    rw [Nat.size_le, two_mul, pow_add]
    have hcard : (earlier b k).card ≤ m :=
      ((Finset.card_filter_le _ _).trans Finset.card_image_le).trans (by simpa using hn)
    have hsum : packedStart i b k ≤ m * 2 ^ m := by
      unfold packedStart
      exact (Finset.sum_le_sum (g := fun _ => 2 ^ m) fun l _ => (hlen l).le).trans (by
        simpa using Nat.mul_le_mul_right (2 ^ m) hcard)
    exact hsum.trans_lt (Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by positivity))
  have hrow (j) : (bitEncode (row i b j)).length ≤ 21 * m := by
    obtain ⟨hp, hd, hw⟩ := input_bounds hx j
    have hs := hstart (b j)
    have hl := Nat.size_le.mpr (hlen (b j))
    change (delimit (delimit (bitEncode (proc i j)) ++
      (delimit (bitEncode (dueDate i j)) ++ bitEncode (weight i j))) ++
      (delimit (bitEncode (packedStart i b (b j))) ++
        bitEncode (batchLength (proc i) b (b j)))).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    omega
  have hc (j) : (bitEncode (charge (row i b j))).length ≤ m := by
    rw [BinaryNatEncoding.length_bitEncode]
    exact (Nat.size_le_size (show charge (row i b j) ≤ weight i j by
      unfold charge
      split <;> simp [row])).trans (input_bounds hx j).2.2
  have hr := (table_length _ hrow).trans (Nat.mul_le_mul_right _ hn)
  have ht := (table_length _ hc).trans (Nat.mul_le_mul_right _ hn)
  change (delimit (bitEncode (List.ofFn (row i b))) ++
    bitEncode (List.ofFn (charge ∘ row i b))).length ≤ 90 * m ^ 2
  rw [List.length_append, length_delimit]
  refine (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hr) 1) ht).trans ?_
  nlinarith

/-- **UNBOUNDED PARALLEL-BATCHING WEIGHTED NUMBER OF LATE JOBS (`1|p-batch|Σw_iU_i`) belongs to
NP.** A yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem unboundedParallelBatchingWeightedLateJobs_mem_NP :
    unboundedParallelBatchingWeightedLateJobsDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 90 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Inst) x with
  | none => simp [unboundedParallelBatchingWeightedLateJobsDec, hx, verify]
  | some i =>
    simp only [unboundedParallelBatchingWeightedLateJobsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, b, S, hs, _, ht⟩
      refine ⟨bitEncode (certificate i b), by simpa using short hx b, ?_⟩
      have hv := (check_iff hx (bitDecode_bitEncode _)).mpr (complete hw hs ht)
      simp [verify, hx, hv]
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some v => exact sound ((check_iff hx hw).mp (Bool.and_eq_true_iff.mp hv).2)

end MetaMathlibExt.Complexity.NPComplete.UnboundedParallelBatchingWeightedLateJobs
