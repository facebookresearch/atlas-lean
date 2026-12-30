/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.UnboundedParallelBatchingReleaseWeightedLateJobsDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import Mathlib.Algebra.BigOperators.Fin

/-!
# NP membership for unbounded parallel batching with release dates and weighted late jobs

`unboundedParallelBatchingReleaseWeightedLateJobs_mem_NP` proves membership in NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UnboundedParallelBatchingReleaseWeightedLateJobs

section Helpers

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open BoundedParallelBatchingReleaseCompletion (batchLength completion IsBatchSequence)
open UnboundedParallelBatchingReleaseWeightedTardiness
  (UnboundedParallelBatchingReleaseWeightedTardinessInstance Job proc release dueDate weight
    WellFormed)

private abbrev Instance := UnboundedParallelBatchingReleaseWeightedTardinessInstance
private abbrev JobData := ℕ × ℕ × ℕ × ℕ
private abbrev Bits := List Bool

-- A row gives the batch start, an upper bound on its completion, and a weight allowance.
private abbrev Row := ℕ × ℕ × ℕ
private abbrev Certificate := List Row × List ℕ

private def fits (a : JobData) (r : Row) : Prop :=
  0 < a.1 ∧ a.2.1 ≤ r.1 ∧ r.1 + a.1 ≤ r.2.1 ∧
    (r.2.1 ≤ a.2.2.1 ∨ a.2.2.2 ≤ r.2.2)

private def compatible (r q : Row) : Prop :=
  (r.1 = q.1 → r.2.1 = q.2.1) ∧ (r.1 < q.1 → r.2.1 ≤ q.1)

private instance (a : JobData) (r : Row) : Decidable (fits a r) := by
  unfold fits
  infer_instance

private instance (r q : Row) : Decidable (compatible r q) := by
  unfold compatible
  infer_instance

private def Valid (i : Instance) (v : Certificate) : Prop :=
  List.Forall₂ fits i.1 v.1 ∧ (∀ r ∈ v.1, ∀ q ∈ v.1, compatible r q) ∧
    List.Forall₂ (fun r t => r.2.2 = t) v.1 v.2 ∧ v.2.sum ≤ i.2

private theorem pairedFits {i : Instance} {f : Job i → Row} :
    List.Forall₂ fits i.1 (List.ofFn f) ↔ ∀ j, fits (i.1.get j) (f j) := by
  rw [List.forall₂_iff_get]
  simp [Fin.forall_iff]

private theorem batchLength_le {n : ℕ} {p B : Fin n → ℕ} {k d : ℕ}
    (h : ∀ j, B j = k → p j ≤ d) : batchLength p B k ≤ d := by
  unfold batchLength
  exact Finset.sup_le fun j hj => h j (Finset.mem_filter.mp hj).2

private theorem proc_le_batchLength {n : ℕ} (p B : Fin n → ℕ) (j : Fin n) :
    p j ≤ batchLength p B (B j) :=
  Finset.le_sup (f := p) (by simp)

private theorem valid_sound {i : Instance} {v : Certificate} (h : Valid i v) :
    WellFormed i ∧ UnboundedParallelBatchingReleaseWeightedLateJobsFeasible i := by
  obtain ⟨rs, ts⟩ := v
  obtain ⟨hf, hp, ht, hk⟩ := h
  let f : Job i → Row := fun j => rs.get (Fin.cast hf.length_eq j)
  have hrows : List.ofFn f = rs := by
    apply List.ext_get (by simpa using hf.length_eq)
    intro j hj hr
    simp [f]
  have hfit := pairedFits.mp (hrows.symm ▸ hf)
  have hcompat (j k : Job i) : compatible (f j) (f k) := by
    apply hp
    · rw [← hrows]
      exact List.mem_ofFn.mpr ⟨j, rfl⟩
    · rw [← hrows]
      exact List.mem_ofFn.mpr ⟨k, rfl⟩
  have hts : rs.map (fun r : Row => r.2.2) = ts := by
    obtain ⟨hlen, hget⟩ := List.forall₂_iff_get.mp ht
    apply List.ext_get (by simpa using hlen)
    intro j hj hr
    simpa using hget j (by simpa using hj) hr
  let B : Job i → ℕ := fun j => (f j).1
  have hfinish (j : Job i) : completion (proc i) B id j ≤ (f j).2.1 := by
    have hlen : batchLength (proc i) B (B j) ≤ (f j).2.1 - B j := by
      apply batchLength_le
      intro k he
      have he' : (f k).2.1 = (f j).2.1 := (hcompat k j).1 he
      have hk' := (hfit k).2.2.1
      change (f k).1 + (i.1.get k).1 ≤ (f k).2.1 at hk'
      change (f k).1 = (f j).1 at he
      change (i.1.get k).1 ≤ (f j).2.1 - (f j).1
      omega
    have hj := (hfit j).2.2.1
    change (f j).1 + (i.1.get j).1 ≤ (f j).2.1 at hj
    change (f j).1 + batchLength (proc i) B (B j) ≤ (f j).2.1
    change batchLength (proc i) B (B j) ≤ (f j).2.1 - (f j).1 at hlen
    omega
  refine ⟨?_, B, id, ?_, fun j => (hfit j).2.1, ?_⟩
  · intro a ha
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ha
    exact (hfit j).1
  · intro j k he
    exact (hfinish j).trans ((hcompat j k).2 he)
  · rw [← hts, ← hrows, List.map_ofFn, List.sum_ofFn] at hk
    apply le_trans _ hk
    calc
      _ ≤ ∑ j ∈ Finset.univ.filter
            (fun j => dueDate i j < completion (proc i) B id j), (f j).2.2 := by
        apply Finset.sum_le_sum
        intro j hj
        have hl := (Finset.mem_filter.mp hj).2.trans_le (hfinish j)
        exact (hfit j).2.2.2.resolve_left (Nat.not_le.mpr hl)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by simp)

-- Count jobs in strictly earlier batches. This increases by at least one at each occupied batch.
private def rank {n : ℕ} (B : Fin n → ℕ) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun j => B j < k).card

private theorem rank_lt {n : ℕ} (B : Fin n → ℕ) {j k : Fin n} (h : B j < B k) :
    rank B (B j) < rank B (B k) := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  constructor
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact ha.trans h
  · intro he
    have hm : j ∈ Finset.univ.filter (fun a => B a < B k) := by simp [h]
    rw [← he] at hm
    simp at hm

private def cap {n : ℕ} (B : Fin n → ℕ) (m : ℕ) (k : ℕ) : ℕ :=
  (rank B k + 1) * m

private theorem capped_sequence {i : Instance} {B : Job i → ℕ} {S : ℕ → ℕ} {m : ℕ}
    (hs : IsBatchSequence (proc i) B S) (hp : ∀ j, proc i j ≤ m) :
    IsBatchSequence (proc i) B (fun k => min (S k) (cap B m k)) := by
  intro j k hj
  have hd : batchLength (proc i) B (B j) ≤ m := batchLength_le fun a _ => hp a
  have hr : rank B (B j) + 1 + 1 ≤ rank B (B k) + 1 := by have := rank_lt B hj; omega
  refine le_min ((Nat.add_le_add_right (min_le_left _ _) _).trans (hs j k hj)) ?_
  calc
    _ ≤ cap B m (B j) + m := Nat.add_le_add (min_le_right _ _) hd
    _ ≤ cap B m (B k) := by
      unfold cap
      rw [← Nat.add_one_mul]
      exact Nat.mul_le_mul_right _ hr

private def scheduledRow (i : Instance) (B : Job i → ℕ) (S : ℕ → ℕ) (j : Job i) : Row :=
  (S (B j), completion (proc i) B S j,
    if dueDate i j < completion (proc i) B S j then weight i j else 0)

private def certificate (i : Instance) (B : Job i → ℕ) (S : ℕ → ℕ) : Certificate :=
  (List.ofFn (scheduledRow i B S), List.ofFn fun j => (scheduledRow i B S j).2.2)

private theorem valid_complete {i : Instance} {B : Job i → ℕ} {S : ℕ → ℕ}
    (hw : WellFormed i) (hs : IsBatchSequence (proc i) B S) (hr : ∀ j, release i j ≤ S (B j))
    (hk : ∑ j ∈ Finset.univ.filter (fun j => dueDate i j < completion (proc i) B S j),
      weight i j ≤ i.2) : Valid i (certificate i B S) := by
  have hpos (j : Job i) : 0 < proc i j := hw _ (List.get_mem _ _)
  have hstrict (j k : Job i) (h : B j < B k) : S (B j) < S (B k) := by
    have hseq := hs j k h
    have hlen := proc_le_batchLength (proc i) B j
    have hpositive := hpos j
    omega
  refine ⟨pairedFits.mpr ?_, ?_, ?_, ?_⟩
  · intro j
    refine ⟨hpos j, hr j, Nat.add_le_add_left (proc_le_batchLength (proc i) B j) _, ?_⟩
    change completion (proc i) B S j ≤ dueDate i j ∨ weight i j ≤ _
    by_cases h : dueDate i j < completion (proc i) B S j
    · exact Or.inr (by simp [scheduledRow, h])
    · exact Or.inl (Nat.le_of_not_gt h)
  · intro r hj q hk'
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hj
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hk'
    constructor
    · intro he
      change S (B j) = S (B k) at he
      have hb : B j = B k := by
        rcases lt_trichotomy (B j) (B k) with h | h | h
        · exact (ne_of_lt (hstrict j k h) he).elim
        · exact h
        · exact (ne_of_gt (hstrict k j h) he).elim
      simp [scheduledRow, completion, hb]
    · intro he
      change S (B j) < S (B k) at he
      have hb : B j < B k := by
        rcases lt_trichotomy (B j) (B k) with h | h | h
        · exact h
        · simp [h] at he
        · exact (not_lt_of_ge (hstrict k j h).le he).elim
      exact hs j k hb
  · apply List.forall₂_of_length_eq_of_get (by simp [certificate])
    simp [certificate]
  · simpa [certificate, List.sum_ofFn, scheduledRow, Finset.sum_filter] using hk

-- The first field of the PARTITION reduction is the sum of the decoded list.
private def total (x : Bits) : Bits :=
  firstFrame (Partition.reduceToSubsetSum x)

private theorem total_spec {x : Bits} {ns : List ℕ} (hx : bitDecode x = some ns) :
    decodeNat (total x) = ns.sum := by
  simp [total, Partition.reduceToSubsetSum, hx, Cslib.Complexity.Karp.encodeSS, decode_encodeNat]

private def add (a b : Bits) : Bits := total (delimit a ++ (delimit b ++ []))

private theorem add_spec (a b : Bits) : decodeNat (add a b) = decodeNat a + decodeNat b := by
  have h : bitDecode (delimit a ++ (delimit b ++ [])) = some [decodeNat a, decodeNat b] := by
    rw [decode_list_delimit, decode_list_delimit]
    rfl
  simpa [add] using total_spec h

private theorem nat_field {a : Bits} {n : ℕ} (h : bitDecode a = some n) :
    decodeNat a = n :=
  Option.some.inj h

private def jobCheck (_ a r : Bits) : Bool :=
  let p := firstFrame a
  let rel := firstFrame (afterFrame a)
  let due := firstFrame (afterFrame (afterFrame a))
  let w := afterFrame (afterFrame (afterFrame a))
  let s := firstFrame r
  let e := firstFrame (afterFrame r)
  let t := afterFrame (afterFrame r)
  decide (0 < decodeNat p) && !decide (decodeNat s < decodeNat rel) &&
    !decide (decodeNat e < decodeNat (add s p)) &&
    (!decide (decodeNat due < decodeNat e) || !decide (decodeNat t < decodeNat w))

private theorem jobCheck_spec {c a r : Bits} {j : JobData} {q : Row}
    (ha : bitDecode a = some j) (hr : bitDecode r = some q) :
    jobCheck c a r = decide (fits j q) := by
  obtain ⟨hp, hrest⟩ := decode_pair_fields ha
  obtain ⟨hl, hrest⟩ := decode_pair_fields hrest
  obtain ⟨hd, hw⟩ := decode_pair_fields hrest
  obtain ⟨hs, hrest⟩ := decode_pair_fields hr
  obtain ⟨he, ht⟩ := decode_pair_fields hrest
  rw [Bool.eq_iff_iff]
  simp [jobCheck, fits, add_spec, nat_field hp, nat_field hl, nat_field hd, nat_field hw,
    nat_field hs, nat_field he, nat_field ht, and_assoc]

private def pairCheck (r q : Bits) : Bool :=
  let s := decodeNat (firstFrame r)
  let t := decodeNat (firstFrame q)
  let e := decodeNat (firstFrame (afterFrame r))
  let f := decodeNat (firstFrame (afterFrame q))
  (!decide (s = t) || decide (e = f)) && (!decide (s < t) || !decide (t < e))

private theorem pairCheck_spec {r q : Bits} {a b : Row}
    (hr : bitDecode r = some a) (hq : bitDecode q = some b) :
    pairCheck r q = decide (compatible a b) := by
  obtain ⟨ha, ha'⟩ := decode_pair_fields hr
  obtain ⟨hb, hb'⟩ := decode_pair_fields hq
  rw [Bool.eq_iff_iff]
  simp [pairCheck, compatible, nat_field ha, nat_field hb,
    nat_field (decode_pair_fields ha').1, nat_field (decode_pair_fields hb').1, imp_iff_not_or]

private def allowanceCheck (_ r t : Bits) : Bool :=
  decide (decodeNat (afterFrame (afterFrame r)) = decodeNat t)

private theorem allowanceCheck_spec {c r t : Bits} {a : Row} {b : ℕ}
    (hr : bitDecode r = some a) (ht : bitDecode t = some b) :
    allowanceCheck c r t = decide (a.2.2 = b) := by
  simp [allowanceCheck, nat_field (decode_pair_fields (decode_pair_fields hr).2).2, nat_field ht]

private def check (x w : Bits) : Bool :=
  let rows := firstFrame w
  let allowances := afterFrame w
  all2 jobCheck [] (firstFrame x) rows &&
    allF (fun c r => allF pairCheck r c) rows rows &&
    all2 allowanceCheck [] rows allowances &&
    !decide (decodeNat (afterFrame x) < decodeNat (total allowances))

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := Instance) q.1).isSome &&
  (bitDecode (α := Certificate) q.2).isSome && check q.1 q.2

private theorem check_spec {x w : Bits} {i : Instance} {v : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some v) :
    check x w = true ↔ Valid i v := by
  obtain ⟨hj, hk⟩ := decode_pair_fields hx
  obtain ⟨hr, ht⟩ := decode_pair_fields hw
  have hp : allF (fun c r => allF pairCheck r c) (firstFrame w) (firstFrame w) =
      v.1.all (fun a => v.1.all fun b => decide (compatible a b)) :=
    allF_decode hr fun _ _ ha => allF_decode hr fun _ _ hb => pairCheck_spec ha hb
  dsimp only [check]
  rw [all2_decode hj hr (fun _ _ _ _ => jobCheck_spec), hp,
    all2_decode hr ht (fun _ _ _ _ => allowanceCheck_spec), total_spec ht, nat_field hk]
  simp [Valid, List.forall₂_iff_zip, List.all_eq_true, Prod.forall, and_assoc]

private theorem polyTotal : IsPolyTime total :=
  Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyFirstFrame

private theorem polyAdd {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun x => add (a x) (b x) :=
  (polyPack ha (polyPack hb (polyConst []))).comp polyTotal

private theorem polyJobCheck : IsPolyTime fun x => jobCheck (firstFrame x)
    (firstFrame (afterFrame x)) (afterFrame (afterFrame x)) := by
  have ha := polyAfterFrame.comp polyFirstFrame
  have hr := polyAfterFrame.comp polyAfterFrame
  have p := ha.comp polyFirstFrame
  have rest := ha.comp polyAfterFrame
  have rel := rest.comp polyFirstFrame
  have deadlines := rest.comp polyAfterFrame
  have due := deadlines.comp polyFirstFrame
  have w := deadlines.comp polyAfterFrame
  have s := hr.comp polyFirstFrame
  have er := hr.comp polyAfterFrame
  have e := er.comp polyFirstFrame
  have t := er.comp polyAfterFrame
  exact combine Bool.and
    (combine Bool.and
      (combine Bool.and (polyNatLt (polyConst []) p) (polyNotB (polyNatLt s rel)))
      (polyNotB (polyNatLt e (polyAdd s p))))
    (combine Bool.or (polyNotB (polyNatLt due e)) (polyNotB (polyNatLt t w)))

private theorem polyPairCheck : IsPolyTime fun x => pairCheck (firstFrame x) (afterFrame x) := by
  have s := polyFirstFrame.comp polyFirstFrame
  have t := polyAfterFrame.comp polyFirstFrame
  have e := (polyFirstFrame.comp polyAfterFrame).comp polyFirstFrame
  have f := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  exact combine Bool.and
    (combine Bool.or (polyNotB (polyNatEq s t)) (polyNatEq e f))
    (combine Bool.or (polyNotB (polyNatLt s t)) (polyNotB (polyNatLt t e)))

private theorem polyAllowanceCheck : IsPolyTime fun x => allowanceCheck (firstFrame x)
    (firstFrame (afterFrame x)) (afterFrame (afterFrame x)) :=
  polyNatEq (((polyAfterFrame.comp polyFirstFrame).comp polyAfterFrame).comp polyAfterFrame)
    (polyAfterFrame.comp polyAfterFrame)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hj := hx.comp polyFirstFrame
  have hk := hx.comp polyAfterFrame
  have hr := hw.comp polyFirstFrame
  have ht := hw.comp polyAfterFrame
  have hn := polyDecodable_nat
  have hpair := polyDecodable_prod hn hn
  have hi : PolyDecodable Instance :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_prod hn (polyDecodable_prod hn hpair))) hn
  have hv : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_prod hn hpair)) (polyDecodable_list hn)
  have hinner : IsPolyTime fun x => allF pairCheck (afterFrame x) (firstFrame x) :=
    polyAllF (P := pairCheck) polyPairCheck polyAfterFrame polyFirstFrame
  have hp := polyAllF (P := fun c r => allF pairCheck r c) hinner hr hr
  have hcheck := combine Bool.and
    (combine Bool.and (combine Bool.and (polyAll2 polyJobCheck (polyConst []) hj hr) hp)
      (polyAll2 polyAllowanceCheck (polyConst []) hr ht))
    (polyNotB (polyNatLt hk (ht.comp polyTotal)))
  refine polyFromRaw (combine Bool.and (combine Bool.and (hi _ hx) (hv _ hw)) hcheck) ?_
  rintro ⟨x, w⟩
  simp only [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl,
    Function.comp_apply, firstFrame_delimit, afterFrame_delimit, StreamScan.unframeBits_encode,
    verify, check]

private theorem input_sizes {x : Bits} {i : Instance} (hx : bitDecode x = some i) (j : Job i) :
    (proc i j).size ≤ x.length + 1 ∧ (release i j).size ≤ x.length + 1 ∧
      (weight i j).size ≤ x.length + 1 := by
  let charge (a : JobData) := max a.1.size (max a.2.1.size a.2.2.2.size) - 1
  have hnat (b : Bits) : (decodeNat b).size ≤ b.length + 1 := by
    rw [← BinaryNatEncoding.length_encodeNat, ←
      Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    exact Cslib.Complexity.FramedCNF.length_normalizeNat_le b
  have hcharge (b : Bits) (a : JobData) (hb : bitDecode b = some a) : charge a ≤ b.length := by
    obtain ⟨p, r, d, w⟩ := a
    obtain ⟨hp, hrest⟩ := decode_pair_fields hb
    obtain ⟨hr, hrest⟩ := decode_pair_fields hrest
    have hw := (decode_pair_fields hrest).2
    have h₁ := length_frames b
    have h₂ := length_frames (afterFrame b)
    have h₃ := length_afterFrame_le (afterFrame (afterFrame b))
    have hp' := hnat (firstFrame b)
    have hr' := hnat (firstFrame (afterFrame b))
    have hw' := hnat (afterFrame (afterFrame (afterFrame b)))
    have hp'' : p.size ≤ (firstFrame b).length + 1 := by simpa only [nat_field hp] using hp'
    have hr'' : r.size ≤ (firstFrame (afterFrame b)).length + 1 := by
      simpa only [nat_field hr] using hr'
    have hw'' : w.size ≤ (afterFrame (afterFrame (afterFrame b))).length + 1 := by
      simpa only [nat_field hw] using hw'
    change max p.size (max r.size w.size) - 1 ≤ b.length
    omega
  have hsum := sum_le_of_decode charge hcharge (decode_pair_fields hx).1
  have hmem : charge (i.1.get j) ∈ i.1.map charge :=
    List.mem_map_of_mem (List.get_mem _ _)
  have hj := (List.le_sum_of_mem hmem).trans hsum
  have hx' := length_frames x
  unfold charge at hj
  unfold proc release weight
  omega

private theorem encoded_rows_length {n m : ℕ} (f : Fin n → Row)
    (hf : ∀ j, (f j).1.size ≤ m ∧ (f j).2.1.size ≤ m ∧ (f j).2.2.size ≤ m) :
    (bitEncode (List.ofFn f)).length ≤ n * (10 * m + 5) := by
  change (((List.ofFn f).map bitEncode).map delimit).flatten.length ≤ _
  rw [List.length_flatten]
  refine (List.sum_le_length_nsmul _ (10 * m + 5) ?_).trans (by simp)
  simp only [List.mem_map, List.mem_ofFn]
  rintro _ ⟨_, ⟨_, ⟨_, ⟨j, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  change (delimit (delimit (bitEncode (f j).1) ++ bitEncode (f j).2)).length ≤ _
  simp only [length_delimit, List.length_append, BinaryNatEncoding.length_bitEncode,
    BinaryNatEncoding.bitEncode_pair_nat_length]
  obtain ⟨h₁, h₂, h₃⟩ := hf j
  omega

private theorem short_certificate {x : Bits} {i : Instance} (hx : bitDecode x = some i)
    {B : Job i → ℕ} {S : ℕ → ℕ} (hw : WellFormed i) (hs : IsBatchSequence (proc i) B S)
    (hr : ∀ j, release i j ≤ S (B j))
    (hk : ∑ j ∈ Finset.univ.filter (fun j => dueDate i j < completion (proc i) B S j),
      weight i j ≤ i.2) :
    ∃ v : Certificate, Valid i v ∧ (bitEncode v).length ≤ 60 * (x.length + 1) ^ 2 := by
  let m := x.length + 1
  let M := 2 ^ m
  let T := fun k => min (S k) (cap B M k)
  have hn : i.1.length ≤ x.length := decoded_fst_list_length_le hx
  have hp (j : Job i) : proc i j < M := Nat.size_le.mp (input_sizes hx j).1
  have hb (j : Job i) : batchLength (proc i) B (B j) < M := by
    have h := batchLength_le (p := proc i) (B := B) (k := B j) (d := M - 1)
      (fun k _ => by have := hp k; omega)
    have hm : 0 < M := by unfold M; positivity
    omega
  have hr' (j : Job i) : release i j ≤ T (B j) := by
    have hrel : release i j < M := Nat.size_le.mp (input_sizes hx j).2.1
    refine le_min (hr j) (hrel.le.trans ?_)
    unfold cap
    simpa using Nat.mul_le_mul_right M (Nat.succ_le_succ (Nat.zero_le (rank B (B j))))
  have hK' : ∑ j ∈ Finset.univ.filter (fun j => dueDate i j < completion (proc i) B T j),
      weight i j ≤ i.2 := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (by simp)) hk
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hj.trans_le (Nat.add_le_add_right (min_le_left _ _) _)
  refine ⟨certificate i B T, valid_complete hw (capped_sequence hs fun j => (hp j).le) hr' hK', ?_⟩
  have hsize (j : Job i) : (completion (proc i) B T j).size ≤ 2 * m := by
    have hrank : rank B (B j) ≤ i.1.length := by
      unfold rank
      simpa using Finset.card_filter_le (s := (Finset.univ : Finset (Job i)))
        (p := fun a => B a < B j)
    have hc : completion (proc i) B T j < (rank B (B j) + 1) * M + M := by
      exact Nat.add_lt_add_of_le_of_lt (min_le_right _ _) (hb j)
    apply Nat.size_le.mpr
    calc
      _ < (rank B (B j) + 1 + 1) * M := by rwa [Nat.add_one_mul]
      _ ≤ M * M := Nat.mul_le_mul_right _ (by
        have hm : m < 2 ^ m := Nat.lt_two_pow_self
        change rank B (B j) + 1 + 1 ≤ 2 ^ m
        unfold m at *
        omega)
      _ = 2 ^ (2 * m) := by rw [two_mul, pow_add]
  have hrow (j : Job i) : (scheduledRow i B T j).1.size ≤ 2 * m ∧
      (scheduledRow i B T j).2.1.size ≤ 2 * m ∧ (scheduledRow i B T j).2.2.size ≤ 2 * m := by
    refine ⟨(Nat.size_le_size (Nat.le_add_right _ _)).trans (hsize j), hsize j, ?_⟩
    have ht := (input_sizes hx j).2.2
    dsimp [scheduledRow]
    split
    · change (weight i j).size ≤ 2 * m
      unfold m
      omega
    · simp
  have hrows := encoded_rows_length _ hrow
  have hallow := list_nat_encode_length_le (List.ofFn fun j => (scheduledRow i B T j).2.2)
    (2 * m) (by
      intro a ha
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
      exact (hrow j).2.2)
  rw [List.length_ofFn] at hallow
  change (delimit (bitEncode (List.ofFn (scheduledRow i B T))) ++
    bitEncode (List.ofFn fun j => (scheduledRow i B T j).2.2)).length ≤ _
  rw [List.length_append, length_delimit]
  have hn' : i.1.length ≤ m := by unfold m; omega
  have hm' : 1 ≤ m := Nat.succ_pos _
  have h₁ := hrows.trans (Nat.mul_le_mul_right (10 * (2 * m) + 5) hn')
  have h₂ := hallow.trans (Nat.mul_le_mul_right (2 * (2 * m) + 1) hn')
  change _ ≤ 60 * m ^ 2
  nlinarith

end Helpers

open MetaMathlibExt.BitstringEncoding in
/-- **UNBOUNDED PARALLEL-BATCHING WEIGHTED NUMBER OF LATE JOBS WITH RELEASE DATES
(`1|p-batch;r_i|Σw_iU_i`) belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem unboundedParallelBatchingReleaseWeightedLateJobs_mem_NP :
    unboundedParallelBatchingReleaseWeightedLateJobsDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 60 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Instance) x with
  | none => simp [unboundedParallelBatchingReleaseWeightedLateJobsDec, hx, verify]
  | some i =>
    simp only [unboundedParallelBatchingReleaseWeightedLateJobsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, B, S, hs, hr, hk⟩
      obtain ⟨v, hv, hvlen⟩ := short_certificate hx hw hs hr hk
      refine ⟨bitEncode v, by simpa using hvlen, ?_⟩
      have h := (check_spec hx (bitDecode_bitEncode v)).mpr hv
      simp [verify, hx, h]
    · rintro ⟨w, -, hw⟩
      cases hv : bitDecode (α := Certificate) w with
      | none => simp [verify, hv] at hw
      | some v =>
        have h : check x w = true := by simpa [verify, hx, hv] using hw
        exact valid_sound ((check_spec hx hv).mp h)

end MetaMathlibExt.Complexity.NPComplete.UnboundedParallelBatchingReleaseWeightedLateJobs
