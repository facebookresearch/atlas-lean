/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BoundedParallelBatchingReleaseMakespanDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.OfFn

/-!
# Bounded parallel-batching makespan with release dates belongs to NP

Use start times as batch indices. Distinct occupied batches have distinct starts since every
processing time is positive. For each job the certificate lists its start `t` and the sum `t + p`
for that job, not necessarily the completion time of its batch. Bounding every such sum by the
next start and by the deadline bounds their maximum, exactly the batch completion time.

To check capacity we count equal starts, after normalizing binary representations. A list of
`b` zeros supplies the unary counter bound; this is short because `b < n`. Neither the verifier
nor the certificate enumerates the time horizon.
-/

namespace MetaMathlibExt.Complexity.NPComplete.BoundedParallelBatchingReleaseMakespan

open BoundedParallelBatchingReleaseCompletion
open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open Cslib.Complexity.PolynomialEncoding FrameLoop FrameMap FrameCount StreamScan
open Cslib.Complexity.FramedCNF

private abbrev Instance := BoundedParallelBatchingReleaseCompletionInstance
private abbrev Row := ℕ × ℕ
private abbrev Certificate := List ℕ × List Row

/-- The decoded checks, with one row per job in input order. -/
private def Valid (i : Instance) (r : List Row) : Prop :=
  0 < i.1 ∧ i.1 < numJobs i ∧ 0 < i.2.2 ∧ numJobs i = r.length ∧
  (∀ a ∈ i.2.1.zip r, 0 < a.1.1 ∧ a.1.2 ≤ a.2.1 ∧ a.2.1 + a.1.1 = a.2.2 ∧ a.2.2 ≤ i.2.2) ∧
  (∀ a ∈ r, ∀ b ∈ r, a.1 < b.1 → a.2 ≤ b.1) ∧
  ∀ k, (r.map Prod.fst).count k ≤ i.1

private theorem valid_rows (i : Instance) (f : Fin (numJobs i) → Row) :
    Valid i (List.ofFn f) ↔ WellFormed i ∧
      (∀ j, release i j ≤ (f j).1 ∧ (f j).1 + proc i j = (f j).2 ∧ (f j).2 ≤ i.2.2) ∧
      (∀ j l, (f j).1 < (f l).1 → (f j).2 ≤ (f l).1) ∧
      ∀ k, (Finset.univ.filter fun j => (f j).1 = k).card ≤ i.1 := by
  have hz : i.2.1.zip (List.ofFn f) = List.ofFn (fun j => (i.2.1.get j, f j)) := by
    apply List.ext_getElem
    · simp [numJobs]
    · intro j h₁ h₂
      simp [List.getElem_zip]
  have hp : (∀ a ∈ i.2.1, 0 < a.1) ↔ ∀ j, 0 < proc i j := by
    simp [List.mem_iff_get, proc]
  unfold Valid WellFormed
  rw [hz, hp, List.map_ofFn]
  simp only [List.length_ofFn, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff,
    List.count_ofFn, Function.comp_apply, release, proc, forall_and]
  tauto

/-- A bound on the individual sums in an occupied batch bounds its completion time. -/
private theorem batch_bound {i : Instance} {B : Fin (numJobs i) → ℕ} (j : Fin (numJobs i))
    {d : ℕ} (h : ∀ l, B l = B j → B l + proc i l ≤ d) :
    B j + batchLength (proc i) B (B j) ≤ d := by
  have hj := h j rfl
  have hm : batchLength (proc i) B (B j) ≤ d - B j := by
    apply Finset.sup_le
    intro l hl
    have he := (Finset.mem_filter.mp hl).2
    have := h l he
    omega
  omega

private theorem sound {i : Instance} {r : List Row} (hv : Valid i r) :
    WellFormed i ∧ BoundedParallelBatchingReleaseMakespanFeasible i := by
  have hr : ∃ f : Fin (numJobs i) → Row, r = List.ofFn f := by
    exact ⟨_, (List.ofFn_get r).symm.trans (List.ofFn_congr hv.2.2.2.1.symm r.get)⟩
  obtain ⟨f, rfl⟩ := hr
  obtain ⟨hw, hjob, hsep, hcap⟩ := (valid_rows i f).mp hv
  refine ⟨hw, fun j => (f j).1, id, ?_, hcap, fun j => (hjob j).1, ?_⟩
  · intro j l h
    apply batch_bound (i := i) (B := fun a => (f a).1) j
    intro a ha
    rw [(hjob a).2.1]
    exact hsep a l (ha.trans_lt h)
  · intro j
    apply batch_bound (i := i) (B := fun a => (f a).1) j
    intro l _
    rw [(hjob l).2.1]
    exact (hjob l).2.2

private theorem complete {i : Instance} (hw : WellFormed i)
    (hs : BoundedParallelBatchingReleaseMakespanFeasible i) :
    ∃ f : Fin (numJobs i) → Row, Valid i (List.ofFn f) := by
  obtain ⟨B, S, hseq, hcap, hrel, htime⟩ := hs
  have hp (j) : proc i j ≤ batchLength (proc i) B (B j) :=
    Finset.le_sup (f := proc i) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
  have hstrict (j l) (h : B j < B l) : S (B j) < S (B l) := by
    have hpos : 0 < proc i j := hw.2.2.1 _ (List.get_mem _ j)
    exact lt_of_lt_of_le (Nat.lt_add_of_pos_right (hpos.trans_le (hp j))) (hseq j l h)
  refine ⟨fun j => (S (B j), S (B j) + proc i j), (valid_rows i _).mpr
    ⟨hw, fun j => ⟨hrel j, rfl, (Nat.add_le_add_left (hp j) _).trans (htime j)⟩, ?_, ?_⟩⟩
  · intro j l h
    have hlt : B j < B l := by
      rcases lt_trichotomy (B j) (B l) with hl | he | hg
      · exact hl
      · exact False.elim ((congrArg S he).not_lt h)
      · exact False.elim ((hstrict l j hg).not_gt h)
    exact (Nat.add_le_add_left (hp j) _).trans (hseq j l hlt)
  · intro k
    by_cases hk : ∃ j, S (B j) = k
    · obtain ⟨j, rfl⟩ := hk
      refine le_trans (Finset.card_le_card ?_) (hcap (B j))
      intro l hl
      have he : S (B l) = S (B j) := (Finset.mem_filter.mp hl).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_antisymm
        (le_of_not_gt fun h => he.not_gt (hstrict j l h))
        (le_of_not_gt fun h => he.not_lt (hstrict l j h))⟩
    · simp only [not_exists] at hk
      simp [hk]

/-! ### Projecting the canonical starts for the multiplicity test -/

/-- While reading the first frame of a row, remember whether the next bit is data and
whether the last data bit was one. On the delimiter, restore the implicit high bit of a
noncanonical natural. Ignore the rest of the row. -/
private def startStep : Option (Bool × Bool) → Bool → Option (Bool × Bool) × List Bool
  | none, _ => (none, [])
  | some (false, last), true => (some (true, last), [])
  | some (false, last), false => (none, if last then [] else [true])
  | some (true, _), b => (some (false, b), [b])

private def starts := frameMap startStep (fun _ => []) (some (false, true))

private theorem scan_start (p r : List Bool) :
    scan startStep (fun _ => []) (some (false, true)) (delimit p ++ r) = normalizeNat p := by
  have done : scan startStep (fun _ => []) none r = [] := by
    induction r <;> simp_all [scan, startStep]
  have aux (q : List Bool) (last : Bool) :
      scan startStep (fun _ => []) (some (false, last)) (delimit q ++ r) =
        q ++ (if (last :: q).getLast? = some false then [true] else []) := by
    induction q generalizing last with
    | nil => cases last <;> simp [delimit, scan, startStep, done]
    | cons b q ih =>
      simp only [delimit, List.cons_append, scan, startStep, List.nil_append, ih,
        List.getLast?_cons_cons]
  rw [aux]
  cases p <;> simp [normalizeNat]
  split <;> simp_all

private theorem starts_decode {w : List Bool} {r : List Row} (hw : bitDecode w = some r) :
    starts w = (((r.map Prod.fst).map encodeNat).map delimit).flatten := by
  change (undelimitBlocks w).bind (List.mapM bitDecode) = some r at hw
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hw
  rw [blocks_decode_sound hb, starts, frameMap_frames]
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  clear hw hb hm
  induction hf with
  | nil => rfl
  | @cons x a xs as hx _ ih =>
    obtain ⟨p, e, rfl, hp, _⟩ := decoded_pair_parts (a := a.1) (b := a.2) hx
    have hn : decodeNat p = a.1 := Option.some.inj hp
    simp only [List.map_cons, List.flatten_cons, scan_start, normalizeNat_eq_encode_decode, hn, ih]

private theorem capacity_iff {w u : List Bool} {r : List Row} {l : List ℕ}
    (hw : bitDecode w = some r) (hu : bitDecode u = some l) :
    countCheck false (starts w) ([true] ++ frameMarks u) = true ↔
      ∀ k, (r.map Prod.fst).count k ≤ l.length := by
  rw [decode_list_nat] at hu
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp hu
  rw [starts_decode hw, blocks_decode_sound hb, frameMarks_frames, countCheck,
    undelimitBlocks_flatten_delimit]
  have hinj : Function.Injective encodeNat := Function.LeftInverse.injective decode_encodeNat
  simp only [List.all_eq_true, List.length_append, List.length_replicate, List.length_map,
    List.length_cons, List.length_nil, beq_iff_eq, decide_eq_false_iff_not, not_le]
  constructor
  · intro h k
    by_cases hk : k ∈ r.map Prod.fst
    · have ht := h (encodeNat k) (List.mem_map_of_mem hk)
      rw [List.count_map_of_injective _ _ hinj] at ht
      omega
    · rw [List.count_eq_zero_of_not_mem hk]
      exact Nat.zero_le _
  · intro h a ha
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp ha
    rw [List.count_map_of_injective _ _ hinj]
    have := h k
    omega

/-! ### Verification on arbitrary input and certificate strings -/

private abbrev Bits := List Bool

private def jobOK (d a t : Bits) : Bool :=
  decide (0 < decodeNat (firstFrame a)) &&
  !decide (decodeNat (firstFrame t) < decodeNat (afterFrame a)) &&
  decide (decodeNat (firstFrame t) + decodeNat (firstFrame a) = decodeNat (afterFrame t)) &&
  !decide (decodeNat d < decodeNat (afterFrame t))

private def apart (a b : Bits) : Bool :=
  !decide (decodeNat (firstFrame a) < decodeNat (firstFrame b)) ||
  !decide (decodeNat (firstFrame b) < decodeNat (afterFrame a))

private def check (x w : Bits) : Bool :=
  let b := firstFrame x
  let jobs := firstFrame (afterFrame x)
  let d := afterFrame (afterFrame x)
  let u := firstFrame w
  let rows := afterFrame w
  decide (0 < decodeNat b) && frameLt b jobs && decide (0 < decodeNat d) &&
    all2 jobOK d jobs rows && allF (fun r a => allF apart a r) rows rows &&
    frameCountEq b u && countCheck false (starts rows) ([true] ++ frameMarks u)

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := Instance) q.1).isSome && (bitDecode (α := Certificate) q.2).isSome &&
    check q.1 q.2

private theorem fields {x : Bits} {a : Row} (h : bitDecode x = some a) :
    decodeNat (firstFrame x) = a.1 ∧ decodeNat (afterFrame x) = a.2 := by
  obtain ⟨p, q⟩ := a
  exact ⟨Option.some.inj (decode_pair_fields h).1, Option.some.inj (decode_pair_fields h).2⟩

private theorem verify_iff {x w : Bits} {i : Instance} {l : List ℕ} {r : List Row}
    (hx : bitDecode x = some i) (hw : bitDecode w = some (l, r)) :
    verify (x, w) = true ↔ Valid i r ∧ l.length = i.1 := by
  obtain ⟨b, jobs, d⟩ := i
  obtain ⟨hb, hrest⟩ := decode_pair_fields hx
  obtain ⟨hj, hd⟩ := decode_pair_fields hrest
  obtain ⟨hu, hr⟩ := decode_pair_fields hw
  have hb' : decodeNat (firstFrame x) = b := Option.some.inj hb
  have hd' : decodeNat (afterFrame (afterFrame x)) = d := Option.some.inj hd
  have hlocal := all2_decode (P := jobOK) (c := afterFrame (afterFrame x))
    (Q := fun a t => decide (0 < a.1) && !decide (t.1 < a.2) &&
      decide (t.1 + a.1 = t.2) && !decide (d < t.2)) hj hr (by
        intro y z a t hy hz
        simp only [jobOK, (fields hy).1, (fields hy).2, (fields hz).1, (fields hz).2, hd'])
  have hpairs := allF_decode (P := fun rs a => allF apart a rs) (c := afterFrame w)
    (Q := fun a => r.all fun t => !decide (a.1 < t.1) || !decide (t.1 < a.2)) hr (by
      intro y a hy
      apply allF_decode hr
      intro z t hz
      simp only [apart, (fields hy).1, (fields hy).2, (fields hz).1])
  simp only [verify, hx, hw, Option.isSome_some, check, frameLt_decode hj, hlocal, hpairs,
    frameCountEq_decode hu, hb', hd', Bool.and_eq_true, capacity_iff hr hu,
    decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    Bool.or_eq_true, ← imp_iff_not_or, Valid, numJobs, and_assoc]
  simp only [not_lt]
  by_cases he : l.length = b
  · rw [he]
    tauto
  · tauto

/-! ### Polynomial time -/

open Cslib.Complexity.Karp in
/-- Test the sum in a row by selecting both inputs in a two-item SUBSET-SUM instance. -/
private theorem polySum {a b c : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b)
    (hc : IsPolyTime c) :
    IsPolyTime fun s => decide (decodeNat (a s) + decodeNat (b s) = decodeNat (c s)) := by
  have hn := NormalizeMachine.isPolyTime_normalizeNat
  have he : IsPolyTime fun s => encodeSS [decodeNat (a s), decodeNat (b s)] (decodeNat (c s)) := by
    simpa only [encodeSS, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      Function.comp_apply, normalizeNat_eq_encode_decode] using
      polyPack (hc.comp hn) (polyPack (ha.comp hn) ((hb.comp hn).comp polyDelimit))
  convert (polyPair he (polyConst [true, true])).comp isPolyTime_ssCheck using 1
  funext s
  rw [Bool.eq_iff_iff]
  simp [SSVerify.ssCheck_encode, SSVerify.pick]

private theorem polyCheck {x w : Bits → Bits} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun s => check (x s) (w s) := by
  have hf := polyFirstFrame
  have ha := polyAfterFrame
  have zero := polyConst []
  have hjob : IsPolyTime fun s => jobOK (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := by
    have hp := (ha.comp hf).comp hf
    have hr := (ha.comp hf).comp ha
    have ht := (ha.comp ha).comp hf
    have he := (ha.comp ha).comp ha
    exact combine Bool.and (combine Bool.and (combine Bool.and (polyNatLt zero hp)
      (polyNotB (polyNatLt ht hr))) (polySum ht hp he)) (polyNotB (polyNatLt hf he))
  have hpair : IsPolyTime fun s => apart (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNotB (polyNatLt (hf.comp hf) (ha.comp hf)))
      (polyNotB (polyNatLt (ha.comp hf) (hf.comp ha)))
  have hrow : IsPolyTime fun s => allF apart (afterFrame s) (firstFrame s) :=
    polyAllF hpair ha hf
  have hb := hx.comp hf
  have hj := (hx.comp ha).comp hf
  have hd := (hx.comp ha).comp ha
  have hu := hw.comp hf
  have hr := hw.comp ha
  have hbase := combine Bool.and (combine Bool.and (polyNatLt zero hb) (polyFrameLt hb hj))
    (polyNatLt zero hd)
  have hrows := combine Bool.and (combine Bool.and hbase (polyAll2 hjob hd hj hr))
    (polyAllF (P := fun r a => allF apart a r) hrow hr hr)
  have hs := hr.comp (polyFrameMap startStep (fun _ => []) (some (false, true)))
  have hm := polyAppend (polyConst [true]) (hu.comp (polyScan marksStep (fun _ => []) false))
  exact combine Bool.and (combine Bool.and hrows (polyFrameCountEq hb hu))
    ((polyPair hs hm).comp (isPolyTime_countCheck false))

private theorem polyVerify : IsPolyTime verify := by
  have hp := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hi : PolyDecodable Instance := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod (polyDecodable_list hp) polyDecodable_nat)
  have hc : PolyDecodable Certificate := polyDecodable_prod (polyDecodable_list polyDecodable_nat)
    (polyDecodable_list hp)
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  refine polyFromRaw (combine Bool.and (combine Bool.and (hi _ hx) (hc _ hw))
    (polyCheck hx hw)) ?_
  rintro ⟨x, w⟩
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

/-! ### Quadratic certificate length -/

private theorem rows_length (r : List Row) (d : ℕ) (h : ∀ a ∈ r, a.1 ≤ a.2 ∧ a.2 ≤ d) :
    (bitEncode r).length ≤ r.length * (6 * d.size + 3) := by
  induction r with
  | nil => exact Nat.zero_le _
  | cons a r ih =>
    obtain ⟨ha, hb⟩ := h a List.mem_cons_self
    have ht := Nat.size_le_size (ha.trans hb)
    have he := Nat.size_le_size hb
    have hr := ih fun b hmem => h b (List.mem_cons_of_mem _ hmem)
    change (delimit (delimit (bitEncode a.1) ++ bitEncode a.2) ++ bitEncode r).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
      List.length_cons, Nat.add_mul]
    omega

private theorem short {x : Bits} {i : Instance} (hx : bitDecode x = some i)
    {f : Fin (numJobs i) → Row} (hv : Valid i (List.ofFn f)) :
    (bitEncode (List.replicate i.1 (0 : ℕ), List.ofFn f)).length ≤ 12 * (x.length + 1) ^ 2 := by
  obtain ⟨hw, hj, _, _⟩ := (valid_rows i f).mp hv
  have hn : numJobs i ≤ x.length := decoded_middle_list_length_le hx
  have hb := hw.2.1.trans_le hn
  have hd : i.2.2.size ≤ x.length + 1 := by
    have hh : decodeNat (afterFrame (afterFrame x)) = i.2.2 :=
      Option.some.inj (decode_pair_fields (decode_pair_fields hx).2).2
    rw [← hh, ← BinaryNatEncoding.length_encodeNat, ← normalizeNat_eq_encode_decode]
    exact (length_normalizeNat_le _).trans (Nat.add_le_add_right
      ((length_afterFrame_le _).trans (length_afterFrame_le x)) _)
  have hu := list_nat_encode_length_le (List.replicate i.1 0) 0 (by simp)
  simp only [List.length_replicate, Nat.mul_zero, Nat.zero_add, Nat.mul_one] at hu
  have hr := rows_length (List.ofFn f) i.2.2 (by
    intro a ha
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    obtain ⟨_, he, hl⟩ := hj j
    exact ⟨by omega, hl⟩)
  rw [List.length_ofFn] at hr
  have hbound := hr.trans (Nat.mul_le_mul hn (Nat.add_le_add_right (Nat.mul_le_mul_left 6 hd) 3))
  change (delimit (bitEncode (List.replicate i.1 (0 : ℕ))) ++ bitEncode (List.ofFn f)).length ≤ _
  rw [List.length_append, length_delimit]
  nlinarith

/-- **BOUNDED PARALLEL-BATCHING MAKESPAN WITH RELEASE DATES (`1|p-batch;r_i;b<n|C_max`) belongs to
NP.** A yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem boundedParallelBatchingReleaseMakespan_mem_NP :
    boundedParallelBatchingReleaseMakespanDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 12 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Instance) x with
  | none => simp [boundedParallelBatchingReleaseMakespanDec, hx, verify]
  | some i =>
    simp only [boundedParallelBatchingReleaseMakespanDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hs⟩
      obtain ⟨f, hf⟩ := complete hw hs
      refine ⟨bitEncode (List.replicate i.1 (0 : ℕ), List.ofFn f), ?_, ?_⟩
      · simpa using short hx hf
      · exact (verify_iff hx (bitDecode_bitEncode _)).mpr ⟨hf, List.length_replicate⟩
    · rintro ⟨w, _, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some c => exact sound ((verify_iff hx hw).mp hv).1

end MetaMathlibExt.Complexity.NPComplete.BoundedParallelBatchingReleaseMakespan
