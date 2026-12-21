/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TotalLateWorkDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn

/-!
# Single-machine total late work belongs to NP

A row for each job gives its start and finish, an allowance `v` for its late work and
`d + v`, and the number and total allowance of jobs from this row onwards. Consecutive
rows certify the suffix sums by addition. The suffix counts distinguish even identical
jobs in the pairwise non-overlap check. The allowance suffices exactly when it covers the
whole processing time or the job finishes by `d + v`, so the verifier needs no subtraction.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TotalLateWork

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open SequencingToMinimizeWeightedTardiness (IsOneProcessorSchedule)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

/-! ### Removing idle time, reserving one tick even for a zero-length job -/

private theorem compact {n : ℕ} {p σ : Fin n → ℕ} (h : IsOneProcessorSchedule p σ) :
    ∃ τ, IsOneProcessorSchedule p τ ∧ (∀ j, τ j ≤ σ j) ∧
      ∀ j, τ j ≤ ∑ k, max 1 (p k) := by
  let f (k : Fin n) := max 1 (p k)
  let before (j : Fin n) := Finset.univ.filter fun k => σ k < σ j
  let τ (j : Fin n) := (before j).sum f
  have step {a b : Fin n} (hab : σ a < σ b) : τ a + f a ≤ τ b := by
    have ha : a ∉ before a := by simp [before]
    rw [show τ a + f a = (insert a (before a)).sum f by
      rw [Finset.sum_insert ha, add_comm]]
    apply Finset.sum_le_sum_of_subset
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · simp [before, hab]
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        lt_trans (Finset.mem_filter.mp hk).2 hab⟩
  have strict {a b : Fin n} (hab : σ a < σ b) : τ a < τ b := by
    have := step hab
    unfold f at this
    omega
  refine ⟨τ, ⟨?_, ?_⟩, ?_, fun j => Finset.sum_le_sum_of_subset (Finset.subset_univ _)⟩
  · intro a b he
    exact h.1 (le_antisymm (le_of_not_gt fun hl => (strict hl).ne he.symm)
      (le_of_not_gt fun hl => (strict hl).ne he))
  · intro b a hab
    have hl : σ a < σ b := lt_of_not_ge fun hba => by
      rcases hba.eq_or_lt with he | hl
      · exact hab.ne (congrArg τ (h.1 he.symm))
      · exact (strict hl).not_ge hab.le
    exact (Nat.add_le_add_left (le_max_right 1 (p a)) _).trans (step hl)
  · suffices ∀ s : Finset (Fin n), ∀ j, (∀ k ∈ s, σ k < σ j) → s.sum f ≤ σ j from
      fun j => this (before j) j fun _ hk => (Finset.mem_filter.mp hk).2
    intro s
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      intro j hj
      by_cases hs : s.Nonempty
      · obtain ⟨a, ha, hm⟩ := s.exists_max_image σ hs
        have he := ih (s.erase a) (Finset.erase_ssubset ha) a fun k hk =>
          (hm k (Finset.mem_erase.mp hk).2).lt_of_ne (fun eq => (Finset.mem_erase.mp hk).1 (h.1 eq))
        rw [← Finset.sum_erase_add s f ha]
        have := h.2 j a (hj a ha)
        have := hj a ha
        unfold f at *
        omega
      · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

/-! ### The decoded verifier -/

private abbrev Row := (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)

private def stop : Row := ((0, 0), (0, 0), (0, 0))

private def fits (K : ℕ) (job : ℕ × ℕ) (r : Row) : Bool :=
  decide (r.1.1 + job.1 = r.1.2) && decide (job.2 + r.2.1.1 = r.2.1.2) &&
    (!decide (r.2.1.1 < job.1) || !decide (r.2.1.2 < r.1.2)) && !decide (K < r.2.2.2)

private def link (r t : Row) : Bool :=
  decide (t.2.2.1 + 1 = r.2.2.1) && decide (r.2.1.1 + t.2.2.2 = r.2.2.2)

private def apart (r t : Row) : Bool :=
  decide (r.2.2.1 = t.2.2.1) ||
    (decide (r.1.1 < t.1.1) && !decide (t.1.1 < r.1.2)) ||
    (decide (t.1.1 < r.1.1) && !decide (r.1.1 < t.1.2))

private def chain (rs : List Row) : Bool :=
  (rs.zip (rs ++ [stop]).tail).all fun q => link q.1 q.2

private def check (i : TotalLateWorkInstance) (rs : List Row) : Bool :=
  decide (i.1.length = rs.length) && (i.1.zip rs).all (fun q => fits i.2 q.1 q.2) &&
    chain rs && rs.all fun r => rs.all (apart r)

private def stamp {n : ℕ} (v : Fin n → ℕ) (j : Fin n) : ℕ × ℕ :=
  (n - j.val, ∑ k, if j ≤ k then v k else 0)

private theorem head_stamp {n : ℕ} (r : Fin n → Row)
    (h : ∀ j, (r j).2.2 = stamp (fun k => (r k).2.1.1) j) :
    ((List.ofFn r).headD stop).2.2 = (n, ∑ k, (r k).2.1.1) := by
  cases n with
  | zero => simp [stop]
  | succ n => simp [List.ofFn_succ, h, stamp]

private theorem chain_iff {n : ℕ} (r : Fin n → Row) :
    chain (List.ofFn r) = true ↔ ∀ j, (r j).2.2 = stamp (fun k => (r k).2.1.1) j := by
  have cons (a : Row) (l : List Row) :
      chain (a :: l) = (link a (l.headD stop) && chain l) := by
    cases l <;> rfl
  induction n with
  | zero => simp [chain]
  | succ n ih =>
    let t (j : Fin n) := r j.succ
    have tail (j : Fin n) : stamp (fun k => (r k).2.1.1) j.succ =
        stamp (fun k => (t k).2.1.1) j := by
      simp [stamp, Fin.sum_univ_succ, t]
    rw [List.ofFn_succ, cons, Bool.and_eq_true_iff, Fin.forall_fin_succ]
    simp only [tail]
    refine (and_congr_right fun _ => ih t).trans (and_congr_left fun ht => ?_)
    change link (r 0) ((List.ofFn t).headD stop) = true ↔ _
    simp only [link, Bool.and_eq_true, decide_eq_true_eq]
    rw [head_stamp t ht]
    simp [stamp, Fin.sum_univ_succ, t, Prod.ext_iff, eq_comm]

private theorem check_iff (i : TotalLateWorkInstance) (r : Job i → Row) :
    check i (List.ofFn r) = true ↔
      (∀ j, fits i.2 (i.1.get j) (r j) = true) ∧
      (∀ j, (r j).2.2 = stamp (fun k => (r k).2.1.1) j) ∧
      ∀ j k, apart (r j) (r k) = true := by
  have zip {n : ℕ} (a : Fin n → ℕ × ℕ) (b : Fin n → Row) :
      ((List.ofFn a).zip (List.ofFn b)).all (fun q => fits i.2 q.1 q.2) = true ↔
        ∀ j, fits i.2 (a j) (b j) = true := by
    induction n with
    | zero => simp
    | succ n ih => simp only [List.ofFn_succ, List.zip_cons_cons, List.all_cons,
        Bool.and_eq_true, ih, Fin.forall_fin_succ]
  have hz := zip i.1.get r
  rw [List.ofFn_get] at hz
  simp only [check, List.length_ofFn, decide_true, Bool.true_and, Bool.and_eq_true, hz,
    chain_iff, List.all_eq_true, List.mem_ofFn, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_, ?_⟩
  · exact fun h j k => h _ ⟨j, rfl⟩ _ ⟨k, rfl⟩
  · rintro h _ ⟨j, rfl⟩ _ ⟨k, rfl⟩
    exact h j k

private theorem sound {i : TotalLateWorkInstance} {rs : List Row} (h : check i rs = true) :
    TotalLateWorkFeasible i := by
  have hl := of_decide_eq_true (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1).1
  let r (j : Job i) := rs.get (Fin.cast hl j)
  have hr : List.ofFn r = rs := (List.ofFn_congr hl.symm rs.get).symm.trans (List.ofFn_get _)
  rw [← hr, check_iff] at h
  obtain ⟨hf, hs, ha⟩ := h
  let v (j : Job i) := (r j).2.1.1
  simp only [fits, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt] at hf
  simp only [apart, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, hs, stamp] at ha
  refine ⟨fun j => (r j).1.1, ⟨?_, ?_⟩, ?_⟩
  · intro j k he
    change (r j).1.1 = (r k).1.1 at he
    have := ha j k
    omega
  · intro j k hk
    change (r k).1.1 < (r j).1.1 at hk
    change (r k).1.1 + processingTime i k ≤ (r j).1.1
    have := ha j k
    have := hf k
    have hne : j ≠ k := by rintro rfl; omega
    unfold processingTime
    omega
  · refine (Finset.sum_le_sum (g := v) ?_).trans ?_
    · intro j _
      have := hf j
      change lateWork i j ((r j).1.1 + processingTime i j) ≤ v j
      unfold v lateWork processingTime dueDate
      omega
    · by_cases hn : 0 < i.1.length
      · let j : Job i := ⟨0, hn⟩
        have hb := (hf j).2
        have hj (k : Job i) : j ≤ k := Nat.zero_le _
        rw [hs] at hb
        simpa only [stamp, hj, ite_true] using hb
      · have : IsEmpty (Job i) := ⟨fun j => hn (Nat.zero_lt_of_lt j.isLt)⟩
        simp

private def cost (i : TotalLateWorkInstance) (σ : Job i → ℕ) (j : Job i) : ℕ :=
  lateWork i j (σ j + processingTime i j)

private def row (i : TotalLateWorkInstance) (σ : Job i → ℕ) (j : Job i) : Row :=
  ((σ j, σ j + processingTime i j), (cost i σ j, dueDate i j + cost i σ j), stamp (cost i σ) j)

private theorem suffix_le {n : ℕ} (v : Fin n → ℕ) (j : Fin n) :
    (stamp v j).2 ≤ ∑ k, v k := by
  simp only [stamp]
  apply Finset.sum_le_sum
  intro k _
  split <;> omega

private theorem complete {i : TotalLateWorkInstance} (h : TotalLateWorkFeasible i) :
    ∃ τ : Job i → ℕ, (∀ j, τ j ≤ ∑ k, max 1 (processingTime i k)) ∧
      check i (List.ofFn (row i τ)) = true := by
  obtain ⟨σ, hσ, hK⟩ := h
  obtain ⟨τ, hτ, he, hb⟩ := compact hσ
  have hsum : ∑ j, cost i τ j ≤ i.2 := by
    refine le_trans (Finset.sum_le_sum ?_) hK
    intro j _
    have := he j
    unfold cost lateWork
    omega
  refine ⟨τ, hb, (check_iff _ _).2 ⟨?_, fun j => rfl, ?_⟩⟩
  · intro j
    have := (suffix_le (cost i τ) j).trans hsum
    simp only [fits, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
    simp only [row]
    refine ⟨⟨⟨rfl, rfl⟩, ?_⟩, this⟩
    unfold cost lateWork processingTime dueDate
    omega
  · intro j k
    simp only [apart, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
    simp only [row]
    rcases lt_trichotomy (τ j) (τ k) with h | h | h
    · exact Or.inl (Or.inr ⟨h, hτ.2 k j h⟩)
    · rw [hτ.1 h]; exact Or.inl (Or.inl rfl)
    · exact Or.inr ⟨h, hτ.2 j k h⟩

/-! ### Checking raw frames -/

private abbrev Bits := List Bool

private def readPair (b : Bits) := (decodeNat (firstFrame b), decodeNat (afterFrame b))

private def readRow (b : Bits) : Row :=
  (readPair (firstFrame b), readPair (firstFrame (afterFrame b)),
    readPair (afterFrame (afterFrame b)))

private theorem readPair_eq {b : Bits} {p : ℕ × ℕ} (h : bitDecode b = some p) :
    readPair b = p := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h
  exact Prod.ext (Option.some.inj h₁) (Option.some.inj h₂)

private theorem readRow_eq {b : Bits} {r : Row} (h : bitDecode b = some r) : readRow b = r := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h
  obtain ⟨h₃, h₄⟩ := decode_pair_fields h₂
  exact Prod.ext (readPair_eq h₁) (Prod.ext (readPair_eq h₃) (readPair_eq h₄))

-- The right-hand stream for the adjacency check drops the first row after padding.
-- This leaves two empty streams when there are no jobs.
private theorem shift_decode {w : Bits} {rs : List Row} (hw : bitDecode w = some rs) :
    bitDecode (afterFrame (w ++ bitEncode [stop])) = some (rs ++ [stop]).tail := by
  change (undelimitBlocks w).bind (List.mapM bitDecode) = _ at hw
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hw
  rw [blocks_decode_sound hb]
  have app {l : List Bits} {ts : List Row}
      (ht : List.Forall₂ (fun b r => bitDecode b = some r) l ts) :
      bitDecode ((l.map delimit).flatten ++ bitEncode [stop]) = some (ts ++ [stop]) := by
    induction ht with
    | nil => exact bitDecode_bitEncode [stop]
    | cons hd _ ih =>
      simp only [List.map_cons, List.flatten_cons, List.append_assoc, decode_list_delimit,
        hd, ih, Option.bind_some, Option.map_some, List.cons_append]
  cases List.mapM_eq_some_iff_forall₂.mp hm with
  | nil => rfl
  | cons _ ht =>
    simp only [List.map_cons, List.flatten_cons, List.append_assoc, afterFrame_delimit,
      List.cons_append, List.tail_cons]
    exact app ht

private def raw (x w : Bits) : Bool :=
  all2 (fun k p r => fits (decodeNat k) (readPair p) (readRow r))
      (afterFrame x) (firstFrame x) w &&
    all2 (fun _ a b => link (readRow a) (readRow b)) [] w
      (afterFrame (w ++ bitEncode [stop])) &&
    allF (fun rows a => allF (fun b c => apart (readRow b) (readRow c)) a rows) w w

private theorem raw_eq {x w : Bits} {i : TotalLateWorkInstance} {rs : List Row}
    (hx : bitDecode x = some i) (hw : bitDecode w = some rs) : raw x w = check i rs := by
  obtain ⟨hj, hk⟩ := decode_pair_fields hx
  have he : decodeNat (afterFrame x) = i.2 := Option.some.inj hk
  unfold raw check chain
  rw [all2_decode (Q := fits i.2) hj hw (by
        intro _ _ _ _ hp hr
        rw [he, readPair_eq hp, readRow_eq hr]),
    all2_decode (Q := link) hw (shift_decode hw) (by
        intro _ _ _ _ ha hb
        rw [readRow_eq ha, readRow_eq hb]),
    allF_decode (Q := fun r => rs.all (apart r)) hw (by
        intro _ _ ha
        apply allF_decode hw
        intro _ _ hb
        rw [readRow_eq ha, readRow_eq hb])]
  simp

private def verify (q : Bits × Bits) : Bool :=
  match bitDecode q.1, bitDecode q.2 with
  | some i, some rs => check i rs
  | _, _ => false

/-! ### Polynomial time on arbitrary inputs -/

-- Use the public SUBSET-SUM verifier on two normalized addends, selecting both.
private theorem polySum {a b c : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b)
    (hc : IsPolyTime c) :
    IsPolyTime fun s => decide (decodeNat (a s) + decodeNat (b s) = decodeNat (c s)) := by
  open Cslib.Complexity Karp FramedCNF in
    have hn := NormalizeMachine.isPolyTime_normalizeNat
    have hs := polyPack (hc.comp hn)
      (polyPack (ha.comp hn) ((hb.comp hn).comp StreamScan.polyDelimit))
    have hp := (StreamScan.polyPair hs (polyConst [true, true])).comp isPolyTime_ssCheck
    convert hp using 1
    funext s
    change _ = SSVerify.ssCheck (delimit (normalizeNat (c s)) ++
      (delimit (normalizeNat (a s)) ++ delimit (normalizeNat (b s)))) [true, true]
    have he : delimit (normalizeNat (c s)) ++
        (delimit (normalizeNat (a s)) ++ delimit (normalizeNat (b s))) =
        encodeSS [decodeNat (a s), decodeNat (b s)] (decodeNat (c s)) := by
      simp [encodeSS, normalizeNat_eq_encode_decode]
    rw [he, Bool.eq_iff_iff, SSVerify.ssCheck_encode]
    simp [SSVerify.pick]

private theorem polyRaw {X W : Bits → Bits} (hx : IsPolyTime X) (hw : IsPolyTime W) :
    IsPolyTime fun s => raw (X s) (W s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have p := a.comp f
  have q := a.comp a
  have s := (q.comp f).comp f
  have e := (q.comp f).comp a
  have v := ((q.comp a).comp f).comp f
  have d := ((q.comp a).comp f).comp a
  have n := ((q.comp a).comp a).comp f
  have t := ((q.comp a).comp a).comp a
  have hj : IsPolyTime fun z => fits (decodeNat (firstFrame z))
      (readPair (firstFrame (afterFrame z))) (readRow (afterFrame (afterFrame z))) :=
    combine Bool.and (combine Bool.and (combine Bool.and (polySum s (p.comp f) e)
      (polySum (p.comp a) v d)) (combine Bool.or (polyNotB (polyNatLt v (p.comp f)))
        (polyNotB (polyNatLt d e)))) (polyNotB (polyNatLt f t))
  have hl : IsPolyTime fun z => link (readRow (firstFrame (afterFrame z)))
      (readRow (afterFrame (afterFrame z))) :=
    combine Bool.and (polySum n (polyConst (encodeNat 1)) (((p.comp a).comp a).comp f))
      (polySum (((p.comp a).comp f).comp f) t (((p.comp a).comp a).comp a))
  have x := (f.comp f).comp f
  have y := (a.comp f).comp f
  have hb : IsPolyTime fun z => apart (readRow (firstFrame z)) (readRow (afterFrame z)) :=
    combine Bool.or (combine Bool.or
      (polyNatEq (((f.comp a).comp a).comp f) (((a.comp a).comp a).comp f))
      (combine Bool.and (polyNatLt x y) (polyNotB (polyNatLt y ((f.comp f).comp a)))))
      (combine Bool.and (polyNatLt y x) (polyNotB (polyNatLt x ((a.comp f).comp a))))
  have hall := polyAllF (P := fun b c => apart (readRow b) (readRow c)) hb a f
  exact combine Bool.and (combine Bool.and
    (polyAll2 (P := fun k b c => fits (decodeNat k) (readPair b) (readRow c)) hj
      (hx.comp a) (hx.comp f) hw)
    (polyAll2 (P := fun _ b c => link (readRow b) (readRow c)) hl (polyConst []) hw
      ((StreamScan.polyAppend hw (polyConst (bitEncode [stop]))).comp a)))
    (polyAllF (P := fun rows b => allF (fun u w => apart (readRow u) (readRow w)) b rows)
      hall hw hw)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have pair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have inst : PolyDecodable TotalLateWorkInstance :=
    polyDecodable_prod (polyDecodable_list pair) polyDecodable_nat
  have cert : PolyDecodable (List Row) :=
    polyDecodable_list (polyDecodable_prod pair (polyDecodable_prod pair pair))
  refine polyFromRaw (combine Bool.and (combine Bool.and (inst _ hx) (cert _ hw))
    (polyRaw hx hw)) ?_
  rintro ⟨x, w⟩
  rw [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]
  cases hi : bitDecode (α := TotalLateWorkInstance) x <;>
    cases hr : bitDecode (α := List Row) w <;> simp [*, raw_eq]

/-! ### A quadratic length bound for the constructed witness -/

private theorem job_bound {x : Bits} {i : TotalLateWorkInstance} (hx : bitDecode x = some i)
    (j : Job i) : max (processingTime i j) (dueDate i j) < 2 ^ (x.length + 2) := by
  open Cslib.Complexity.FramedCNF in
    have size {b : Bits} {a : ℕ} (h : bitDecode b = some a) : a.size ≤ b.length + 1 := by
      have he : decodeNat b = a := Option.some.inj h
      rw [← he, ← BinaryNatEncoding.length_encodeNat, ← normalizeNat_eq_encode_decode]
      exact length_normalizeNat_le _
    let f (q : ℕ × ℕ) := (max q.1 q.2).size - 1
    have hpair : ∀ b q, bitDecode b = some q → f q ≤ b.length := by
      intro b q hq
      obtain ⟨p, d, rfl, hp, hd⟩ := decoded_pair_parts hq
      have := size hp
      have := size hd
      simp only [f, List.length_append, length_delimit]
      rcases le_total q.1 q.2 with h | h
      · rw [max_eq_right h]; omega
      · rw [max_eq_left h]; omega
    obtain ⟨p, d, he, hp, _⟩ := decoded_pair_parts hx
    have hs := sum_le_of_decode f hpair hp
    have hl := List.le_sum_of_mem (List.mem_map_of_mem (f := f) (i.1.get_mem j))
    have hlen : p.length ≤ x.length := by rw [he, List.length_append, length_delimit]; omega
    apply Nat.size_le.mp
    unfold f at hl hs
    unfold processingTime dueDate
    omega

private theorem row_bound {x : Bits} {i : TotalLateWorkInstance} (hx : bitDecode x = some i)
    {τ : Job i → ℕ} (hb : ∀ j, τ j ≤ ∑ k, max 1 (processingTime i k)) (j : Job i) :
    (bitEncode (row i τ j)).length ≤ 30 * (x.length + 2) + 7 := by
  let B := 2 ^ (x.length + 2)
  have hn := decoded_fst_list_length_le hx
  have hB : x.length + 2 < B := Nat.lt_two_pow_self
  have hp (k : Job i) : max (processingTime i k) (dueDate i k) < B := job_bound hx k
  have hm : (∑ k, max 1 (processingTime i k)) ≤ i.1.length * B := by
    simpa [Job] using Finset.sum_le_card_nsmul Finset.univ
      (fun k => max 1 (processingTime i k)) B (fun k _ => by have := hp k; omega)
  have hc (k : Job i) : cost i τ k ≤ processingTime i k := min_le_left _ _
  have hs : (stamp (cost i τ) j).2 ≤ i.1.length * B := by
    refine (suffix_le _ _).trans ((Finset.sum_le_sum ?_).trans hm)
    exact fun k _ => (hc k).trans (le_max_right _ _)
  have size (a : ℕ) (h : a ≤ i.1.length * B + 2 * B) : a.size ≤ 2 * (x.length + 2) := by
    apply Nat.size_le.mpr
    rw [two_mul, pow_add]
    apply h.trans_lt
    rw [← Nat.add_mul]
    exact Nat.mul_lt_mul_of_pos_right (show i.1.length + 2 < B by omega) (by omega : 0 < B)
  have ht := (hb j).trans hm
  have := hp j
  have := hc j
  have h₁ := size (τ j) (by omega)
  have h₂ := size (τ j + processingTime i j) (by omega)
  have h₃ := size (cost i τ j) (by omega)
  have h₄ := size (dueDate i j + cost i τ j) (by omega)
  have h₅ := size (stamp (cost i τ) j).1 (by simp only [stamp]; omega)
  have h₆ := size (stamp (cost i τ) j).2 (by omega)
  change (delimit (bitEncode (τ j, τ j + processingTime i j)) ++
    (delimit (bitEncode (cost i τ j, dueDate i j + cost i τ j)) ++
      bitEncode (stamp (cost i τ) j))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length]
  omega

private theorem certificate_bound {x : Bits} {i : TotalLateWorkInstance} (hx : bitDecode x = some i)
    {τ : Job i → ℕ} (hb : ∀ j, τ j ≤ ∑ k, max 1 (processingTime i k)) :
    (bitEncode (List.ofFn (row i τ))).length ≤ x.length * (60 * (x.length + 2) + 15) := by
  have bound (l : List Row) (hl : ∀ r ∈ l, (bitEncode r).length ≤ 30 * (x.length + 2) + 7) :
      (bitEncode l).length ≤ l.length * (60 * (x.length + 2) + 15) := by
    induction l with
    | nil => exact Nat.zero_le _
    | cons r l ih =>
      have := hl r (by simp)
      have := ih (fun t ht => hl t (by simp [ht]))
      change (delimit (bitEncode r) ++ bitEncode l).length ≤ _
      rw [List.length_append, length_delimit, List.length_cons, Nat.succ_mul l.length]
      omega
  refine (bound _ ?_).trans (Nat.mul_le_mul_right _ ?_)
  · intro r hr
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
    exact row_bound hx hb j
  · rw [List.length_ofFn]
    exact decoded_fst_list_length_le hx

/-- **SINGLE-MACHINE TOTAL LATE WORK belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem totalLateWork_mem_NP :
    totalLateWorkDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.X * (Polynomial.C 60 * (Polynomial.X + Polynomial.C 2) + Polynomial.C 15),
    verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := TotalLateWorkInstance) x with
  | none => simp [totalLateWorkDec, hx, verify]
  | some i =>
    simp only [totalLateWorkDec, hx, decide_eq_true_eq]
    constructor
    · intro h
      obtain ⟨τ, hb, hc⟩ := complete h
      refine ⟨bitEncode (List.ofFn (row i τ)), ?_, ?_⟩
      · simpa using certificate_bound hx hb
      · simpa only [verify, hx, bitDecode_bitEncode] using hc
    · rintro ⟨w, -, hw⟩
      cases hr : bitDecode (α := List Row) w with
      | none => simp [verify, hx, hr] at hw
      | some rs => exact sound (i := i) (rs := rs) (by simpa only [verify, hx, hr] using hw)

end MetaMathlibExt.Complexity.NPComplete.TotalLateWork
