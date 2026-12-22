/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BoundedParallelBatchingReleaseCompletionDefs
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
import Mathlib.Data.Fintype.EquivFin

/-!
# Bounded parallel batching with release dates and total completion time belongs to NP

Use the common start time as a batch identifier. Each job claims a slot in that batch and
an upper bound on its completion time, shared by all jobs in the batch. A slack witnesses
that even the longest job fits. In input order the certificate also gives suffix sums of
these bounds. They strictly decrease, so two rows with the same sum are the same occurrence,
even when the input contains duplicate jobs. This lets a pairwise check enforce distinct
slots without numbering the jobs.

The verifier uses the frame loops for comparisons within and across rows, and the full mask
of a three-item SUBSET-SUM instance for each addition. No loop runs to a binary time bound.
-/

namespace MetaMathlibExt.Complexity.NPComplete.BoundedParallelBatchingReleaseCompletion

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private abbrev Inst := BoundedParallelBatchingReleaseCompletionInstance

/-- Suffix sum, start, slot, finish and slack, in input order. -/
private abbrev Row := ℕ × ℕ × ℕ × ℕ × ℕ

private def stop : Row := (0, 0, 0, 0, 0)

private def row (w : List Row) (j : ℕ) : Row := w[j]?.getD stop

private def fits (b : ℕ) (job : ℕ × ℕ) (a : Row) : Bool :=
  decide (0 < job.1) && !decide (a.2.1 < job.2) && decide (a.2.2.1 < b) &&
    decide (a.2.1 + (job.1 + a.2.2.2.2) = a.2.2.2.1)

private def compatible (a b : Row) : Bool :=
  (!decide (a.2.1 < b.2.1) || !decide (b.2.1 < a.2.2.2.1)) &&
    (!decide (a.2.1 = b.2.1) || (decide (a.2.2.2.1 = b.2.2.2.1) &&
      (!decide (a.2.2.1 = b.2.2.1) || decide (a.1 = b.1))))

private def Valid (i : Inst) (w : List Row) : Prop :=
  (0 < i.1 ∧ i.1 < numJobs i ∧ 0 < i.2.2) ∧ numJobs i = w.length ∧
  (∀ j : Fin (numJobs i), fits i.1 (i.2.1.get j) (row w j) = true) ∧
  (∀ a ∈ w, ∀ b ∈ w, compatible a b = true) ∧
  (∀ j : Fin (numJobs i), (row w j).1 = (row w j).2.2.2.1 + (row w (j.val + 1)).1) ∧
  (row w 0).1 ≤ i.2.2

private def remaining {n : ℕ} (f : Fin n → ℕ) (k : ℕ) := ∑ j with k ≤ j.val, f j

private theorem remaining_step {n : ℕ} (f : Fin n → ℕ) (j : Fin n) :
    remaining f j = f j + remaining f (j.val + 1) := by
  have he : Finset.univ.filter (fun k : Fin n => j.val ≤ k.val) =
      insert j (Finset.univ.filter fun k : Fin n => j.val + 1 ≤ k.val) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    omega
  unfold remaining
  rw [he, Finset.sum_insert (by simp)]

private theorem remaining_end {n : ℕ} (f : Fin n → ℕ) : remaining f n = 0 := by
  simp [remaining, show ∀ j : Fin n, ¬ n ≤ j.val from fun j => not_le.mpr j.isLt]

private theorem sound {i : Inst} {w : List Row} (h : Valid i w) :
    WellFormed i ∧ BoundedParallelBatchingReleaseCompletionFeasible i := by
  obtain ⟨⟨hb, hn, hk⟩, hl, hj, hp, hs, ht⟩ := h
  let B (j : Fin (numJobs i)) := (row w j).2.1
  let F (j : Fin (numJobs i)) := (row w j).2.2.2.1
  have jobs (j : Fin (numJobs i)) : 0 < proc i j ∧ release i j ≤ B j ∧
      (row w j).2.2.1 < i.1 ∧ B j + proc i j ≤ F j := by
    specialize hj j
    simp only [fits, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq] at hj
    unfold proc release B F
    omega
  have mem (j : Fin (numJobs i)) : row w j ∈ w := by
    simp only [row, List.getElem?_eq_getElem (show j.val < w.length by omega), Option.getD_some]
    exact List.getElem_mem _
  have pairs (j k : Fin (numJobs i)) : (B j < B k → F j ≤ B k) ∧
      (B j = B k → F j = F k ∧ ((row w j).2.2.1 = (row w k).2.2.1 →
        (row w j).1 = (row w k).1)) := by
    have := hp _ (mem j) _ (mem k)
    simp only [compatible, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq] at this
    unfold B F
    omega
  have totals (k : ℕ) (hkn : k ≤ numJobs i) : (row w k).1 = remaining F k := by
    induction hkn using Nat.decreasingInduction with
    | self => rw [remaining_end]; simp [row, hl, stop]
    | of_succ k h ih =>
      exact (hs ⟨k, h⟩).trans ((congrArg (F ⟨k, h⟩ + ·) ih).trans
        (remaining_step F ⟨k, h⟩).symm)
  have lt (j k : Fin (numJobs i)) (hjk : j < k) : (row w k).1 < (row w j).1 := by
    have he := remaining_step F j
    have hle : remaining F k ≤ remaining F (j.val + 1) :=
      Finset.sum_le_sum_of_subset fun _ h => Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, le_trans hjk (Finset.mem_filter.mp h).2⟩
    have := jobs j
    rw [totals _ k.isLt.le, totals _ j.isLt.le]
    omega
  have bound (j : Fin (numJobs i)) : completion (proc i) B id j ≤ F j := by
    change B j + batchLength (proc i) B (B j) ≤ F j
    have hle : batchLength (proc i) B (B j) ≤ F j - B j := by
      apply Finset.sup_le
      intro k h
      have he := (Finset.mem_filter.mp h).2
      have := ((pairs k j).2 he).1
      have := jobs k
      omega
    have := jobs j
    omega
  refine ⟨⟨hb, hn, ?_, hk⟩, B, id, ?_, ?_, fun j => (jobs j).2.1, ?_⟩
  · intro job hm
    obtain ⟨k, h, rfl⟩ := List.mem_iff_getElem.mp hm
    exact (jobs ⟨k, h⟩).1
  · exact fun j k h => (bound j).trans ((pairs j k).1 h)
  · intro k
    apply le_trans _ (Finset.card_range i.1).le
    apply Finset.card_le_card_of_injOn (fun j : Fin (numJobs i) => (row w j).2.2.1)
    · exact fun j _ => Finset.mem_range.mpr (jobs j).2.2.1
    intro j hj k' hk' he
    have eq := (Finset.mem_filter.mp hj).2.trans (Finset.mem_filter.mp hk').2.symm
    have hsum := ((pairs j k').2 eq).2 he
    exact le_antisymm (le_of_not_gt fun h => (lt k' j h).ne hsum)
      (le_of_not_gt fun h => (lt j k' h).ne hsum.symm)
  · rw [totals 0 (Nat.zero_le _)] at ht
    exact (Finset.sum_le_sum fun j _ => bound j).trans (by simpa [remaining] using ht)

/-- Number the jobs of each batch independently, including batches with repeated job data. -/
private theorem slots {n b : ℕ} {B : Fin n → ℕ}
    (h : ∀ k, (Finset.univ.filter (fun j => B j = k)).card ≤ b) :
    ∃ s : Fin n → ℕ, (∀ j, s j < b) ∧ ∀ j k, B j = B k → s j = s k → j = k := by
  let A (u : ℕ) := Finset.univ.filter fun j => B j = u
  let rank (u : ℕ) (j : Fin n) := if hj : j ∈ A u then ((A u).equivFin ⟨j, hj⟩).val else 0
  have mem (j : Fin n) : j ∈ A (B j) := by simp [A]
  refine ⟨fun j => rank (B j) j, fun j => ?_, fun j k he => ?_⟩
  · simp only [rank, dite_eq_left (mem j)]
    exact lt_of_lt_of_le (Fin.isLt _) (h _)
  · have hm : j ∈ A (B k) := he ▸ mem j
    simp only [he, rank, dite_eq_left hm, dite_eq_left (mem k)]
    exact fun hs => congrArg Subtype.val ((A (B k)).equivFin.injective (Fin.ext hs))

private theorem complete {i : Inst} (hi : WellFormed i)
    (hf : BoundedParallelBatchingReleaseCompletionFeasible i) :
    ∃ w, Valid i w ∧ ∀ a ∈ w, a.1 ≤ i.2.2 ∧ a.2.1 ≤ i.2.2 ∧ a.2.2.1 < i.1 ∧
      a.2.2.2.1 ≤ i.2.2 ∧ a.2.2.2.2 ≤ i.2.2 := by
  obtain ⟨B, S, seq, cap, rel, total⟩ := hf
  obtain ⟨s, hslot, hinj⟩ := slots cap
  let F := completion (proc i) B S
  let R (j : Fin (numJobs i)) : Row :=
    (remaining F j, S (B j), s j, F j, batchLength (proc i) B (B j) - proc i j)
  have hrow (j : Fin (numJobs i)) : row (List.ofFn R) j = R j := by
    simp [row]
  have sums (k : ℕ) (h : k ≤ numJobs i) : (row (List.ofFn R) k).1 = remaining F k := by
    rcases h.eq_or_lt with rfl | hlt
    · rw [remaining_end]; simp [row, stop]
    · exact congrArg Prod.fst (hrow ⟨k, hlt⟩)
  have pos (j : Fin (numJobs i)) : 0 < proc i j := hi.2.2.1 _ (List.get_mem _ _)
  have len (j : Fin (numJobs i)) : proc i j ≤ batchLength (proc i) B (B j) :=
    Finset.le_sup (f := proc i) (by simp)
  have earlier (j k : Fin (numJobs i)) (hlt : B j < B k) : S (B j) < S (B k) := by
    have := seq j k hlt
    have := len j
    have := pos j
    omega
  refine ⟨List.ofFn R, ⟨⟨hi.1, hi.2.1, hi.2.2.2⟩, List.length_ofFn.symm, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro j
    rw [hrow]
    simp only [fits, R, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq]
    exact ⟨⟨⟨pos j, not_lt.mpr (rel j)⟩, hslot j⟩, congrArg (S (B j) + ·)
      (Nat.add_sub_of_le (len j))⟩
  · simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff]
    intro j k
    simp only [compatible, R, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq]
    rcases lt_trichotomy (B j) (B k) with h | h | h
    · exact ⟨Or.inr (not_lt.mpr (seq j k h)), Or.inl (earlier j k h).ne⟩
    · refine ⟨Or.inl (by rw [h]; omega), Or.inr ⟨by simp [F, completion, h], ?_⟩⟩
      exact or_iff_not_imp_left.mpr fun hs => by rw [hinj j k h (not_not.mp hs)]
    · exact ⟨Or.inl (earlier k j h).not_gt, Or.inl (earlier k j h).ne'⟩
  · intro j
    rw [hrow, sums _ j.isLt]
    exact remaining_step F j
  · rw [sums 0 (Nat.zero_le _)]
    simpa [remaining, F] using total
  · intro a ha
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    have hrem : remaining F j ≤ i.2.2 :=
      (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans total
    have hF : F j ≤ i.2.2 := (Finset.single_le_sum (f := F) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)).trans total
    refine ⟨hrem, ?_, hslot j, hF, ?_⟩ <;> simp only [R, F, completion] at * <;> omega

/-! ### Reading the certificate on the actual bit strings -/

private abbrev Bits := List Bool

private def unpack (p : Bits) : Row :=
  (decodeNat (firstFrame p), decodeNat (firstFrame (afterFrame p)),
    decodeNat (firstFrame (afterFrame (afterFrame p))),
    decodeNat (firstFrame (afterFrame (afterFrame (afterFrame p)))),
    decodeNat (afterFrame (afterFrame (afterFrame (afterFrame p)))))

private def jobTest (b p a : Bits) : Bool :=
  fits (decodeNat b) (decodeNat (firstFrame p), decodeNat (afterFrame p)) (unpack a)

private def pairTest (a b : Bits) : Bool := compatible (unpack a) (unpack b)

private def sumTest (_c a b : Bits) : Bool :=
  decide ((unpack a).2.2.2.1 + (unpack b).1 = (unpack a).1)

/-- The extra zero row supplies the suffix sum after the last job. -/
private def padded (w : Bits) := w ++ bitEncode [stop]

private def check (x w : Bits) : Bool :=
  let b := firstFrame x
  let jobs := firstFrame (afterFrame x)
  let K := afterFrame (afterFrame x)
  (decide (0 < decodeNat b) && frameLt b jobs && decide (0 < decodeNat K)) &&
    all2 jobTest b jobs w && allF (fun W a => allF pairTest a W) w w &&
    all2 sumTest [] w (afterFrame (padded w)) &&
    !decide (decodeNat K < decodeNat (firstFrame (firstFrame (padded w))))

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := Inst) q.1).isSome && (bitDecode (α := List Row) q.2).isSome && check q.1 q.2

private theorem unpack_eq {p : Bits} {a : Row} (h : bitDecode p = some a) : unpack p = a := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h
  obtain ⟨h₂, h₃⟩ := decode_pair_fields h₂
  obtain ⟨h₃, h₄⟩ := decode_pair_fields h₃
  obtain ⟨h₄, h₅⟩ := decode_pair_fields h₄
  exact Prod.ext (Option.some.inj h₁) (Prod.ext (Option.some.inj h₂) (Prod.ext
    (Option.some.inj h₃) (Prod.ext (Option.some.inj h₄) (Option.some.inj h₅))))

private theorem padded_fields {y : Bits} {w : List Row} (h : bitDecode y = some w) :
    bitDecode (firstFrame (padded y)) = some (row w 0) ∧
    bitDecode (afterFrame (padded y)) = some (w ++ [stop]).tail := by
  change (undelimitBlocks y).bind (List.mapM bitDecode) = some w at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  rw [blocks_decode_sound hb]
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  clear h hb hm
  have aux {ps : List Bits} {as : List Row}
      (hs : List.Forall₂ (fun p a => bitDecode p = some a) ps as) :
      bitDecode (padded (ps.map delimit).flatten) = some (as ++ [stop]) := by
    induction hs with
    | nil => exact bitDecode_bitEncode [stop]
    | cons ha _ ih =>
      simp only [padded, List.map_cons, List.flatten_cons, List.append_assoc,
        decode_list_delimit, ha, Option.bind_some, List.cons_append]
      unfold padded at ih
      rw [ih]
      rfl
  cases hf with
  | nil =>
    change bitDecode (firstFrame (delimit (bitEncode stop) ++ [])) = some stop ∧
      bitDecode (α := List Row) (afterFrame (delimit (bitEncode stop) ++ [])) = some []
    rw [firstFrame_delimit, afterFrame_delimit]
    exact ⟨bitDecode_bitEncode _, rfl⟩
  | cons ha hs =>
    simp only [padded, List.map_cons, List.flatten_cons, List.append_assoc,
      firstFrame_delimit, afterFrame_delimit]
    exact ⟨ha, aux hs⟩

private theorem zip_rows {α : Type} {as : List α} {w : List Row} (hl : as.length = w.length)
    (p : α → Row → Bool) : ((as.zip w).all fun z => p z.1 z.2) = true ↔
      ∀ j : Fin as.length, p (as.get j) (row w j) = true := by
  rw [List.all_eq_true]
  constructor
  · intro h j
    have hj : j.val < (as.zip w).length := by simp [← hl, j.isLt]
    have := h _ (List.getElem_mem hj)
    simpa only [List.getElem_zip, row, List.getElem?_eq_getElem (show j.val < w.length by omega),
      Option.getD_some, List.get_eq_getElem] using this
  · intro h z hz
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hz
    simp only [List.length_zip, lt_min_iff] at hk
    simpa only [List.getElem_zip, row, List.getElem?_eq_getElem hk.2, Option.getD_some,
      List.get_eq_getElem] using h ⟨k, hk.1⟩

private theorem sums_iff (w : List Row) {n : ℕ} (hl : n = w.length) :
    ((w.zip (w ++ [stop]).tail).all fun z =>
      decide (z.1.2.2.2.1 + z.2.1 = z.1.1)) = true ↔
      ∀ j : Fin n, (row w j).1 = (row w j).2.2.2.1 + (row w (j.val + 1)).1 := by
  subst n
  rw [zip_rows (as := w) (w := (w ++ [stop]).tail) (by simp)
    (fun a b => decide (a.2.2.2.1 + b.1 = a.1))]
  apply forall_congr'
  intro j
  have hn : row (w ++ [stop]).tail j = row w (j.val + 1) := by
    simp only [row, List.getElem?_tail, List.getElem?_append]
    split
    · rfl
    · rw [show j.val + 1 = w.length by omega]
      simp
  rw [hn, decide_eq_true_eq, eq_comm]
  simp [row]

private theorem check_iff {x y : Bits} {i : Inst} {w : List Row}
    (hx : bitDecode x = some i) (hy : bitDecode y = some w) : check x y = true ↔ Valid i w := by
  obtain ⟨hb, hrest⟩ := decode_pair_fields hx
  obtain ⟨hj, hk⟩ := decode_pair_fields hrest
  have hb' : decodeNat (firstFrame x) = i.1 := Option.some.inj hb
  have hk' : decodeNat (afterFrame (afterFrame x)) = i.2.2 := Option.some.inj hk
  obtain ⟨hh, ht⟩ := padded_fields hy
  have hh' : decodeNat (firstFrame (firstFrame (padded y))) = (row w 0).1 :=
    Option.some.inj (decode_pair_fields hh).1
  have jobs := all2_decode (P := jobTest) (Q := fits i.1) (c := firstFrame x) hj hy
    (by
      intro p q a b hp hq
      obtain ⟨hu, hv⟩ := decode_pair_fields hp
      unfold jobTest
      rw [hb', unpack_eq hq, show decodeNat (firstFrame p) = a.1 from Option.some.inj hu,
        show decodeNat (afterFrame p) = a.2 from Option.some.inj hv])
  have pairs := allF_decode (P := fun W a => allF pairTest a W)
    (Q := fun a => w.all (compatible a)) (c := y) hy (by
      intro p a hp
      exact allF_decode hy fun q b hq => by simp only [pairTest, unpack_eq hp, unpack_eq hq])
  have sums := all2_decode (P := sumTest) (Q := fun a b => decide (a.2.2.2.1 + b.1 = a.1))
    (c := []) hy ht (by intro p q a b hp hq; simp only [sumTest, unpack_eq hp, unpack_eq hq])
  simp only [check, frameLt_decode hj, hb', hk', hh', jobs, pairs, sums, List.length_tail,
    List.length_append, List.length_cons, List.length_nil, Nat.zero_add, Nat.add_sub_cancel,
    Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, not_lt,
    Valid, numJobs]
  by_cases hl : i.2.1.length = w.length
  · rw [zip_rows hl (fits i.1), sums_iff w hl]
    simp only [hl, List.all_eq_true, and_assoc, true_and]
  · simp [hl]

/-! ### Polynomial running time -/

open Cslib.Complexity FramedCNF Karp PolynomialEncoding.StreamScan in
/-- Test the length of a padded job, or a suffix sum with zero padding, by selecting all
three summands. Normalisation is necessary even for successfully decoded naturals. -/
private theorem polySum3 {a b c d : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b)
    (hc : IsPolyTime c) (hd : IsPolyTime d) : IsPolyTime fun s =>
      decide (decodeNat (a s) + (decodeNat (b s) + decodeNat (c s)) = decodeNat (d s)) := by
  have norm := NormalizeMachine.isPolyTime_normalizeNat
  have input := polyPack (hd.comp norm) (polyPack (ha.comp norm)
    (polyPack (hb.comp norm) ((hc.comp norm).comp polyDelimit)))
  have test := (polyPair input (polyConst [true, true, true])).comp isPolyTime_ssCheck
  convert test using 2 with s
  simp only [Function.comp_apply, normalizeNat_eq_encode_decode]
  rw [Bool.eq_iff_iff]
  simpa [encodeSS, SSVerify.pick] using (SSVerify.ssCheck_encode
    [decodeNat (a s), decodeNat (b s), decodeNat (c s)] (decodeNat (d s))
    [true, true, true]).symm

private theorem polyCheck {x w : Bits → Bits} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun s => check (x s) (w s) := by
  have f := polyFirstFrame
  have t := polyAfterFrame
  have z := polyConst []
  have b := hx.comp f
  have jobs := (hx.comp t).comp f
  have K := (hx.comp t).comp t
  have head := combine Bool.and (combine Bool.and (polyNatLt z b) (polyFrameLt b jobs))
    (polyNatLt z K)
  -- In a two-list loop the arguments are a context and the two current frames.
  have p := t.comp f
  have a := t.comp t
  have start := (a.comp t).comp f
  have slot := ((a.comp t).comp t).comp f
  have last := ((a.comp t).comp t).comp t
  have job : IsPolyTime fun s => jobTest (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.and (combine Bool.and (combine Bool.and (polyNatLt z (p.comp f))
      (polyNotB (polyNatLt start (p.comp t)))) (polyNatLt slot f))
      (polySum3 start (p.comp f) (last.comp t) (last.comp f))
  have step : IsPolyTime fun s => sumTest (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := by
    have h := polySum3 ((((p.comp t).comp t).comp t).comp f) (a.comp f) z (p.comp f)
    simp only [show decodeNat [] = 0 from rfl, Nat.add_zero] at h
    exact h
  -- In the inner pair loop the first frame is the row fixed by the outer loop.
  have u := f.comp t
  have v := t.comp t
  have pair : IsPolyTime fun s => pairTest (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.or (polyNotB (polyNatLt (u.comp f) (v.comp f)))
      (polyNotB (polyNatLt (v.comp f) (((u.comp t).comp t).comp f))))
      (combine Bool.or (polyNotB (polyNatEq (u.comp f) (v.comp f)))
        (combine Bool.and (polyNatEq (((u.comp t).comp t).comp f) (((v.comp t).comp t).comp f))
          (combine Bool.or (polyNotB (polyNatEq ((u.comp t).comp f) ((v.comp t).comp f)))
            (polyNatEq (f.comp f) (t.comp f)))))
  have pairs := polyAllF (P := fun W r => allF pairTest r W) (polyAllF pair t f) hw hw
  have pad := StreamScan.polyAppend hw (polyConst (bitEncode [stop]))
  exact combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and head (polyAll2 job b jobs hw)) pairs) (polyAll2 step z hw (pad.comp t)))
    (polyNotB (polyNatLt K ((pad.comp f).comp f)))

private theorem polyVerify : IsPolyTime verify := by
  have unframe : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have x := polyFirstFrame.comp unframe
  have w := polyAfterFrame.comp unframe
  have N := polyDecodable_nat
  have P := polyDecodable_prod N N
  have i : PolyDecodable Inst := polyDecodable_prod N (polyDecodable_prod (polyDecodable_list P) N)
  have rows : PolyDecodable (List Row) := polyDecodable_list
    (polyDecodable_prod N (polyDecodable_prod N (polyDecodable_prod N P)))
  apply polyFromRaw (combine Bool.and (combine Bool.and (i _ x) (rows _ w)) (polyCheck x w))
  intro q
  rw [show bitEncode q = delimit (bitEncode q.1) ++ bitEncode q.2 from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-! ### A quadratic certificate bound -/

private theorem short {x : Bits} {i : Inst} {w : List Row} (hx : bitDecode x = some i)
    (hl : numJobs i = w.length) (h : ∀ a ∈ w, a.1 ≤ i.2.2 ∧ a.2.1 ≤ i.2.2 ∧
      a.2.2.1 < i.1 ∧ a.2.2.2.1 ≤ i.2.2 ∧ a.2.2.2.2 ≤ i.2.2) :
    (bitEncode w).length ≤ 27 * (x.length + 1) ^ 2 := by
  have hn : w.length ≤ x.length := hl ▸ decoded_middle_list_length_le hx
  have sizes : i.1.size ≤ x.length + 1 ∧ i.2.2.size ≤ x.length + 1 := by
    obtain ⟨b, rest, rfl, hb, hr⟩ := decoded_pair_parts hx
    obtain ⟨jobs, K, rfl, _, hK⟩ := decoded_pair_parts hr
    have size (p : Bits) (a : ℕ) (ha : bitDecode p = some a) : a.size ≤ p.length + 1 := by
      have hp := Cslib.Complexity.FramedCNF.length_normalizeNat_le p
      rwa [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
        BinaryNatEncoding.length_encodeNat, show decodeNat p = a from Option.some.inj ha] at hp
    have hb' : i.1.size ≤ b.length + 1 := size b _ hb
    have hK' : i.2.2.size ≤ K.length + 1 := size K _ hK
    simp only [List.length_append, length_delimit]
    omega
  calc
    (bitEncode w).length ≤ w.length * (27 * (x.length + 1)) := by
      clear hn hl
      induction w with
      | nil => exact Nat.zero_le _
      | cons a w ih =>
        obtain ⟨hs, ht, hu, hv, hw⟩ := h a (List.mem_cons_self ..)
        have := Nat.size_le_size hs
        have := Nat.size_le_size ht
        have := Nat.size_le_size hu.le
        have := Nat.size_le_size hv
        have := Nat.size_le_size hw
        specialize ih fun r hr => h r (List.mem_cons_of_mem _ hr)
        change (delimit (delimit (bitEncode a.1) ++ (delimit (bitEncode a.2.1) ++
          (delimit (bitEncode a.2.2.1) ++ bitEncode a.2.2.2))) ++ bitEncode w).length ≤ _
        simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
          BinaryNatEncoding.bitEncode_pair_nat_length, List.length_cons, Nat.add_mul, one_mul]
        omega
    _ ≤ (x.length + 1) * (27 * (x.length + 1)) := Nat.mul_le_mul_right _ (by omega)
    _ = 27 * (x.length + 1) ^ 2 := by rw [sq, Nat.mul_left_comm]

/-- **BOUNDED PARALLEL-BATCHING TOTAL COMPLETION TIME WITH RELEASE DATES
(`1|p-batch;r_i;b<n|ΣC_i`) belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem boundedParallelBatchingReleaseCompletion_mem_NP :
    boundedParallelBatchingReleaseCompletionDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 27 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Inst) x with
  | none => simp [boundedParallelBatchingReleaseCompletionDec, verify, hx]
  | some i =>
    simp only [boundedParallelBatchingReleaseCompletionDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hi, hf⟩
      obtain ⟨w, hv, hb⟩ := complete hi hf
      refine ⟨bitEncode w, by simpa using short hx hv.2.1 hb, ?_⟩
      simp [verify, hx, (check_iff hx (bitDecode_bitEncode w)).mpr hv]
    · rintro ⟨y, _, hy⟩
      cases hw : bitDecode (α := List Row) y with
      | none => simp [verify, hw] at hy
      | some w =>
        exact sound ((check_iff hx hw).mp (Bool.and_eq_true_iff.mp hy).2)

end MetaMathlibExt.Complexity.NPComplete.BoundedParallelBatchingReleaseCompletion
