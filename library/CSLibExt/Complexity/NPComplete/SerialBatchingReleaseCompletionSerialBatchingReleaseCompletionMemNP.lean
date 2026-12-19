/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# SERIAL-BATCHING TOTAL COMPLETION TIME WITH RELEASE DATES (1|s-batch;r_i|ΣC_i) belongs to NP

Source:
P. Brucker and S. Knust, *Complexity results for scheduling problems*, class `s-batch` (serial
batching), entry `1|s-batch;r_i|ΣC_i`; serial-batching model from P. Baptiste and A. Jouglet,
RAIRO Operations Research 35(1) (2001), 107-115, doi:10.1051/ro:2001105.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.SerialBatchingReleaseCompletionDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# SERIAL-BATCHING TOTAL COMPLETION TIME WITH RELEASE DATES belongs to NP

This module proves `serialBatchingReleaseCompletion_mem_NP`: the decision problem
`serialBatchingReleaseCompletionDec` (`1|s-batch;r_i|ΣC_i`) belongs to `Cslib.Complexity.NP`.

In a schedule, the setup start times of the nonempty batches strictly increase with the batch
index, because the setup time is positive. So a schedule is described by the setup start time
`S_j` of the batch of each job `j`: two jobs share a batch exactly when they share this start time.
A certificate lists, for each job, a row `(p_j, r_j, S_j, C_j, v_j)` and a bound `T_j` on its
completion time. The vector `v_j` lists, for every job `j'`, the processing time of `j'` when `j'`
is in the batch of `j` and `0` otherwise, so that its sum is the length of that batch. The verifier
checks that the setup time and the bound are positive, that the rows repeat the jobs of the
instance and their processing times are positive, that `C_j = S_j + s + ∑ v_j`, `C_j ≤ T_j` and
`r_j ≤ S_j + s`, that each vector `v_j` is right, that a batch with a later start time starts after
every earlier batch has completed, and that `∑ T_j ≤ K`.

Every start time and completion time of a schedule with total completion time at most `K` is at
most `K`, so the certificate of such a schedule has at most `100 (|x| + 1)³` bits on an encoding
`x`. The verifier reads the raw bit strings with polynomial-time loops over self-delimiting frames,
built from finite-state scans by bounded iteration, without writing a Turing machine.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SerialBatchingReleaseCompletion

section Helpers

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyAppend polyDelimit polyField
  field_delimit)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

/-! ### The check on decoded instances -/

/-- A row of the certificate: processing time, release date, setup start time of the batch,
completion time, and the processing times of the batch spread over all jobs. -/
private abbrev Row := ℕ × ℕ × ℕ × ℕ × List ℕ

/-- The certificate: one row per job, and a bound on the completion time of each job. -/
private abbrev Cert := List Row × List ℕ

/-- The processing time of the job is positive, and the row repeats the job. -/
private def jobOk (job : ℕ × ℕ) (r : Row) : Bool :=
  decide (0 < job.1) && decide (job.1 = r.1) && decide (job.2 = r.2.1)

/-- The completion time is the end of the batch and at most `T`, and the batch starts its
processing no earlier than the release date. -/
private def compOk (s : ℕ) (r : Row) (T : ℕ) : Bool :=
  decide (r.2.2.2.1 = r.2.2.1 + s + r.2.2.2.2.sum) && !decide (T < r.2.2.2.1) &&
    !decide (r.2.2.1 + s < r.2.1)

/-- The entry `e` of the batch vector of the row `r` at the row `r'`. -/
private def memEntry (r : Row) (e : ℕ) (r' : Row) : Bool :=
  (decide (r'.2.2.1 = r.2.2.1) && decide (e = r'.1)) ||
    (!decide (r'.2.2.1 = r.2.2.1) && decide (e = 0))

/-- The batch vector of the row `r` is right. -/
private def memOk (rows : List Row) (r : Row) : Bool :=
  decide (r.2.2.2.2.length = rows.length) && (r.2.2.2.2.zip rows).all fun q => memEntry r q.1 q.2

/-- A batch with a later start time starts after the batch of `r` has completed. -/
private def orderOk (r r' : Row) : Bool :=
  !decide (r.2.2.1 < r'.2.2.1) || !decide (r'.2.2.1 < r.2.2.2.1)

/-- The check of a certificate against a decoded instance. -/
private def check (i : SerialBatchingReleaseCompletionInstance) (C : Cert) : Bool :=
  decide (0 < i.1) && decide (0 < i.2.2) &&
    (decide (i.2.1.length = C.1.length) && (i.2.1.zip C.1).all fun q => jobOk q.1 q.2) &&
    (decide (C.1.length = C.2.length) && (C.1.zip C.2).all fun q => compOk i.1 q.1 q.2) &&
    C.1.all (memOk C.1) && C.1.all (fun r => C.1.all (orderOk r)) &&
      !decide (i.2.2 < C.2.sum)

/-! ### Lemmas on lists -/

private theorem zip_all_get {α β : Type} {g : α × β → Bool} {as : List α} {bs : List β}
    (h : (as.zip bs).all g = true) (j : ℕ) (h₁ : j < as.length) (h₂ : j < bs.length) :
    g (as[j], bs[j]) = true := by
  rw [List.all_eq_true] at h
  have := h _ (List.getElem_mem (l := as.zip bs) (n := j) (by simp; omega))
  simpa using this

private theorem zip_all_mk {α β : Type} {g : α × β → Bool} {as : List α} {bs : List β}
    (h : ∀ j (h₁ : j < as.length) (h₂ : j < bs.length), g (as[j], bs[j]) = true) :
    (as.zip bs).all g = true := by
  rw [List.all_eq_true]
  intro p hp
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
  simp only [List.length_zip] at hj
  simpa using h j (by omega) (by omega)

private theorem sum_fin_eq {n : ℕ} (L : List ℕ) (h : L.length = n) :
    ∑ j : Fin n, L[j.1]'(h ▸ j.2) = L.sum := by
  subst h
  exact Fin.sum_univ_getElem L

/-! ### Soundness and completeness of the decoded check -/

/-- **Soundness.** A passing certificate gives a well-formed instance with a schedule of total
completion time at most `K` that respects the release dates. -/
private theorem check_sound {i : SerialBatchingReleaseCompletionInstance} {C : Cert}
    (h : check i C = true) : WellFormed i ∧ SerialBatchingReleaseCompletionFeasible i := by
  obtain ⟨s, jobs, K⟩ := i
  obtain ⟨rows, Ts⟩ := C
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt] at h
  obtain ⟨⟨⟨⟨⟨⟨hs0, hK0⟩, hJl, hJ⟩, hTl, hT⟩, hmem⟩, hord⟩, hsum⟩ := h
  dsimp only [WellFormed, SerialBatchingReleaseCompletionFeasible, numJobs]
  have hjob' : ∀ j : Fin jobs.length, 0 < jobs[j.1].1 ∧ jobs[j.1].1 = (rows[j.1]'(by omega)).1 ∧
      jobs[j.1].2 = (rows[j.1]'(by omega)).2.1 := by
    intro j
    have := zip_all_get hJ j.1 j.2 (by omega)
    simpa only [jobOk, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using this
  have hjob : ∀ j : Fin jobs.length, jobs[j.1].1 = (rows[j.1]'(by omega)).1 ∧
      jobs[j.1].2 = (rows[j.1]'(by omega)).2.1 := fun j => (hjob' j).2
  refine ⟨⟨hs0, fun job hj => ?_, hK0⟩, ?_⟩
  · obtain ⟨j, hjl, rfl⟩ := List.mem_iff_getElem.mp hj
    exact (hjob' ⟨j, hjl⟩).1
  have hcompj : ∀ j : Fin jobs.length,
      (rows[j.1]'(by omega)).2.2.2.1 = (rows[j.1]'(by omega)).2.2.1 + s +
        (rows[j.1]'(by omega)).2.2.2.2.sum ∧
      (rows[j.1]'(by omega)).2.2.2.1 ≤ Ts[j.1]'(by omega) ∧
      (rows[j.1]'(by omega)).2.1 ≤ (rows[j.1]'(by omega)).2.2.1 + s := by
    intro j
    have := zip_all_get hT j.1 (by omega) (by omega)
    simp only [compOk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not, not_lt] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  have hmemj : ∀ j : Fin jobs.length,
      (rows[j.1]'(by omega)).2.2.2.2.length = jobs.length ∧
        ∀ (j' : ℕ) (h₁ : j' < (rows[j.1]'(by omega)).2.2.2.2.length) (h₂ : j' < rows.length),
          memEntry (rows[j.1]'(by omega)) ((rows[j.1]'(by omega)).2.2.2.2[j']) rows[j'] =
            true := by
    intro j
    have := List.all_eq_true.mp hmem _ (List.getElem_mem (l := rows) (n := j.1) (by omega))
    simp only [memOk, Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨by omega, fun j' h₁ h₂ => zip_all_get this.2 j' h₁ h₂⟩
  have hordj : ∀ j j' : Fin jobs.length,
      (rows[j.1]'(by omega)).2.2.1 < (rows[j'.1]'(by omega)).2.2.1 →
        (rows[j.1]'(by omega)).2.2.2.1 ≤ (rows[j'.1]'(by omega)).2.2.1 := by
    intro j j' hlt
    have := List.all_eq_true.mp (List.all_eq_true.mp hord _
      (List.getElem_mem (l := rows) (n := j.1) (by omega))) _
      (List.getElem_mem (l := rows) (n := j'.1) (by omega))
    simp only [orderOk, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      not_lt] at this
    omega
  let b : Fin jobs.length → ℕ := fun j => (rows[j.1]'(by omega)).2.2.1
  have hcomp : ∀ j : Fin jobs.length, completion (s, jobs, K) b id j =
      (rows[j.1]'(by omega)).2.2.2.1 := by
    intro j
    obtain ⟨hml, hme⟩ := hmemj j
    have hsumv : ∑ j' ∈ Finset.univ.filter (fun j' => b j' = b j), proc (s, jobs, K) j' =
        (rows[j.1]'(by omega)).2.2.2.2.sum := by
      rw [Finset.sum_filter, ← sum_fin_eq _ hml]
      refine Finset.sum_congr rfl fun j' _ => ?_
      have he := hme j'.1 (by omega) (by omega)
      have hp : proc (s, jobs, K) j' = (rows[j'.1]'(by omega)).1 := by
        rw [← (hjob j').1]
        simp [proc]
      simp only [memEntry, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        Bool.not_eq_true', decide_eq_false_iff_not] at he
      simp only [b, hp]
      split_ifs with hb
      · rcases he with he | he
        · exact he.2.symm
        · exact absurd hb he.1
      · rcases he with he | he
        · exact absurd he.1 hb
        · exact he.2.symm
    simp only [completion, batchCompletion, id]
    rw [hsumv, (hcompj j).1]
  refine ⟨b, id, fun j j' hlt => ?_, fun j => ?_, ?_⟩
  · change completion (s, jobs, K) b id j ≤ b j'
    rw [hcomp]
    exact hordj j j' hlt
  · have hd : release (s, jobs, K) j = (rows[j.1]'(by omega)).2.1 := by
      rw [← (hjob j).2]
      simp [release]
    rw [hd]
    exact (hcompj j).2.2
  · have hT' : ∀ j : Fin jobs.length, completion (s, jobs, K) b id j ≤ Ts[j.1]'(by omega) := by
      intro j
      rw [hcomp]
      exact (hcompj j).2.1
    calc ∑ j, completion (s, jobs, K) b id j
        ≤ ∑ j : Fin jobs.length, Ts[j.1]'(by omega) := Finset.sum_le_sum fun j _ => hT' j
      _ = Ts.sum := sum_fin_eq Ts (by omega)
      _ ≤ K := hsum

/-- The setup end of a batch comes before its completion. -/
private theorem setup_le_batchCompletion (i : SerialBatchingReleaseCompletionInstance)
    (b : Fin (numJobs i) → ℕ) (S : ℕ → ℕ) (k : ℕ) : S k + i.1 ≤ batchCompletion i b S k := by
  unfold batchCompletion
  omega

/-- With a positive setup time, two jobs share a batch exactly when their batches start their
setups together. -/
private theorem start_eq_iff {i : SerialBatchingReleaseCompletionInstance} (hw : WellFormed i)
    {b : Fin (numJobs i) → ℕ} {S : ℕ → ℕ} (hs : IsBatchSchedule i b S) (j j' : Fin (numJobs i)) :
    S (b j') = S (b j) ↔ b j' = b j := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have hw' : 0 < i.1 := hw.1
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have := (setup_le_batchCompletion i b S (b j')).trans (hs j' j hlt)
    omega
  · have := (setup_le_batchCompletion i b S (b j)).trans (hs j j' hlt)
    omega

/-- With a positive setup time, a batch with a later setup start has a larger index. -/
private theorem lt_of_start_lt {i : SerialBatchingReleaseCompletionInstance} (hw : WellFormed i)
    {b : Fin (numJobs i) → ℕ} {S : ℕ → ℕ} (hs : IsBatchSchedule i b S) {j j' : Fin (numJobs i)}
    (h : S (b j) < S (b j')) : b j < b j' := by
  have hw' : 0 < i.1 := hw.1
  by_contra hne
  rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hne) with hlt | heq
  · have := (setup_le_batchCompletion i b S (b j')).trans (hs j' j hlt)
    omega
  · rw [heq] at h
    exact lt_irrefl _ h

/-- The completion time of a job as a sum over the jobs that share the setup start of its batch. -/
private theorem completion_eq {i : SerialBatchingReleaseCompletionInstance} (hw : WellFormed i)
    {b : Fin (numJobs i) → ℕ} {S : ℕ → ℕ} (hs : IsBatchSchedule i b S) (j : Fin (numJobs i)) :
    completion i b S j =
      S (b j) + i.1 + ∑ j', if S (b j') = S (b j) then proc i j' else 0 := by
  simp only [completion, batchCompletion, Finset.sum_filter, start_eq_iff hw hs]

/-- The certificate of a schedule. -/
private def certOf (i : SerialBatchingReleaseCompletionInstance) (b : Fin (numJobs i) → ℕ)
    (S : ℕ → ℕ) : Cert :=
  (List.ofFn fun j => (proc i j, release i j, S (b j), completion i b S j,
      List.ofFn fun j' => if S (b j') = S (b j) then proc i j' else 0),
    List.ofFn fun j => completion i b S j)

/-- **Completeness.** A schedule of a well-formed instance that respects the release dates and
has total completion time at most `K` passes as a certificate. -/
private theorem check_complete {i : SerialBatchingReleaseCompletionInstance} (hw : WellFormed i)
    {b : Fin (numJobs i) → ℕ} {S : ℕ → ℕ} (hs : IsBatchSchedule i b S)
    (hrel : ∀ j, release i j ≤ S (b j) + i.1) (hsum : ∑ j, completion i b S j ≤ i.2.2) :
    check i (certOf i b S) = true := by
  have hw' : 0 < i.1 := hw.1
  have hp := hw.2.1
  have hK := hw.2.2
  simp only [check, certOf, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    List.length_ofFn]
  refine ⟨⟨⟨⟨⟨⟨hw', hK⟩, trivial, ?_⟩, trivial, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · apply zip_all_mk
    intro j h₁ h₂
    simp only [List.getElem_ofFn, jobOk, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨hp _ (List.getElem_mem _), by simp [proc]⟩, by simp [release]⟩
  · apply zip_all_mk
    intro j h₁ h₂
    simp only [List.getElem_ofFn, compOk, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', decide_eq_false_iff_not, not_lt, List.sum_ofFn]
    exact ⟨⟨completion_eq hw hs _, le_rfl⟩, hrel _⟩
  · rw [List.all_eq_true]
    intro r hr
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
    simp only [memOk, Bool.and_eq_true, decide_eq_true_eq, List.length_ofFn]
    refine ⟨trivial, zip_all_mk fun j' h₁ h₂ => ?_⟩
    simp only [List.getElem_ofFn, memEntry]
    by_cases hh : S (b ⟨j', by simpa using h₂⟩) = S (b j) <;> simp [hh]
  · rw [List.all_eq_true]
    intro r hr
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
    rw [List.all_eq_true]
    intro r' hr'
    obtain ⟨j', rfl⟩ := List.mem_ofFn.mp hr'
    simp only [orderOk, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
    by_cases hlt : S (b j) < S (b j')
    · exact Or.inr (hs j j' (lt_of_start_lt hw hs hlt))
    · exact Or.inl (Nat.le_of_not_lt hlt)
  · simp only [decide_eq_false_iff_not, not_lt, List.sum_ofFn]
    exact hsum

/-! ### The check on raw bit strings -/

/-- The sum of a raw framed list of numbers, through the base PARTITION-to-SUBSET-SUM map. -/
private def sumB (y : List Bool) : List Bool :=
  Cslib.Complexity.PolynomialEncoding.StreamScan.field true false
    (MetaMathlibExt.Complexity.NPComplete.Partition.reduceToSubsetSum y)

/-- The sum of two raw numbers. -/
private def addB (a b : List Bool) : List Bool := sumB (delimit a ++ delimit b)

/-- The processing time of a raw row. -/
private def pR (e : List Bool) : List Bool := firstFrame e

/-- The release date of a raw row. -/
private def dR (e : List Bool) : List Bool := firstFrame (afterFrame e)

/-- The setup start time of a raw row. -/
private def sR (e : List Bool) : List Bool := firstFrame (afterFrame (afterFrame e))

/-- The completion time of a raw row. -/
private def cR (e : List Bool) : List Bool := firstFrame (afterFrame (afterFrame (afterFrame e)))

/-- The batch vector of a raw row. -/
private def mR (e : List Bool) : List Bool := afterFrame (afterFrame (afterFrame (afterFrame e)))

private def jobRaw (_c job r : List Bool) : Bool :=
  decide (decodeNat [] < decodeNat (firstFrame job)) &&
    decide (decodeNat (firstFrame job) = decodeNat (pR r)) &&
    decide (decodeNat (afterFrame job) = decodeNat (dR r))

private def compRaw (s r T : List Bool) : Bool :=
  decide (decodeNat (cR r) = decodeNat (addB (addB (sR r) s) (sumB (mR r)))) &&
    !decide (decodeNat T < decodeNat (cR r)) &&
    !decide (decodeNat (addB (sR r) s) < decodeNat (dR r))

private def memEntryRaw (c e r' : List Bool) : Bool :=
  (decide (decodeNat (sR r') = decodeNat (sR c)) && decide (decodeNat e = decodeNat (pR r'))) ||
    (!decide (decodeNat (sR r') = decodeNat (sR c)) && decide (decodeNat e = decodeNat []))

private def memRaw (rows r : List Bool) : Bool := all2 memEntryRaw r (mR r) rows

private def orderRaw (c r' : List Bool) : Bool :=
  !decide (decodeNat (sR c) < decodeNat (sR r')) || !decide (decodeNat (sR r') < decodeNat (cR c))

private def orderAllRaw (rows r : List Bool) : Bool := allF orderRaw r rows

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  !(firstFrame x).isEmpty && decide (decodeNat [] < decodeNat (afterFrame (afterFrame x))) &&
    all2 jobRaw [] (firstFrame (afterFrame x)) (firstFrame w) &&
    all2 compRaw (firstFrame x) (firstFrame w) (afterFrame w) &&
    allF memRaw (firstFrame w) (firstFrame w) &&
    allF orderAllRaw (firstFrame w) (firstFrame w) &&
    !decide (decodeNat (afterFrame (afterFrame x)) < decodeNat (sumB (afterFrame w)))

/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := SerialBatchingReleaseCompletionInstance) q.1).isSome &&
    (bitDecode (α := Cert) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

private theorem decode_flatten {α : Type} [BitstringEncoding α] {bs : List (List Bool)}
    {as : List α} (h : List.Forall₂ (fun b a => bitDecode (α := α) b = some a) bs as) :
    bitDecode (α := List α) (bs.map delimit).flatten = some as := by
  change (undelimitBlocks _).bind (List.mapM bitDecode) = some as
  rw [undelimitBlocks_flatten_delimit]
  exact List.mapM_eq_some_iff_forall₂.mpr h

private theorem decodeNat_sumB {y : List Bool} {L : List ℕ}
    (h : bitDecode (α := List ℕ) y = some L) : decodeNat (sumB y) = L.sum := by
  simp only [sumB, MetaMathlibExt.Complexity.NPComplete.Partition.reduceToSubsetSum, h,
    Cslib.Complexity.Karp.encodeSS, field_delimit]
  simp [Computability.decode_encodeNat]

private theorem decodeNat_addB (a b : List Bool) :
    decodeNat (addB a b) = decodeNat a + decodeNat b := by
  have h : bitDecode (α := List ℕ) (delimit a ++ delimit b) = some [decodeNat a, decodeNat b] := by
    have := decode_flatten (α := ℕ) (bs := [a, b]) (as := [decodeNat a, decodeNat b])
      (List.Forall₂.cons rfl (List.Forall₂.cons rfl List.Forall₂.nil))
    simpa using this
  rw [addB, decodeNat_sumB h]
  simp

private theorem row_fields {e : List Bool} {o : Row} (h : bitDecode e = some o) :
    decodeNat (pR e) = o.1 ∧ decodeNat (dR e) = o.2.1 ∧ decodeNat (sR e) = o.2.2.1 ∧
      decodeNat (cR e) = o.2.2.2.1 ∧ bitDecode (α := List ℕ) (mR e) = some o.2.2.2.2 := by
  obtain ⟨p, d, S, C, m⟩ := o
  obtain ⟨hp, h1⟩ := decode_pair_fields h
  obtain ⟨hd, h2⟩ := decode_pair_fields h1
  obtain ⟨hS, h3⟩ := decode_pair_fields h2
  obtain ⟨hC, hm⟩ := decode_pair_fields h3
  exact ⟨Option.some.inj hp, Option.some.inj hd, Option.some.inj hS, Option.some.inj hC, hm⟩

private theorem jobRaw_eq {c job r : List Bool} {jb : ℕ × ℕ} {o : Row}
    (hj : bitDecode job = some jb) (hr : bitDecode r = some o) : jobRaw c job r = jobOk jb o := by
  obtain ⟨p, d⟩ := jb
  obtain ⟨hp, hd⟩ := decode_pair_fields hj
  obtain ⟨hp', hd', -⟩ := row_fields hr
  have e0 : decodeNat [] = 0 := rfl
  simp only [jobRaw, jobOk, hp', hd', Option.some.inj hp, Option.some.inj hd, e0]

private theorem compRaw_eq {s r T : List Bool} {o : Row} {t : ℕ}
    (hr : bitDecode r = some o) (hT : bitDecode (α := ℕ) T = some t) :
    compRaw s r T = compOk (decodeNat s) o t := by
  obtain ⟨-, hd, hS, hC, hm⟩ := row_fields hr
  simp only [compRaw, compOk, decodeNat_addB, decodeNat_sumB hm, hd, hS, hC,
    Option.some.inj hT]

private theorem memEntryRaw_eq {c e r' : List Bool} {o o' : Row} {v : ℕ}
    (hc : bitDecode c = some o) (he : bitDecode (α := ℕ) e = some v)
    (hr : bitDecode r' = some o') : memEntryRaw c e r' = memEntry o v o' := by
  obtain ⟨-, -, hS, -, -⟩ := row_fields hc
  obtain ⟨hp', -, hS', -, -⟩ := row_fields hr
  have e0 : decodeNat [] = 0 := rfl
  simp only [memEntryRaw, memEntry, hS, hp', hS', Option.some.inj he, e0]

private theorem memRaw_eq {rows r : List Bool} {os : List Row} {o : Row}
    (hrows : bitDecode (α := List Row) rows = some os) (hr : bitDecode r = some o) :
    memRaw rows r = memOk os o := by
  obtain ⟨-, -, -, -, hm⟩ := row_fields hr
  simp only [memRaw, memOk]
  exact all2_decode hm hrows (fun e r' v o' he hr' => memEntryRaw_eq hr he hr')

private theorem orderRaw_eq {c r' : List Bool} {o o' : Row} (hc : bitDecode c = some o)
    (hr : bitDecode r' = some o') : orderRaw c r' = orderOk o o' := by
  obtain ⟨-, -, hS, hC, -⟩ := row_fields hc
  obtain ⟨-, -, hS', -, -⟩ := row_fields hr
  simp only [orderRaw, orderOk, hS, hC, hS']

private theorem orderAllRaw_eq {rows r : List Bool} {os : List Row} {o : Row}
    (hrows : bitDecode (α := List Row) rows = some os) (hr : bitDecode r = some o) :
    orderAllRaw rows r = os.all (orderOk o) := by
  simp only [orderAllRaw]
  exact allF_decode hrows (fun b o' hb => orderRaw_eq hr hb)

private theorem notEmpty_eq (p : List Bool) : (!p.isEmpty) = decide (0 < decodeNat p) := by
  rw [Bool.eq_iff_iff]
  simp [Nat.pos_iff_ne_zero, decodeNat_eq_zero_iff]

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : SerialBatchingReleaseCompletionInstance}
    {C : Cert} (hx : bitDecode x = some i) (hw : bitDecode w = some C) :
    checkRaw x w = check i C := by
  obtain ⟨s, jobs, K⟩ := i
  obtain ⟨rows, Ts⟩ := C
  obtain ⟨hs, hJK⟩ := decode_pair_fields hx
  obtain ⟨hJ, hK⟩ := decode_pair_fields hJK
  obtain ⟨hR, hT⟩ := decode_pair_fields hw
  have es : decodeNat (firstFrame x) = s := Option.some.inj hs
  have eK : decodeNat (afterFrame (afterFrame x)) = K := Option.some.inj hK
  have e0 : decodeNat [] = 0 := rfl
  simp only [checkRaw, check, notEmpty_eq, e0]
  rw [all2_decode hJ hR (Q := jobOk) (fun job r jb o hj hr => jobRaw_eq hj hr),
    all2_decode hR hT (Q := compOk s) (fun r T o t hr hT' => by rw [compRaw_eq hr hT', es]),
    allF_decode hR (Q := memOk rows) (fun b o hb => memRaw_eq hR hb),
    allF_decode hR (Q := fun r => rows.all (orderOk r)) (fun b o hb => orderAllRaw_eq hR hb),
    decodeNat_sumB hT, es, eK]

private theorem verify_of_decode {x w : List Bool} {i : SerialBatchingReleaseCompletionInstance}
    {C : Cert} (hx : bitDecode x = some i) (hw : bitDecode w = some C) :
    verify (x, w) = check i C := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := SerialBatchingReleaseCompletionInstance) x = none) (w : List Bool) :
    verify (x, w) = false := by
  simp [verify, hx]

private theorem verify_of_decode_none_right {w : List Bool}
    (hw : bitDecode (α := Cert) w = none) (x : List Bool) : verify (x, w) = false := by
  simp [verify, hw]

/-! ### The verifier is polynomial-time -/

private theorem polySumB : IsPolyTime sumB :=
  MetaMathlibExt.Complexity.NPComplete.Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp
    (polyField true false)

private theorem polyAddB {a b : List Bool → List Bool} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => addB (a s) (b s) :=
  (polyAppend (ha.comp polyDelimit) (hb.comp polyDelimit)).comp polySumB

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hP : ∀ {g : List Bool → List Bool}, IsPolyTime g → IsPolyTime fun s => pR (g s) :=
    fun hg => hg.comp hF
  have hD : ∀ {g : List Bool → List Bool}, IsPolyTime g → IsPolyTime fun s => dR (g s) :=
    fun hg => (hg.comp hA).comp hF
  have hS : ∀ {g : List Bool → List Bool}, IsPolyTime g → IsPolyTime fun s => sR (g s) :=
    fun hg => ((hg.comp hA).comp hA).comp hF
  have hC : ∀ {g : List Bool → List Bool}, IsPolyTime g → IsPolyTime fun s => cR (g s) :=
    fun hg => (((hg.comp hA).comp hA).comp hA).comp hF
  have hM : ∀ {g : List Bool → List Bool}, IsPolyTime g → IsPolyTime fun s => mR (g s) :=
    fun hg => (((hg.comp hA).comp hA).comp hA).comp hA
  have hAF : IsPolyTime fun s => firstFrame (afterFrame s) := hA.comp hF
  have hAA : IsPolyTime fun s => afterFrame (afterFrame s) := hA.comp hA
  have hJob : IsPolyTime fun s => jobRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.and (combine Bool.and (polyNatLt (polyConst []) (hAF.comp hF))
      (polyNatEq (hAF.comp hF) (hP hAA))) (polyNatEq (hAF.comp hA) (hD hAA))
  have hComp : IsPolyTime fun s => compRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.and (combine Bool.and
      (polyNatEq (hC hAF) (polyAddB (polyAddB (hS hAF) hF) ((hM hAF).comp polySumB)))
      (polyNotB (polyNatLt hAA (hC hAF)))) (polyNotB (polyNatLt (polyAddB (hS hAF) hF) (hD hAF)))
  have hEntry : IsPolyTime fun s => memEntryRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.or (combine Bool.and (polyNatEq (hS hAA) (hS hF)) (polyNatEq hAF (hP hAA)))
      (combine Bool.and (polyNotB (polyNatEq (hS hAA) (hS hF))) (polyNatEq hAF (polyConst [])))
  have hMem : IsPolyTime fun s => memRaw (firstFrame s) (afterFrame s) :=
    polyAll2 hEntry hA (hM hA) hF
  have hOrder : IsPolyTime fun s => orderRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNotB (polyNatLt (hS hF) (hS hA))) (polyNotB (polyNatLt (hS hA) (hC hF)))
  have hOrderAll : IsPolyTime fun s => orderAllRaw (firstFrame s) (afterFrame s) :=
    polyAllF hOrder hA hF
  have hs := hX.comp hF
  have hJ := (hX.comp hA).comp hF
  have hK := (hX.comp hA).comp hA
  have hR := hW.comp hF
  have hT := hW.comp hA
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (polyNotB (hs.comp polyIsEmpty)) (polyNatLt (polyConst []) hK))
    (polyAll2 hJob (polyConst []) hJ hR))
    (polyAll2 hComp hs hR hT)) (polyAllF hMem hR hR)) (polyAllF hOrderAll hR hR))
    (polyNotB (polyNatLt hK (hT.comp polySumB)))

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable SerialBatchingReleaseCompletionInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      polyDecodable_nat)
  have hcert : PolyDecodable Cert :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
        (polyDecodable_prod polyDecodable_nat (polyDecodable_list polyDecodable_nat))))))
      (polyDecodable_list polyDecodable_nat)
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-! ### The certificate is short -/

private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

private theorem length_encode_list_le {α : Type} [BitstringEncoding α] (l : List α) (b : ℕ)
    (h : ∀ a ∈ l, (bitEncode a).length ≤ b) :
    (bitEncode l).length ≤ l.length * (2 * b + 1) := by
  induction l with
  | nil => change (0 : ℕ) ≤ _; exact Nat.zero_le _
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih fun c hc => h c (by simp [hc])
    change (delimit (bitEncode a) ++ bitEncode l).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul]
    omega

private theorem length_encode_nat (v : ℕ) : (bitEncode v).length = v.size :=
  BinaryNatEncoding.length_encodeNat v

/-- The sizes of the processing time and the release date of a decoded job. -/
private theorem job_size {q : List Bool} {jb : ℕ × ℕ} (h : bitDecode q = some jb) :
    jb.1.size - 1 + (jb.2.size - 1) ≤ q.length := by
  obtain ⟨hp, hd⟩ := decode_pair_fields h
  have h1 := size_decodeNat_le (firstFrame q)
  have h2 := size_decodeNat_le (afterFrame q)
  have h3 := length_frames q
  rw [show decodeNat (firstFrame q) = jb.1 from Option.some.inj hp] at h1
  rw [show decodeNat (afterFrame q) = jb.2 from Option.some.inj hd] at h2
  omega

/-- **The certificate is short.** The certificate of a schedule of a well-formed instance with
total completion time at most `K` is at most `100 (|x| + 1)³` bits long on an encoding `x`. -/
private theorem length_certOf_le {x : List Bool} {i : SerialBatchingReleaseCompletionInstance}
    (hx : bitDecode x = some i) {b : Fin (numJobs i) → ℕ} {S : ℕ → ℕ}
    (hsum : ∑ j, completion i b S j ≤ i.2.2) :
    (bitEncode (certOf i b S)).length ≤ 100 * (x.length + 1) ^ 3 := by
  obtain ⟨s, jobs, K⟩ := i
  obtain ⟨sr, rest, rfl, -, hrest⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨Jr, Kr, rfl, hJr, hKr⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hrest
  set B := (delimit sr ++ (delimit Jr ++ Kr)).length + 1 with hB
  have hlenx : (delimit sr ++ (delimit Jr ++ Kr)).length =
      2 * sr.length + 1 + (2 * Jr.length + 1 + Kr.length) := by
    simp only [List.length_append, length_delimit]
  have hn : jobs.length ≤ Jr.length :=
    Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hJr
  have hK : K.size ≤ B := by
    have := size_decodeNat_le Kr
    rw [show decodeNat Kr = K from Option.some.inj hKr] at this
    omega
  have hjs := sum_le_of_decode (fun jb : ℕ × ℕ => jb.1.size - 1 + (jb.2.size - 1))
    (fun q jb hq => job_size hq) hJr
  have hpd : ∀ j : Fin jobs.length, (proc (s, jobs, K) j).size ≤ B ∧
      (release (s, jobs, K) j).size ≤ B := by
    intro j
    have hm : jobs[j.1] ∈ jobs := List.getElem_mem _
    have h1 := List.le_sum_of_mem (List.mem_map_of_mem
      (f := fun jb : ℕ × ℕ => jb.1.size - 1 + (jb.2.size - 1)) hm)
    have hp : proc (s, jobs, K) j = jobs[j.1].1 := by simp [proc]
    have hd : release (s, jobs, K) j = jobs[j.1].2 := by simp [release]
    rw [hp, hd]
    omega
  have hT : ∀ j : Fin jobs.length, completion (s, jobs, K) b S j ≤ K :=
    fun j => le_trans (Finset.single_le_sum (f := fun j => completion (s, jobs, K) b S j)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)) hsum
  have hTs : ∀ j : Fin jobs.length, (completion (s, jobs, K) b S j).size ≤ B :=
    fun j => (Nat.size_le_size (hT j)).trans hK
  have hCs : ∀ j : Fin jobs.length, (completion (s, jobs, K) b S j).size ≤ B + 1 :=
    fun j => (hTs j).trans (Nat.le_succ B)
  have hSs : ∀ j : Fin jobs.length, (S (b j)).size ≤ B + 1 := by
    intro j
    refine le_trans (Nat.size_le_size ?_) (hCs j)
    have := setup_le_batchCompletion (s, jobs, K) b S (b j)
    change S (b j) ≤ batchCompletion (s, jobs, K) b S (b j)
    omega
  have hvec : ∀ j : Fin jobs.length, (bitEncode (List.ofFn fun j' : Fin jobs.length =>
      if S (b j') = S (b j) then proc (s, jobs, K) j' else 0)).length ≤
        jobs.length * (2 * B + 1) := by
    intro j
    have := length_encode_list_le (List.ofFn fun j' : Fin jobs.length =>
      if S (b j') = S (b j) then proc (s, jobs, K) j' else 0) B (fun v hv => by
        obtain ⟨j', rfl⟩ := List.mem_ofFn.mp hv
        rw [length_encode_nat]
        split_ifs
        · exact (hpd j').1
        · simp)
    rwa [List.length_ofFn] at this
  have hnB : jobs.length ≤ B := by omega
  have hrow : ∀ j : Fin jobs.length,
      (bitEncode (proc (s, jobs, K) j, release (s, jobs, K) j, S (b j),
        completion (s, jobs, K) b S j,
        List.ofFn fun j' : Fin jobs.length =>
          if S (b j') = S (b j) then proc (s, jobs, K) j' else 0)).length ≤
        2 * B * B + 9 * B + 8 := by
    intro j
    have hv := hvec j
    have e : jobs.length * (2 * B + 1) ≤ B * (2 * B + 1) := Nat.mul_le_mul hnB le_rfl
    change (delimit (bitEncode (proc (s, jobs, K) j)) ++
      (delimit (bitEncode (release (s, jobs, K) j)) ++ (delimit (bitEncode (S (b j))) ++
        (delimit (bitEncode (completion (s, jobs, K) b S j)) ++
        bitEncode (List.ofFn fun j' : Fin jobs.length =>
          if S (b j') = S (b j) then proc (s, jobs, K) j' else 0))))).length ≤ _
    simp only [List.length_append, length_delimit, length_encode_nat]
    have := (hpd j).1
    have := (hpd j).2
    have := hSs j
    have := hCs j
    nlinarith
  have hrows := length_encode_list_le (certOf (s, jobs, K) b S).1 (2 * B * B + 9 * B + 8)
    (fun r hr => by
      simp only [certOf] at hr
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
      exact hrow j)
  have hts := length_encode_list_le (certOf (s, jobs, K) b S).2 B (fun t ht => by
      simp only [certOf] at ht
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ht
      rw [length_encode_nat]
      exact hTs j)
  have hl1 : (certOf (s, jobs, K) b S).1.length = jobs.length := by simp [certOf]
  have hl2 : (certOf (s, jobs, K) b S).2.length = jobs.length := by simp [certOf]
  rw [hl1] at hrows
  rw [hl2] at hts
  change (delimit (bitEncode (certOf (s, jobs, K) b S).1) ++
    bitEncode (certOf (s, jobs, K) b S).2).length ≤ _
  simp only [List.length_append, length_delimit]
  have e1 : jobs.length * (2 * (2 * B * B + 9 * B + 8) + 1) ≤ B * (4 * B * B + 18 * B + 17) :=
    Nat.mul_le_mul hnB (le_of_eq (by ring))
  have e2 : jobs.length * (2 * B + 1) ≤ B * (2 * B + 1) := Nat.mul_le_mul hnB le_rfl
  have hB1 : 1 ≤ B := by omega
  have hB2 : B ≤ B * B := Nat.le_mul_of_pos_left B hB1
  have hB3 : B * B ≤ B * B * B := Nat.le_mul_of_pos_right (B * B) hB1
  nlinarith

end Helpers

/-- **SERIAL-BATCHING TOTAL COMPLETION TIME WITH RELEASE DATES belongs to NP.** A yes-instance has
a polynomially bounded certificate checkable in polynomial time. -/
public theorem serialBatchingReleaseCompletion_mem_NP :
    serialBatchingReleaseCompletionDec ∈ Cslib.Complexity.NP
    := by
  classical
  refine ⟨Polynomial.C 100 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  cases hx : MetaMathlibExt.BitstringEncoding.bitDecode
      (α := SerialBatchingReleaseCompletionInstance) x with
  | none =>
    simp [serialBatchingReleaseCompletionDec, hx, verify_of_decode_none_left hx]
  | some i =>
    simp only [serialBatchingReleaseCompletionDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, b, S, hs, hrel, hsum⟩
      refine ⟨MetaMathlibExt.BitstringEncoding.bitEncode (certOf i b S), ?_, ?_⟩
      · simpa using length_certOf_le hx hsum
      · rw [verify_of_decode hx (MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode _)]
        exact check_complete hw hs hrel hsum
    · rintro ⟨w, -, hv⟩
      cases hw : MetaMathlibExt.BitstringEncoding.bitDecode (α := Cert) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some C =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.SerialBatchingReleaseCompletion
