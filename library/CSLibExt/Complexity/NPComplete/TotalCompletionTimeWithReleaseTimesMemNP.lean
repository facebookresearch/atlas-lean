/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TotalCompletionTimeWithReleaseTimesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.BigOperators.Fin

/-!
# SEQUENCING TO MINIMIZE TOTAL COMPLETION TIME WITH RELEASE TIMES belongs to NP

This module proves `totalCompletionTimeWithReleaseTimes_mem_NP`: the decision problem
`totalCompletionTimeWithReleaseTimesDec` belongs to `Cslib.Complexity.NP`.

A certificate for an instance `(tasks, K)` is a list of entries `(k, σ, c, s)`, one per task in
the order of `tasks`, giving a strictly increasing tag `k`, the task's start time `σ`, its
completion time `c = σ + l`, and the running sum `s` of completion times up to that task. The check
`check i C` verifies that `0 < K`, that `C` has the same length as `tasks`, that every task `(l, r)`
paired with its entry satisfies `0 < l`, `r ≤ σ`, and `σ + l = c`, that the tags strictly increase
along `C`, that the running sums start at the first completion time, step by adding each next
completion time, and end at most `K`, and that every pair of entries with distinct tags has
non-overlapping intervals `[σ, c)`.

* `check_sound`, `check_complete`: a passing certificate yields a well-formed feasible instance,
  and a well-formed feasible instance passes the certificate `certificateOf i σ` built from its
  schedule, which has at most `21 (|x| + 1)²` bits on any encoding `x` of the instance
  (`length_certificateOf_le`).
* `verify`: the raw bit-string verifier, built from the polynomial-time frame loops of
  `Cslib.Complexity.PolynomialEncoding.FrameLoop` and a two-term addition test via
  `Cslib.Complexity.Karp.SSVerify.ssCheck` (`polyAddEq`); `checkRaw_eq` relates it to `check`.
  The two-term addition test via `ssCheck` and the padded `all2` chain check adapt the pattern of
  `CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingMemNP`.
* `totalCompletionTimeWithReleaseTimes_mem_NP`: SEQUENCING TO MINIMIZE TOTAL COMPLETION TIME WITH
  RELEASE TIMES belongs to NP.

Source: certificate and verifier derived here, for the problem stated in
`TotalCompletionTimeWithReleaseTimesDefs` (M. R. Garey and D. S. Johnson, *Computers and
Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SS4]
(not read; unverified); J. K. Lenstra, A. H. G. Rinnooy Kan, and P. Brucker, "Complexity of machine
scheduling problems", Annals of Discrete Mathematics 1 (1977), 343-362,
doi:10.1016/S0167-5060(08)70743-X, Theorem 4(a) (not read; unverified)).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TotalCompletionTimeWithReleaseTimes

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

/-! ### The check on decoded instances -/

/-- A certificate entry `(k, σ, c, s)`: strictly increasing position tag `k`, start time `σ`,
completion time `c`, and running sum `s` of completion times up to this task. -/
private abbrev Entry := ℕ × ℕ × ℕ × ℕ

/-- The certificate: one entry per task, in the order of the instance's task list. -/
private abbrev Certificate := List Entry

/-- A task `(l, r)` paired with its certificate entry `(k, σ, c, s)`: positive length, released by
start time, and `σ + l = c`. -/
private def taskOk (t : ℕ × ℕ) (e : Entry) : Bool :=
  decide (0 < t.1) && decide (t.2 ≤ e.2.1) && decide (e.2.1 + t.1 = e.2.2.1)

/-- Consecutive-entry check from a previous entry `e` through the remaining entries `C`, ending with
running sum at most `K`. -/
private def chainFrom (K : ℕ) : Entry → Certificate → Bool
  | e, [] => decide (e.2.2.2 ≤ K)
  | e, e' :: C =>
      decide (e.1 < e'.1) && decide (e.2.2.2 + e'.2.2.1 = e'.2.2.2) && chainFrom K e' C

/-- Chain check on the whole certificate: empty is valid; otherwise the first running sum equals the
first completion time, tags strictly increase, running sums add each completion time, and the final
running sum is at most `K`. -/
private def chainOk (K : ℕ) : Certificate → Bool
  | [] => true
  | e :: C => decide (e.2.2.2 = e.2.2.1) && chainFrom K e C

/-- Two entries either share a tag or have non-overlapping execution intervals. -/
private def nonOverlap (p q : Entry) : Bool :=
  decide (p.1 = q.1) || decide (p.2.2.1 ≤ q.2.1) || decide (q.2.2.1 ≤ p.2.1)

/-- The check of a certificate against a decoded instance. -/
private def check (i : TotalCompletionTimeWithReleaseTimesInstance) (C : Certificate) : Bool :=
  decide (0 < i.2) &&
    (decide (i.1.length = C.length) && (i.1.zip C).all fun p => taskOk p.1 p.2) &&
    chainOk i.2 C &&
    C.all fun p => C.all fun q => nonOverlap p q

/-! ### Soundness -/

private theorem chainFrom_sum_le (K : ℕ) : ∀ (e : Entry) (C : Certificate),
    chainFrom K e C = true → e.2.2.2 + (C.map fun x => x.2.2.1).sum ≤ K
  | e, [], h => by
      simp only [chainFrom, decide_eq_true_eq] at h
      simpa using h
  | e, e' :: C, h => by
      simp only [chainFrom, Bool.and_eq_true, decide_eq_true_eq] at h
      have ih := chainFrom_sum_le K e' C h.2
      simp only [List.map_cons, List.sum_cons]
      omega

private theorem chainOk_sum_le {K : ℕ} {C : Certificate} (h : chainOk K C = true) :
    (C.map fun x => x.2.2.1).sum ≤ K := by
  cases C with
  | nil => simp
  | cons e C =>
      simp only [chainOk, Bool.and_eq_true, decide_eq_true_eq] at h
      have hs := chainFrom_sum_le K e C h.2
      simp only [List.map_cons, List.sum_cons]
      omega

private theorem chainFrom_lt_mem (K : ℕ) : ∀ (e : Entry) (C : Certificate),
    chainFrom K e C = true → ∀ x ∈ C, e.1 < x.1
  | _, [], _, _, hx => by simp at hx
  | e, e' :: C, h, x, hx => by
      simp only [chainFrom, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact h.1.1
      · exact lt_trans h.1.1 (chainFrom_lt_mem K e' C h.2 x hx')

private theorem chainFrom_pairwise (K : ℕ) : ∀ (e : Entry) (C : Certificate),
    chainFrom K e C = true → (e :: C).Pairwise fun x y => x.1 < y.1
  | e, [], _ => List.pairwise_singleton _ e
  | e, e' :: C, h => by
      have hlt := chainFrom_lt_mem K e (e' :: C) h
      simp only [chainFrom, Bool.and_eq_true] at h
      exact List.pairwise_cons.mpr ⟨hlt, chainFrom_pairwise K e' C h.2⟩

private theorem chainOk_pairwise {K : ℕ} {C : Certificate} (h : chainOk K C = true) :
    C.Pairwise fun x y => x.1 < y.1 := by
  cases C with
  | nil => exact List.Pairwise.nil
  | cons e C =>
      simp only [chainOk, Bool.and_eq_true] at h
      exact chainFrom_pairwise K e C h.2

/-- **Soundness.** A passing certificate yields a well-formed feasible instance. -/
private theorem check_sound {i : TotalCompletionTimeWithReleaseTimesInstance} {C : Certificate}
    (h : check i C = true) :
    WellFormed i ∧ TotalCompletionTimeWithReleaseTimesFeasible i := by
  obtain ⟨tasks, K⟩ := i
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hK, hlen, hzip⟩, hchain⟩, hno⟩ := h
  have htask : ∀ k (hk : k < tasks.length),
      0 < tasks[k].1 ∧ tasks[k].2 ≤ (C[k]'(hlen ▸ hk)).2.1 ∧
        (C[k]'(hlen ▸ hk)).2.1 + tasks[k].1 = (C[k]'(hlen ▸ hk)).2.2.1 := by
    intro k hk
    have hz : k < (tasks.zip C).length := by simp [← hlen, hk]
    have hmem : (tasks[k], C[k]'(hlen ▸ hk)) ∈ tasks.zip C := by
      have := List.getElem_mem hz
      rwa [List.getElem_zip] at this
    have ht := hzip _ hmem
    simp only [taskOk, Bool.and_eq_true, decide_eq_true_eq] at ht
    exact ⟨ht.1.1, ht.1.2, ht.2⟩
  have hpair := chainOk_pairwise hchain
  have hsumC := chainOk_sum_le hchain
  refine ⟨⟨fun x hx => ?_, hK⟩, ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
    exact (htask k hk).1
  let σ : Task (tasks, K) → ℕ := fun t => (C[t.val]'(hlen ▸ t.isLt)).2.1
  have hdisj : ∀ t t' : Task (tasks, K), t ≠ t' →
      σ t + taskLength (tasks, K) t ≤ σ t' ∨ σ t' + taskLength (tasks, K) t' ≤ σ t := by
    intro t t' hne
    have ht := (htask t.val t.isLt).2.2
    have ht' := (htask t'.val t'.isLt).2.2
    have htC : t.val < C.length := hlen ▸ t.isLt
    have ht'C : t'.val < C.length := hlen ▸ t'.isLt
    have htag : (C[t.val]'htC).1 ≠ (C[t'.val]'ht'C).1 := by
      have hpw := List.pairwise_iff_getElem.mp hpair
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact ne_of_lt (hpw t.val t'.val htC ht'C hlt)
      · exact ne_of_gt (hpw t'.val t.val ht'C htC hgt)
    have hnn := hno _ (List.getElem_mem htC) _ (List.getElem_mem ht'C)
    simp only [nonOverlap, Bool.or_eq_true, decide_eq_true_eq] at hnn
    rcases hnn with (h1 | h2) | h3
    · exact absurd h1 htag
    · left
      simpa only [σ, taskLength, List.get_eq_getElem, ht] using h2
    · right
      simpa only [σ, taskLength, List.get_eq_getElem, ht'] using h3
  refine ⟨σ, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro t t' heq
    by_contra hne
    have hl := (htask t.val t.isLt).1
    have hl' := (htask t'.val t'.isLt).1
    rcases hdisj t t' hne with h1 | h2
    · simp only [taskLength, List.get_eq_getElem] at h1
      omega
    · simp only [taskLength, List.get_eq_getElem] at h2
      omega
  · intro t t' hlt
    have hne : t' ≠ t := fun h => by subst h; exact Nat.lt_irrefl _ hlt
    rcases hdisj t' t hne with h1 | h2
    · exact h1
    · omega
  · intro t
    simpa only [σ, releaseTime, List.get_eq_getElem] using (htask t.val t.isLt).2.1
  · have hsum_eq : ∑ t : Task (tasks, K), (σ t + taskLength (tasks, K) t) =
        (C.map fun x => x.2.2.1).sum := by
      rw [Fin.sum_univ_def]
      congr 1
      refine List.ext_getElem (by simp [hlen]) fun k hk₁ hk₂ => ?_
      have hk : k < tasks.length := by simpa using hk₁
      have htk := (htask k hk).2.2
      simp only [List.getElem_map, List.getElem_finRange, σ, taskLength, List.get_eq_getElem]
      exact htk
    rw [hsum_eq]
    exact hsumC

/-! ### Completeness -/

/-- Build certificate entries from a list of tasks, threading the running completion-time sum. -/
private def certFrom (i : TotalCompletionTimeWithReleaseTimesInstance) (σ : Task i → ℕ)
    (acc : ℕ) : List (Task i) → Certificate
  | [] => []
  | t :: ts =>
      let c := σ t + taskLength i t
      (t.val, σ t, c, acc + c) :: certFrom i σ (acc + c) ts

/-- The certificate constructed from a feasible schedule `σ`. -/
private def certificateOf (i : TotalCompletionTimeWithReleaseTimesInstance) (σ : Task i → ℕ) :
    Certificate :=
  certFrom i σ 0 (List.finRange i.1.length)

private theorem length_certFrom (i : TotalCompletionTimeWithReleaseTimesInstance) (σ : Task i → ℕ)
    (acc : ℕ) (ts : List (Task i)) : (certFrom i σ acc ts).length = ts.length := by
  induction ts generalizing acc with
  | nil => rfl
  | cons t ts ih => simp [certFrom, ih]

private theorem mem_certFrom {i : TotalCompletionTimeWithReleaseTimesInstance} {σ : Task i → ℕ} :
    ∀ {acc : ℕ} {ts : List (Task i)} {e : Entry}, e ∈ certFrom i σ acc ts →
      ∃ t ∈ ts, e.1 = t.val ∧ e.2.1 = σ t ∧ e.2.2.1 = σ t + taskLength i t ∧
        e.2.2.2 ≤ acc + (ts.map fun u => σ u + taskLength i u).sum
  | _, [], _, he => by simp [certFrom] at he
  | acc, t :: ts, e, he => by
      simp only [certFrom, List.mem_cons] at he
      rcases he with rfl | he'
      · refine ⟨t, List.mem_cons_self, rfl, rfl, rfl, ?_⟩
        simp only [List.map_cons, List.sum_cons]
        omega
      · obtain ⟨u, hu, h1, h2, h3, h4⟩ := mem_certFrom he'
        refine ⟨u, List.mem_cons_of_mem _ hu, h1, h2, h3, ?_⟩
        simp only [List.map_cons, List.sum_cons]
        omega

private theorem getElem_certFrom {i : TotalCompletionTimeWithReleaseTimesInstance}
    {σ : Task i → ℕ} :
    ∀ (acc : ℕ) (ts : List (Task i)) (j : ℕ) (hj : j < (certFrom i σ acc ts).length),
      let t := ts[j]'(by rwa [length_certFrom] at hj)
      ((certFrom i σ acc ts)[j]).1 = t.val ∧
        ((certFrom i σ acc ts)[j]).2.1 = σ t ∧
        ((certFrom i σ acc ts)[j]).2.2.1 = σ t + taskLength i t
  | _, [], _, hj => by simp [certFrom] at hj
  | acc, t :: ts, 0, _ => by simp [certFrom]
  | acc, t :: ts, j + 1, hj => by
      simpa [certFrom] using getElem_certFrom (acc + (σ t + taskLength i t)) ts j
        (by simpa [certFrom] using hj)

private theorem chainFrom_certFrom {i : TotalCompletionTimeWithReleaseTimesInstance}
    {σ : Task i → ℕ} {K : ℕ} :
    ∀ (e : Entry) (ts : List (Task i)),
      ts.Pairwise (fun a b => a.val < b.val) →
      (∀ t ∈ ts.head?, e.1 < t.val) →
      e.2.2.2 + (ts.map fun u => σ u + taskLength i u).sum ≤ K →
      chainFrom K e (certFrom i σ e.2.2.2 ts) = true
  | e, [], _, _, hsum => by
      simp only [List.map_nil, List.sum_nil, add_zero] at hsum
      simp [certFrom, chainFrom, hsum]
  | e, t :: ts, hpw, hhead, hsum => by
      obtain ⟨hgt, hpw'⟩ := List.pairwise_cons.mp hpw
      have hlt : e.1 < t.val := hhead t rfl
      simp only [certFrom, chainFrom, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨hlt, trivial⟩, ?_⟩
      refine chainFrom_certFrom (t.val, σ t, σ t + taskLength i t, e.2.2.2 + (σ t + taskLength i t))
        ts hpw' (fun u hu => hgt u (List.mem_of_head? hu)) ?_
      dsimp only
      simp only [List.map_cons, List.sum_cons] at hsum
      omega

/-- **Completeness.** A well-formed feasible instance passes the certificate built from its
schedule. -/
private theorem check_complete {i : TotalCompletionTimeWithReleaseTimesInstance}
    (hw : WellFormed i) {σ : Task i → ℕ}
    (hsched : SequencingToMinimizeWeightedTardiness.IsOneProcessorSchedule (taskLength i) σ)
    (hrel : ∀ t, releaseTime i t ≤ σ t) (hsum : ∑ t, (σ t + taskLength i t) ≤ i.2) :
    check i (certificateOf i σ) = true := by
  have hlen : i.1.length = (certificateOf i σ).length := by
    simp [certificateOf, length_certFrom]
  have hpw : (List.finRange i.1.length).Pairwise fun a b => a.val < b.val := by
    rw [List.pairwise_iff_getElem]
    intro a b _ _ hab
    simpa using hab
  have hsumL : ((List.finRange i.1.length).map fun u => σ u + taskLength i u).sum ≤ i.2 := by
    rwa [← Fin.sum_univ_def]
  have hchain : chainOk i.2 (certificateOf i σ) = true := by
    unfold certificateOf
    cases hfr : List.finRange i.1.length with
    | nil => simp [certFrom, chainOk]
    | cons t ts =>
        rw [hfr] at hpw hsumL
        obtain ⟨hgt, hpw'⟩ := List.pairwise_cons.mp hpw
        simp only [certFrom, zero_add, chainOk, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨trivial, ?_⟩
        refine chainFrom_certFrom (t.val, σ t, σ t + taskLength i t, σ t + taskLength i t)
          ts hpw' (fun u hu => hgt u (List.mem_of_head? hu)) ?_
        simpa only [List.map_cons, List.sum_cons] using hsumL
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨hw.2, hlen, fun p hp => ?_⟩, hchain⟩, fun p hp q hq => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
    have hkl : k < i.1.length := by simp only [List.length_zip, ← hlen, min_self] at hk; exact hk
    have hkc : k < (certificateOf i σ).length := hlen ▸ hkl
    rw [List.getElem_zip]
    have hget := getElem_certFrom (i := i) (σ := σ) 0 (List.finRange i.1.length) k hkc
    simp only [List.getElem_finRange, Fin.cast_mk] at hget
    simp only [taskOk, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨hw.1 _ (List.getElem_mem hkl), ?_⟩, ?_⟩
    · change i.1[k].2 ≤ (certFrom i σ 0 (List.finRange i.1.length))[k].2.1
      rw [hget.2.1]
      exact hrel ⟨k, hkl⟩
    · change (certFrom i σ 0 (List.finRange i.1.length))[k].2.1 + i.1[k].1 =
        (certFrom i σ 0 (List.finRange i.1.length))[k].2.2.1
      rw [hget.2.1, hget.2.2]
      rfl
  · obtain ⟨t, -, hp1, hp2, hp3, -⟩ := mem_certFrom hp
    obtain ⟨t', -, hq1, hq2, hq3, -⟩ := mem_certFrom hq
    simp only [nonOverlap, Bool.or_eq_true, decide_eq_true_eq, hp1, hp2, hp3, hq1, hq2, hq3]
    by_cases heq : t = t'
    · subst heq; left; left; rfl
    · have hne : σ t ≠ σ t' := fun h => heq (hsched.1 h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · left; right; exact hsched.2 t' t hlt
      · right; exact hsched.2 t t' hgt

/-! ### Testing `a + b = c` with the SUBSET-SUM verifier -/

/-- The SUBSET-SUM instance with numbers `a`, `b` and target `c`, normalized to canonical binary. -/
private def sumInstance (a b c : List Bool) : List Bool :=
  delimit (Cslib.Complexity.FramedCNF.normalizeNat c) ++
    (delimit (Cslib.Complexity.FramedCNF.normalizeNat a) ++
      delimit (Cslib.Complexity.FramedCNF.normalizeNat b))

private theorem ssCheck_sumInstance (a b c : List Bool) :
    Cslib.Complexity.Karp.SSVerify.ssCheck (sumInstance a b c) [true, true] =
      decide (decodeNat a + decodeNat b = decodeNat c) := by
  have he : sumInstance a b c =
      Cslib.Complexity.Karp.encodeSS [decodeNat a, decodeNat b] (decodeNat c) := by
    simp [sumInstance, Cslib.Complexity.Karp.encodeSS,
      Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  rw [Bool.eq_iff_iff, he, Cslib.Complexity.Karp.SSVerify.ssCheck_encode]
  simp [Cslib.Complexity.Karp.SSVerify.pick]

/-- Testing `decodeNat (a s) + decodeNat (b s) = decodeNat (c s)` is polynomial-time. -/
private theorem polyAddEq {a b c : List Bool → List Bool} (ha : IsPolyTime a) (hb : IsPolyTime b)
    (hc : IsPolyTime c) :
    IsPolyTime fun s => decide (decodeNat (a s) + decodeNat (b s) = decodeNat (c s)) := by
  have hn := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hs : IsPolyTime fun s => sumInstance (a s) (b s) (c s) :=
    polyPack (hc.comp hn) (polyPack (ha.comp hn)
      ((hb.comp hn).comp Cslib.Complexity.PolynomialEncoding.StreamScan.polyDelimit))
  have h := (Cslib.Complexity.PolynomialEncoding.StreamScan.polyPair hs
    (polyConst [true, true])).comp Cslib.Complexity.Karp.isPolyTime_ssCheck
  have hfun : (fun s => decide (decodeNat (a s) + decodeNat (b s) = decodeNat (c s))) =
      fun s => Cslib.Complexity.Karp.SSVerify.ssCheck (sumInstance (a s) (b s) (c s))
        [true, true] := funext fun s => (ssCheck_sumInstance _ _ _).symm
  rw [hfun]
  exact h

/-! ### The check on raw bit strings -/

private def tagRaw (e : List Bool) : List Bool := firstFrame e
private def startRaw (e : List Bool) : List Bool := firstFrame (afterFrame e)
private def compRaw (e : List Bool) : List Bool := firstFrame (afterFrame (afterFrame e))
private def sumRaw (e : List Bool) : List Bool := afterFrame (afterFrame (afterFrame e))

private def taskOkRaw (_c t e : List Bool) : Bool :=
  !(firstFrame t).isEmpty &&
    !decide (decodeNat (startRaw e) < decodeNat (afterFrame t)) &&
    decide (decodeNat (startRaw e) + decodeNat (firstFrame t) = decodeNat (compRaw e))

private def chainStepRaw (K p q : List Bool) : Bool :=
  if p.isEmpty then
    if q.isEmpty then true
    else decide (decodeNat (sumRaw q) = decodeNat (compRaw q))
  else
    if q.isEmpty then !decide (decodeNat K < decodeNat (sumRaw p))
    else decide (decodeNat (tagRaw p) < decodeNat (tagRaw q)) &&
      decide (decodeNat (sumRaw p) + decodeNat (compRaw q) = decodeNat (sumRaw q))

private def nonOverlapRaw (p q : List Bool) : Bool :=
  decide (decodeNat (tagRaw p) = decodeNat (tagRaw q)) ||
    !decide (decodeNat (startRaw q) < decodeNat (compRaw p)) ||
    !decide (decodeNat (startRaw p) < decodeNat (compRaw q))

private def checkRaw (x w : List Bool) : Bool :=
  !(afterFrame x).isEmpty &&
    all2 taskOkRaw [] (firstFrame x) w &&
    all2 chainStepRaw (afterFrame x) (delimit [] ++ w) (w ++ delimit []) &&
    allF (fun W p => allF nonOverlapRaw p W) w w

/-- The verifier on raw bit-string pairs. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := TotalCompletionTimeWithReleaseTimesInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### Relating the raw check to the decoded check -/

private theorem entry_fields {p : List Bool} {e : Entry} (h : bitDecode (α := Entry) p = some e) :
    decodeNat (tagRaw p) = e.1 ∧ decodeNat (startRaw p) = e.2.1 ∧
      decodeNat (compRaw p) = e.2.2.1 ∧ decodeNat (sumRaw p) = e.2.2.2 ∧ p ≠ [] := by
  obtain ⟨h1, hr1⟩ := decode_pair_fields h
  obtain ⟨h2, hr2⟩ := decode_pair_fields hr1
  obtain ⟨h3, h4⟩ := decode_pair_fields hr2
  refine ⟨Option.some.inj h1, Option.some.inj h2, Option.some.inj h3, Option.some.inj h4, ?_⟩
  rintro rfl
  have h0 : bitDecode (α := Entry) [] = none := rfl
  rw [h0] at h
  cases h

private theorem taskOkRaw_eq {t e : List Bool} {tv : ℕ × ℕ} {ev : Entry}
    (ht : bitDecode (α := ℕ × ℕ) t = some tv) (he : bitDecode (α := Entry) e = some ev) :
    taskOkRaw [] t e = taskOk tv ev := by
  obtain ⟨hl, hr⟩ := decode_pair_fields ht
  obtain ⟨-, hσ, hc, -, -⟩ := entry_fields he
  have hlv : decodeNat (firstFrame t) = tv.1 := Option.some.inj hl
  have hrv : decodeNat (afterFrame t) = tv.2 := Option.some.inj hr
  have hpos : (!(firstFrame t).isEmpty) = decide (0 < tv.1) := by
    rw [← hlv]
    cases firstFrame t <;> simp [decodeNat_eq_zero_iff, Nat.pos_iff_ne_zero]
  simp only [taskOkRaw, taskOk, hpos, hlv, hrv, hσ, hc]
  by_cases hle : tv.2 ≤ ev.2.1
  · simp [hle, Nat.not_lt.mpr hle]
  · simp [hle, Nat.lt_of_not_le hle]

private theorem nonOverlapRaw_eq {p q : List Bool} {ep eq : Entry}
    (hp : bitDecode (α := Entry) p = some ep) (hq : bitDecode (α := Entry) q = some eq) :
    nonOverlapRaw p q = nonOverlap ep eq := by
  obtain ⟨hp1, hp2, hp3, -, -⟩ := entry_fields hp
  obtain ⟨hq1, hq2, hq3, -, -⟩ := entry_fields hq
  simp only [nonOverlapRaw, nonOverlap, hp1, hp2, hp3, hq1, hq2, hq3]
  by_cases h1 : ep.2.2.1 ≤ eq.2.1 <;> by_cases h2 : eq.2.2.1 ≤ ep.2.1
  · simp [h1, h2, Nat.not_lt.mpr h1, Nat.not_lt.mpr h2]
  · simp [h1, h2, Nat.not_lt.mpr h1, Nat.lt_of_not_le h2]
  · simp [h1, h2, Nat.lt_of_not_le h1, Nat.not_lt.mpr h2]
  · simp [h1, h2, Nat.lt_of_not_le h1, Nat.lt_of_not_le h2]

private theorem chain_zip_eq (K : List Bool) {kv : ℕ} (hK : bitDecode (α := ℕ) K = some kv) :
    ∀ {b : List Bool} {e : Entry} {bs : List (List Bool)} {C : Certificate},
      bitDecode (α := Entry) b = some e →
      List.Forall₂ (fun x y => bitDecode (α := Entry) x = some y) bs C →
      ((b :: bs).zip (bs ++ [[]])).all (fun pr => chainStepRaw K pr.1 pr.2) = chainFrom kv e C
  | b, e, [], [], hb, _ => by
      obtain ⟨-, -, -, hs, hne⟩ := entry_fields hb
      have hKv : decodeNat K = kv := Option.some.inj hK
      have hbe : b.isEmpty = false := by simpa using hne
      simp only [List.nil_append, List.zip_cons_cons, List.zip_nil_left, List.all_cons,
        List.all_nil, Bool.and_true, chainStepRaw, chainFrom, hbe, Bool.false_eq_true, ↓reduceIte,
        List.isEmpty_nil, hKv, hs]
      by_cases hle : e.2.2.2 ≤ kv
      · simp [hle, Nat.not_lt.mpr hle]
      · simp [hle, Nat.lt_of_not_le hle]
  | b, e, b' :: bs, e' :: C, hb, List.Forall₂.cons hb' hbs => by
      obtain ⟨hk, -, -, hs, hne⟩ := entry_fields hb
      obtain ⟨hk', -, hc', hs', hne'⟩ := entry_fields hb'
      have hbe : b.isEmpty = false := by simpa using hne
      have hbe' : b'.isEmpty = false := by simpa using hne'
      simp only [List.cons_append, List.zip_cons_cons, List.all_cons, chainFrom]
      rw [chain_zip_eq K hK hb' hbs]
      simp only [chainStepRaw, hbe, hbe', Bool.false_eq_true, ↓reduceIte, hk, hk', hs, hc', hs']

private theorem chainRaw_eq {K w : List Bool} {kv : ℕ} {C : Certificate}
    (hK : bitDecode (α := ℕ) K = some kv) (hw : bitDecode (α := Certificate) w = some C) :
    all2 chainStepRaw K (delimit [] ++ w) (w ++ delimit []) = chainOk kv C := by
  change (undelimitBlocks w).bind (List.mapM bitDecode) = some C at hw
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hw
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb]
  have h1 : delimit [] ++ (bs.map delimit).flatten = (([] :: bs).map delimit).flatten := by simp
  have h2 : (bs.map delimit).flatten ++ delimit [] = ((bs ++ [[]]).map delimit).flatten := by simp
  rw [h1, h2, all2_frames]
  simp only [List.length_cons, List.length_append, List.length_nil, decide_true, Bool.true_and]
  cases hf with
  | nil => simp [chainStepRaw, chainOk]
  | cons hbe hbs =>
      rename_i b e bs' C'
      obtain ⟨-, -, hc, hs, hne⟩ := entry_fields hbe
      have hbn : b.isEmpty = false := by simpa using hne
      simp only [List.cons_append, List.zip_cons_cons, List.all_cons, chainOk]
      rw [chain_zip_eq K hK hbe hbs]
      simp only [chainStepRaw, List.isEmpty_nil, ↓reduceIte, hbn, Bool.false_eq_true, hc, hs]

private theorem checkRaw_eq {x w : List Bool} {i : TotalCompletionTimeWithReleaseTimesInstance}
    {C : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some C) :
    checkRaw x w = check i C := by
  obtain ⟨tasks, K⟩ := i
  obtain ⟨htasks, hK⟩ := decode_pair_fields hx
  have hKv : decodeNat (afterFrame x) = K := Option.some.inj hK
  have hpos : (!(afterFrame x).isEmpty) = decide (0 < K) := by
    rw [← hKv]
    cases afterFrame x <;> simp [decodeNat_eq_zero_iff, Nat.pos_iff_ne_zero]
  simp only [checkRaw, check, hpos]
  rw [all2_decode htasks hw (fun _ _ _ _ ht he => taskOkRaw_eq ht he),
    chainRaw_eq hK hw,
    allF_decode hw (fun _ _ hp => by rw [allF_decode hw (fun _ _ hq => nonOverlapRaw_eq hp hq)])]

private theorem verify_of_decode {x w : List Bool}
    {i : TotalCompletionTimeWithReleaseTimesInstance} {C : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some C) :
    verify (x, w) = check i C := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

/-! ### The verifier is polynomial-time -/

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hE := polyIsEmpty
  have hnil := polyConst []
  have htrue : IsPolyTime fun _ : List Bool => true := hnil.comp hE
  have htag : IsPolyTime tagRaw := hF
  have hstart : IsPolyTime startRaw := hA.comp hF
  have hcomp : IsPolyTime compRaw := (hA.comp hA).comp hF
  have hsum : IsPolyTime sumRaw := (hA.comp hA).comp hA
  have ht := hA.comp hF
  have he := hA.comp hA
  have hTaskOk : IsPolyTime fun s => taskOkRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.and
      (combine Bool.and (polyNotB ((ht.comp hF).comp hE))
        (polyNotB (polyNatLt (he.comp hstart) (ht.comp hA))))
      (polyAddEq (he.comp hstart) (ht.comp hF) (he.comp hcomp))
  have hChainStep : IsPolyTime fun s => chainStepRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyIteB (ht.comp hE)
      (polyIteB (he.comp hE) htrue (polyNatEq (he.comp hsum) (he.comp hcomp)))
      (polyIteB (he.comp hE) (polyNotB (polyNatLt hF (ht.comp hsum)))
        (combine Bool.and (polyNatLt (ht.comp htag) (he.comp htag))
          (polyAddEq (ht.comp hsum) (he.comp hcomp) (he.comp hsum))))
  have hNO : IsPolyTime fun s => nonOverlapRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or
      (combine Bool.or (polyNatEq (hF.comp htag) (hA.comp htag))
        (polyNotB (polyNatLt (hA.comp hstart) (hF.comp hcomp))))
      (polyNotB (polyNatLt (hF.comp hstart) (hA.comp hcomp)))
  have hRow : IsPolyTime fun s => allF nonOverlapRaw (afterFrame s) (firstFrame s) :=
    polyAllF hNO hA hF
  exact combine Bool.and
    (combine Bool.and
      (combine Bool.and (polyNotB ((hX.comp hA).comp hE))
        (polyAll2 hTaskOk hnil (hX.comp hF) hW))
      (polyAll2 hChainStep (hX.comp hA) (polyPack hnil hW)
        (Cslib.Complexity.PolynomialEncoding.StreamScan.polyAppend hW (polyConst (delimit [])))))
    (polyAllF (P := fun W p => allF nonOverlapRaw p W) hRow hW hW)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable TotalCompletionTimeWithReleaseTimesInstance :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      polyDecodable_nat
  have hcert : PolyDecodable Certificate :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-! ### The certificate is short -/

private theorem length_encode_cert_le (C : Certificate) (m : ℕ)
    (h : ∀ e ∈ C, e.1.size ≤ m ∧ e.2.1.size ≤ m ∧ e.2.2.1.size ≤ m ∧ e.2.2.2.size ≤ m) :
    (bitEncode C).length ≤ C.length * (14 * m + 7) := by
  induction C with
  | nil => change (0 : ℕ) ≤ _; exact Nat.zero_le _
  | cons e C ih =>
      obtain ⟨h1, h2, h3, h4⟩ := h e (by simp)
      have hC := ih fun e' he' => h e' (by simp [he'])
      change (delimit (delimit (bitEncode e.1) ++ (delimit (bitEncode e.2.1) ++
        (delimit (bitEncode e.2.2.1) ++ bitEncode e.2.2.2))) ++ bitEncode C).length ≤ _
      simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
        List.length_cons, Nat.add_mul]
      omega

/-- **The certificate is short.** The certificate built from a feasible schedule has at most
`21 (|x| + 1)²` bits on any encoding `x` of the instance. -/
private theorem length_certificateOf_le {x : List Bool}
    {i : TotalCompletionTimeWithReleaseTimesInstance} (hx : bitDecode x = some i)
    {σ : Task i → ℕ} (hsum : ∑ t, (σ t + taskLength i t) ≤ i.2) :
    (bitEncode (certificateOf i σ)).length ≤ 21 * (x.length + 1) ^ 2 := by
  obtain ⟨tasks, K⟩ := i
  obtain ⟨p, r, rfl, hp, hr⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  set y := (delimit p ++ r).length + 1
  have hn : tasks.length ≤ y := by
    have := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hp
    simp only [y, List.length_append, length_delimit]
    omega
  have hK : K.size ≤ y := by
    have hs : (decodeNat r).size ≤ r.length + 1 := by
      rw [← BinaryNatEncoding.length_encodeNat,
        ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
      exact Cslib.Complexity.FramedCNF.length_normalizeNat_le r
    have hKv : decodeNat r = K := Option.some.inj hr
    rw [hKv] at hs
    simp only [y, List.length_append, length_delimit]
    omega
  have hsumL :
      ((List.finRange tasks.length).map fun u => σ u + taskLength (tasks, K) u).sum ≤ K := by
    rwa [← Fin.sum_univ_def]
  have hlen : (certificateOf (tasks, K) σ).length = tasks.length := by
    simp [certificateOf, length_certFrom]
  have hent : ∀ e ∈ certificateOf (tasks, K) σ,
      e.1.size ≤ y ∧ e.2.1.size ≤ y ∧ e.2.2.1.size ≤ y ∧ e.2.2.2.size ≤ y := by
    intro e he
    obtain ⟨t, -, h1, h2, h3, h4⟩ := mem_certFrom he
    simp only [zero_add] at h4
    have hts : t.val.size ≤ t.val := Nat.size_le.mpr Nat.lt_two_pow_self
    have hcK : σ t + taskLength (tasks, K) t ≤ K := by
      have hm : σ t + taskLength (tasks, K) t ∈
          (List.finRange tasks.length).map fun u => σ u + taskLength (tasks, K) u :=
        List.mem_map_of_mem (List.mem_finRange t)
      exact (List.le_sum_of_mem hm).trans hsumL
    refine ⟨by rw [h1]; have ht : t.val < tasks.length := t.isLt; omega,
      (Nat.size_le_size (by omega : e.2.1 ≤ K)).trans hK,
      (Nat.size_le_size (by omega : e.2.2.1 ≤ K)).trans hK,
      (Nat.size_le_size (h4.trans hsumL)).trans hK⟩
  have hle := length_encode_cert_le (certificateOf (tasks, K) σ) y hent
  rw [hlen] at hle
  have hy1 : 1 ≤ y := by omega
  calc (bitEncode (certificateOf (tasks, K) σ)).length
      ≤ tasks.length * (14 * y + 7) := hle
    _ ≤ y * (14 * y + 7) := Nat.mul_le_mul_right _ hn
    _ ≤ 21 * y ^ 2 := by nlinarith

/-- **SEQUENCING TO MINIMIZE TOTAL COMPLETION TIME WITH RELEASE TIMES belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem totalCompletionTimeWithReleaseTimes_mem_NP :
    totalCompletionTimeWithReleaseTimesDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 21 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := TotalCompletionTimeWithReleaseTimesInstance) x with
  | none =>
      simp [totalCompletionTimeWithReleaseTimesDec, hx, verify]
  | some i =>
      simp only [totalCompletionTimeWithReleaseTimesDec, hx, decide_eq_true_eq]
      constructor
      · rintro ⟨hw, σ, hsched, hrel, hsum⟩
        refine ⟨bitEncode (certificateOf i σ), ?_, ?_⟩
        · simpa using length_certificateOf_le hx hsum
        · rw [verify_of_decode hx (bitDecode_bitEncode _)]
          exact check_complete hw hsched hrel hsum
      · rintro ⟨w, -, hv⟩
        cases hw : bitDecode (α := Certificate) w with
        | none => simp [verify, hw] at hv
        | some C =>
            rw [verify_of_decode hx hw] at hv
            exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.TotalCompletionTimeWithReleaseTimes
