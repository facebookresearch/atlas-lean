/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultiPurposeJobShopThreeJobsDefs
public import CSLibExt.Complexity.NPComplete.ThreeProcessorEqualLengthJobShopMemNP
public import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic

/-!
# Checking a multipurpose job-shop schedule in polynomial time

This module defines `scheduleCheck`, a check of an encoded list of indices and a table of machines
and start times against the jobs of an MPM job-shop instance. It accepts exactly when the list of
indices covers the table, the table has the shape of the jobs and the table gives an MPM job-shop
schedule (`scheduleCheck_iff`), and it runs in polynomial time (`polyScheduleCheck`).
-/

namespace MetaMathlibExt.Complexity.NPComplete.MPMJobShopScheduleCheck

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst)
open ResourceConstrainedScheduling (polyAddEq)
open JobShopScheduling (JobShopSchedulingInstance Task)
open MultiPurposeJobShopThreeJobs (MPMJobShopInstance Operation opLength eligible
  IsMPMJobShopSchedule)
open ThreeProcessorEqualLengthJobShop (covers Covers covers_iff allTasks allTasks_iff key
  key_eq readAt polyAllTasks polyCovers)

-- For the operations with keys `p` and `q`: their lengths and eligible machines come from `jobs`,
-- their machines and start times from `tab`. Distinct operations of positive length on one machine
-- do not overlap, and the next operation of a job starts after the previous one completes.
private def pairOk (jobs tab p q : Bits) : Bool :=
  let o := frameAt (afterFrame p) (frameAt (firstFrame p) jobs)
  let o' := frameAt (afterFrame q) (frameAt (firstFrame q) jobs)
  let e := frameAt (afterFrame p) (frameAt (firstFrame p) tab)
  let e' := frameAt (afterFrame q) (frameAt (firstFrame q) tab)
  let after := !decide (decodeNat (afterFrame e') <
    decodeNat (encodeNat (decodeNat (afterFrame e) + decodeNat (firstFrame o))))
  let before := !decide (decodeNat (afterFrame e) <
    decodeNat (encodeNat (decodeNat (afterFrame e') + decodeNat (firstFrame o'))))
  let sameJob := decide (decodeNat (firstFrame p) = decodeNat (firstFrame q))
  (sameJob && decide (decodeNat (afterFrame p) = decodeNat (afterFrame q)) ||
      !decide (decodeNat (firstFrame e) = decodeNat (firstFrame e')) ||
      decide (decodeNat (firstFrame o) = 0) || decide (decodeNat (firstFrame o') = 0) ||
      after || before) &&
    (!(sameJob && decide (decodeNat (afterFrame p) + 1 = decodeNat (afterFrame q))) || after)

-- For the operation with key `p`, with the indices, the jobs and the table in `z`: its machine is
-- eligible, and `pairOk` holds against every operation.
private def opOk (z p : Bits) : Bool :=
  anyF (fun m M => decide (decodeNat M = decodeNat m))
      (firstFrame (frameAt (afterFrame p) (frameAt (firstFrame p) (afterFrame (afterFrame z)))))
      (afterFrame (frameAt (afterFrame p) (frameAt (firstFrame p) (firstFrame (afterFrame z))))) &&
    allTasks (fun y q => pairOk (firstFrame (afterFrame y)) (afterFrame (afterFrame y))
      (firstFrame y) q) (delimit p ++ afterFrame z) (firstFrame z) (afterFrame (afterFrame z))

-- The check reads the encoded jobs, an encoded list of indices and the encoded table, with one row
-- per job holding one pair (machine, start time) per operation. It checks that the list of indices
-- covers the table and that the table has the shape of the jobs, and it runs `allTasks` over every
-- operation and, inside, over every operation again.
/-- **Checking a multipurpose job-shop schedule.** Let $x$ be a bit string that encodes the jobs of
an MPM job-shop instance, $r$ a bit string that encodes a list $N$ of natural numbers and $s$ a bit
string that encodes a table $T$, a list of rows of pairs of natural numbers. The check accepts
exactly when every positive entry of $N$ has its predecessor in $N$, the number of rows of $T$ and
the length of every row lie in $N$, every row is nonempty, $T$ has one row of the same length for
every job, and $T$ gives an MPM job-shop schedule: the operation at position $k$ of job $j$ runs
on the machine $a$ and starts at the time $\sigma$ given by the pair $(a, \sigma)$ at position $k$
of row $j$ of $T$; every operation runs on one of its eligible machines; two distinct operations
of positive length on the same machine do not overlap; and every operation of a job starts no
earlier than the previous operation of the job completes. -/
public def scheduleCheck (jobs r tab : Bits) : Bool :=
  covers r tab && all2 (fun _ row job => all2 (fun _ _ _ => true) [] row job) [] tab jobs &&
    allTasks opOk (delimit r ++ (delimit jobs ++ tab)) r tab

-- The table has the shape of the jobs.
private theorem shape_iff {jobs tab : Bits} {i : MPMJobShopInstance} {T : List (List (ℕ × ℕ))}
    (hj : bitDecode jobs = some i.2.1) (ht : bitDecode tab = some T) :
    all2 (fun _ row job => all2 (fun _ _ _ => true) [] row job) [] tab jobs = true ↔
      List.Forall₂ (fun row job => row.length = job.length) T i.2.1 := by
  rw [all2_decode (Q := fun row (job : List (ℕ × List ℕ)) => decide (row.length = job.length))
    ht hj (fun x y row job hx hy => by rw [all2_decode hx hy (fun _ _ _ _ _ _ => rfl)]; simp),
    List.forall₂_iff_zip]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Prod.forall]

-- Quantifying over the tasks of the table is quantifying over the operations of the jobs.
@[nolint docBlame]
public theorem forall_task_iff {i : MPMJobShopInstance} {T : List (List (ℕ × ℕ))}
    (hs : List.Forall₂ (fun row job => row.length = job.length) T i.2.1) (Q : ℕ → ℕ → Prop) :
    (∀ t : Task ((0, T, 0) : JobShopSchedulingInstance), Q t.1 t.2) ↔
      ∀ o : Operation i, Q o.1 o.2 := by
  obtain ⟨hl, hrow⟩ := List.forall₂_iff_get.mp hs
  constructor
  · rintro h ⟨j, k⟩
    have hj : j.val < T.length := by rw [hl]; exact j.2
    exact h ⟨⟨j, hj⟩, ⟨k, by rw [hrow j hj j.2]; exact k.2⟩⟩
  · rintro h ⟨j, k⟩
    have hj : j.val < i.2.1.length := by rw [← hl]; exact j.2
    exact h ⟨⟨j, hj⟩, ⟨k, by rw [← hrow j j.2 hj]; exact k.2⟩⟩

private theorem op_eq_iff {i : MPMJobShopInstance} (o o' : Operation i) :
    o = o' ↔ o.1.val = o'.1.val ∧ o.2.val = o'.2.val := by
  refine ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun ⟨h₁, h₂⟩ => ?_⟩
  obtain ⟨j, k⟩ := o
  obtain ⟨j', k'⟩ := o'
  obtain rfl := Fin.ext h₁
  exact congrArg _ (Fin.ext h₂)

-- The four fields of an operation, read from the encoded jobs and table at its key.
@[nolint docBlame]
public theorem fields {jobs tab : Bits} {i : MPMJobShopInstance} {T : List (List (ℕ × ℕ))}
    (hj : bitDecode jobs = some i.2.1) (ht : bitDecode tab = some T)
    (hs : List.Forall₂ (fun row job => row.length = job.length) T i.2.1) (o : Operation i) :
    decodeNat (firstFrame (frameAt (encodeNat o.2) (frameAt (encodeNat o.1) tab))) =
        ((T.getD o.1 []).getD o.2 (0, 0)).1 ∧
      decodeNat (afterFrame (frameAt (encodeNat o.2) (frameAt (encodeNat o.1) tab))) =
        ((T.getD o.1 []).getD o.2 (0, 0)).2 ∧
      decodeNat (firstFrame (frameAt (encodeNat o.2) (frameAt (encodeNat o.1) jobs))) =
        opLength i o ∧
      bitDecode (afterFrame (frameAt (encodeNat o.2) (frameAt (encodeNat o.1) jobs))) =
        some (eligible i o) := by
  obtain ⟨hl, hrow⟩ := List.forall₂_iff_get.mp hs
  have h₁ : o.1.val < T.length := by rw [hl]; exact o.1.2
  have h₂ : o.2.val < (T.get ⟨o.1, h₁⟩).length := by rw [hrow o.1 h₁ o.1.2]; exact o.2.2
  obtain ⟨ha, hb⟩ := decode_pair_fields (readAt (readAt ht ⟨o.1, h₁⟩) ⟨o.2, h₂⟩)
  obtain ⟨hc, hd⟩ := decode_pair_fields (readAt (readAt hj o.1) o.2)
  have he : (T.getD o.1 []).getD o.2 (0, 0) = (T.get ⟨o.1, h₁⟩).get ⟨o.2, h₂⟩ := by
    rw [List.getD_eq_getElem _ _ h₁]
    simp only [List.get_eq_getElem] at h₂ ⊢
    rw [List.getD_eq_getElem _ _ h₂]
  exact ⟨by rw [he]; exact Option.some.inj ha, by rw [he]; exact Option.some.inj hb,
    Option.some.inj hc, hd⟩

private theorem pairOk_iff {jobs tab : Bits} {i : MPMJobShopInstance} {T : List (List (ℕ × ℕ))}
    (hj : bitDecode jobs = some i.2.1) (ht : bitDecode tab = some T)
    (hs : List.Forall₂ (fun row job => row.length = job.length) T i.2.1) (o o' : Operation i) :
    let a := fun t : Operation i => ((T.getD t.1 []).getD t.2 (0, 0)).1
    let σ := fun t : Operation i => ((T.getD t.1 []).getD t.2 (0, 0)).2
    pairOk jobs tab (delimit (encodeNat o.1) ++ encodeNat o.2)
        (delimit (encodeNat o'.1) ++ encodeNat o'.2) = true ↔
      (o ≠ o' → a o = a o' → 0 < opLength i o → 0 < opLength i o' →
          σ o + opLength i o ≤ σ o' ∨ σ o' + opLength i o' ≤ σ o) ∧
        (o.1.val = o'.1.val → o.2.val + 1 = o'.2.val → σ o + opLength i o ≤ σ o') := by
  obtain ⟨ha, hb, hc, -⟩ := fields hj ht hs o
  obtain ⟨ha', hb', hc', -⟩ := fields hj ht hs o'
  simp only [pairOk, firstFrame_delimit, afterFrame_delimit, decode_encodeNat, ha, hb, hc, ha',
    hb', hc', ne_eq, op_eq_iff, Bool.not_and, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, not_lt, Nat.pos_iff_ne_zero]
  tauto

public theorem scheduleCheck_iff {jobs r tab : Bits} {i : MPMJobShopInstance} {ns : List ℕ}
    {T : List (List (ℕ × ℕ))} (hj : bitDecode jobs = some i.2.1) (hr : bitDecode r = some ns)
    (ht : bitDecode tab = some T) :
    scheduleCheck jobs r tab = true ↔
      Covers ns (0, T, 0) ∧ List.Forall₂ (fun row job => row.length = job.length) T i.2.1 ∧
        IsMPMJobShopSchedule i (fun t => ((T.getD t.1 []).getD t.2 (0, 0)).1)
          (fun t => ((T.getD t.1 []).getD t.2 (0, 0)).2) := by
  rw [scheduleCheck, Bool.and_eq_true, Bool.and_eq_true, covers_iff (i := (0, T, 0)) hr ht,
    shape_iff hj ht, and_assoc]
  refine and_congr_right fun hc => and_congr_right fun hs => ?_
  rw [allTasks_iff (i := (0, T, 0)) hr ht hc]
  simp only [key_eq]
  rw [forall_task_iff hs (fun j k => opOk _ (delimit (encodeNat j) ++ encodeNat k) = true)]
  have hop (o : Operation i) :
      opOk (delimit r ++ (delimit jobs ++ tab)) (delimit (encodeNat o.1) ++ encodeNat o.2) =
          true ↔
        ((T.getD o.1 []).getD o.2 (0, 0)).1 ∈ eligible i o ∧ ∀ o' : Operation i,
          pairOk jobs tab (delimit (encodeNat o.1) ++ encodeNat o.2)
            (delimit (encodeNat o'.1) ++ encodeNat o'.2) = true := by
    obtain ⟨ha, -, -, hd⟩ := fields hj ht hs o
    simp only [opOk, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true]
    rw [allTasks_iff (i := (0, T, 0)) hr ht hc]
    simp only [key_eq, firstFrame_delimit, afterFrame_delimit]
    rw [forall_task_iff hs (fun j k => pairOk jobs tab _ (delimit (encodeNat j) ++ encodeNat k) =
      true), anyF_decode (Q := fun M => decide (M = ((T.getD o.1 []).getD o.2 (0, 0)).1)) hd
      (fun b M hb => by rw [Option.some.inj hb, ha])]
    simp
  simp only [hop, pairOk_iff hj ht hs, forall_and]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h j k k' hk
    exact h ⟨j, k⟩ ⟨j, k'⟩ rfl hk.symm
  · rintro h ⟨j, k⟩ ⟨j', k'⟩ hj' hk
    obtain rfl := Fin.ext hj'
    exact h j k k' hk.symm

public theorem polyScheduleCheck {jobs r tab : Bits → Bits} (hj : IsPolyTime jobs)
    (hr : IsPolyTime r) (ht : IsPolyTime tab) :
    IsPolyTime fun s => scheduleCheck (jobs s) (r s) (tab s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have htrue : IsPolyTime fun _ : Bits => true := polyHead (polyConst [true])
  -- `pairOk` on four computed bit strings
  have hpair {jobs tab p q : Bits → Bits} (hj : IsPolyTime jobs) (ht : IsPolyTime tab)
      (hp : IsPolyTime p) (hq : IsPolyTime q) :
      IsPolyTime fun s => pairOk (jobs s) (tab s) (p s) (q s) := by
    have ho := polyFrameAt (hp.comp hA) (polyFrameAt (hp.comp hF) hj)
    have ho' := polyFrameAt (hq.comp hA) (polyFrameAt (hq.comp hF) hj)
    have he := polyFrameAt (hp.comp hA) (polyFrameAt (hp.comp hF) ht)
    have he' := polyFrameAt (hq.comp hA) (polyFrameAt (hq.comp hF) ht)
    have hafter := polyNotB (polyNatLt (he'.comp hA) (polyEncodeAdd (he.comp hA) (ho.comp hF)))
    have hbefore := polyNotB (polyNatLt (he.comp hA) (polyEncodeAdd (he'.comp hA) (ho'.comp hF)))
    have hsame := polyNatEq (hp.comp hF) (hq.comp hF)
    have hmach := combine Bool.or (combine Bool.or (combine Bool.or (combine Bool.or
      (combine Bool.or (combine Bool.and hsame (polyNatEq (hp.comp hA) (hq.comp hA)))
        (polyNotB (polyNatEq (he.comp hF) (he'.comp hF))))
        (polyNatEq (ho.comp hF) (polyConst []))) (polyNatEq (ho'.comp hF) (polyConst [])))
      hafter) hbefore
    have hnext := combine Bool.or (polyNotB (combine Bool.and hsame
      (polyAddEq (hp.comp hA) (polyConst (encodeNat 1)) (hq.comp hA)))) hafter
    exact combine Bool.and hmach hnext
  have hop {z p : Bits → Bits} (hz : IsPolyTime z) (hp : IsPolyTime p) :
      IsPolyTime fun s => opOk (z s) (p s) := by
    have hjobs := (hz.comp hA).comp hF
    have htab := (hz.comp hA).comp hA
    have helig := polyAnyF (P := fun m M => decide (decodeNat M = decodeNat m))
      (polyNatEq hA hF)
      ((polyFrameAt (hp.comp hA) (polyFrameAt (hp.comp hF) htab)).comp hF)
      ((polyFrameAt (hp.comp hA) (polyFrameAt (hp.comp hF) hjobs)).comp hA)
    refine combine Bool.and helig (polyAllTasks ?_ (polyPack hp (hz.comp hA)) (hz.comp hF) htab)
    intro y q hy hq
    exact hpair ((hy.comp hA).comp hF) ((hy.comp hA).comp hA) (hy.comp hF) hq
  exact combine Bool.and (combine Bool.and (polyCovers hr ht)
    (polyAll2 (P := fun _ row job => all2 (fun _ _ _ => true) [] row job)
      (polyAll2 (P := fun _ _ _ => true) htrue (polyConst []) (hA.comp hF) (hA.comp hA))
      (polyConst []) ht hj))
    (polyAllTasks (fun hz hp => hop hz hp) (polyPack hr (polyPack hj ht)) hr ht)

end MetaMathlibExt.Complexity.NPComplete.MPMJobShopScheduleCheck
