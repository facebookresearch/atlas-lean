/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultiPurposeUnitJobShopWeightedTardinessDefs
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
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# MULTIPURPOSE-MACHINE JOB SHOP JMPM2|p_ij=1|Σw_iT_i belongs to NP

This module proves `multiPurposeUnitJobShopWeightedTardiness_mem_NP`.

Every operation of a well-formed instance `i = ((m, jobs, K), dw)` has length `1`. Compressing the
start times of a feasible schedule `(a, σ)` to their ranks in the finite image of `σ` preserves
machine eligibility, machine non-overlap and job precedence, never increases any completion time,
and keeps every start time below the total number `N` of operations (`exists_bounded_schedule`).
Hence every job `j` has completion time `C_j ≤ N` and tardiness `T_j = C_j - d_j ≤ N`.

A certificate is a list of job records `(idx, C, T, P, S, ops, ms)`, one per job in order:
* `idx` is a strictly increasing job key (`0, 1, …, n - 1` in the canonical certificate);
* `ops` lists the `(machine, start)` pair for each operation of the job;
* `C` is the completion time of the job's last operation (`σ_{last} + 1`), `T = C - d` is its
  tardiness, `P = w * T` is its weighted tardiness, and `S` is the running sum of `P` through this
  job;
* `ms` is the list of `T` partial multiples `0, w, …, (T - 1) * w` witnessing `P = w * T`.

The verifier checks instance well-formedness (`m = 2`, every job nonempty, every operation of
length `1` with a nonempty eligible set in `{1, 2}`, and `dw.length = jobs.length`), machine
eligibility, strict increase of start times along each job ending at `C - 1`, pairwise disjointness
of `(machine, start)` across jobs with distinct `idx`, `T = C - d`, `P = w * T` via `ms`, strict
increase of `idx`, and the running sum ending at `S ≤ K` (or vacuously `0 ≤ K` when there are no
jobs). On raw bit strings, the checks are composed from the frame loops and binary comparisons of
`Cslib.Complexity.PolynomialEncoding.FrameLoop` and the SUBSET-SUM verifier
`Cslib.Complexity.Karp.SSVerify.ssCheck` for `a + b = c` (`polyNatAdd`, adapted from
`CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP`, together with its raw framing
and list-length bound pattern). A yes-instance `x` has a certificate of at most
`200 * (|x| + 1) ^ 3` bits (`length_certificate_le`).

Source:
NP membership is derived here for the decision problem defined in
`CSLibExt.Complexity.NPComplete.MultiPurposeUnitJobShopWeightedTardinessDefs`, which cites
V. G. Timkovsky, "Is a unit-time job shop not easier than identical parallel machines?",
Discrete Applied Mathematics 85 (1998), 149-162, doi:10.1016/S0166-218X(98)00032-8
(not read; unverified);
P. Brucker and S. Knust, *Complexity results for scheduling problems*,
http://www2.informatik.uni-osnabrueck.de/knust/class/ (not read; unverified);
P. Brucker, *Scheduling Algorithms*, 4th ed., Springer (2004), Chapter 10 (not read; unverified).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultiPurposeUnitJobShopWeightedTardiness

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MultiPurposeJobShopThreeJobs (MPMJobShopInstance Operation opLength eligible
  IsMPMJobShopSchedule MPMWellFormed)
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### Time compression for unit-time MPM job shops -/

-- Every feasible schedule of a well-formed unit-time instance compresses to one with every start
-- time below the total number of operations.
private theorem exists_bounded_schedule {i : MultiPurposeUnitJobShopWeightedTardinessInstance}
    (hw : WellFormed i) (hf : MultiPurposeUnitJobShopWeightedTardinessFeasible i) :
    ∃ a σ : Operation i.1 → ℕ, IsMPMJobShopSchedule i.1 a σ ∧
      (∀ t, σ t < (i.1.2.1.map List.length).sum) ∧
      ∃ C : Fin i.1.2.1.length → ℕ,
        (∀ j (k : Fin (i.1.2.1.get j).length), k.1 + 1 = (i.1.2.1.get j).length →
          C j = σ ⟨j, k⟩ + 1) ∧
        ∑ j : Fin i.1.2.1.length,
          (i.2.getD j (0, 0)).2 * (C j - (i.2.getD j (0, 0)).1) ≤ i.1.2.2 := by
  classical
  obtain ⟨a, σ, hsch, C, hC, hK⟩ := hf
  have hop : ∀ t : Operation i.1, opLength i.1 t = 1 := fun t =>
    hw.2.1 _ (List.get_mem _ _) _ (List.get_mem _ _)
  let S : Finset ℕ := Finset.univ.image σ
  let σ' : Operation i.1 → ℕ := fun t => (S.filter (· < σ t)).card
  have hσ'_le : ∀ t, σ' t ≤ σ t := fun t => by
    have hsub : S.filter (· < σ t) ⊆ Finset.range (σ t) := fun x hx =>
      Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
    exact (Finset.card_le_card hsub).trans (by simp)
  have hcard : Fintype.card (Operation i.1) = (i.1.2.1.map List.length).sum := by
    rw [Fintype.card_sigma]
    simp [Fintype.card_fin]
  have hσ'_lt : ∀ t, σ' t < (i.1.2.1.map List.length).sum := fun t => by
    have hmem : σ t ∈ S := Finset.mem_image_of_mem σ (Finset.mem_univ t)
    have hss : S.filter (· < σ t) ⊂ S := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun he => ?_⟩
      have := Finset.mem_filter.mp (he.symm ▸ hmem)
      exact lt_irrefl _ this.2
    have hlt := Finset.card_lt_card hss
    have hle : S.card ≤ (i.1.2.1.map List.length).sum := by
      rw [← hcard]
      exact Finset.card_image_le
    exact hlt.trans_le hle
  have hσ'_mono : ∀ {t t'}, σ t < σ t' → σ' t + 1 ≤ σ' t' := by
    intro t t' hlt
    have hss : S.filter (· < σ t) ⊂ S.filter (· < σ t') := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx => ?_, fun he => ?_⟩
      · obtain ⟨hxS, hxlt⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr ⟨hxS, hxlt.trans hlt⟩
      · have hmem : σ t ∈ S.filter (· < σ t') :=
          Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem σ (Finset.mem_univ t), hlt⟩
        have := Finset.mem_filter.mp (he.symm ▸ hmem)
        exact lt_irrefl _ this.2
    exact Finset.card_lt_card hss
  have hsch' : IsMPMJobShopSchedule i.1 a σ' := by
    refine ⟨hsch.1, ?_, ?_⟩
    · intro t t' hne ha h1 h2
      have h := hsch.2.1 t t' hne ha h1 h2
      rw [hop t, hop t'] at h ⊢
      rcases h with h | h
      · exact Or.inl (hσ'_mono (by omega))
      · exact Or.inr (hσ'_mono (by omega))
    · intro j k k' hk
      have h := hsch.2.2 j k k' hk
      rw [hop ⟨j, k⟩] at h ⊢
      exact hσ'_mono (by omega)
  have hpos : ∀ j : Fin i.1.2.1.length, 0 < (i.1.2.1.get j).length := fun j =>
    List.length_pos_iff.mpr (hw.1.2.1 _ (List.get_mem _ _))
  let lastOp (j : Fin i.1.2.1.length) : Fin (i.1.2.1.get j).length :=
    ⟨(i.1.2.1.get j).length - 1, Nat.sub_lt (hpos j) (by decide)⟩
  let C' : Fin i.1.2.1.length → ℕ := fun j => σ' ⟨j, lastOp j⟩ + 1
  refine ⟨a, σ', hsch', hσ'_lt, C', ?_, ?_⟩
  · intro j k hk
    have heq : k = lastOp j := Fin.ext (by
      change k.1 = (i.1.2.1.get j).length - 1
      omega)
    simp [C', heq]
  · refine (Finset.sum_le_sum fun j _ => ?_).trans hK
    have hCj : C j = σ ⟨j, lastOp j⟩ + 1 := by
      have := hC j (lastOp j) (by
        change (i.1.2.1.get j).length - 1 + 1 = (i.1.2.1.get j).length
        have := hpos j
        omega)
      rwa [hop] at this
    have hCle : C' j ≤ C j := by
      rw [hCj]
      exact Nat.add_le_add_right (hσ'_le _) 1
    exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hCle _)

/-! ### The check on decoded instances -/

-- A job record `(idx, C, T, P, S, ops, ms)`.
private abbrev JobCert := ℕ × ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ) × List ℕ

private abbrev Certificate := List JobCert

private def opWf (o : ℕ × List ℕ) : Bool :=
  decide (o.1 = 1) && !o.2.isEmpty && o.2.all fun M => decide (M = 1) || decide (M = 2)

private def jobWf (job : List (ℕ × List ℕ)) : Bool :=
  !job.isEmpty && job.all opWf

private def instWf (i : MultiPurposeUnitJobShopWeightedTardinessInstance) : Bool :=
  decide (i.1.1 = 2) && i.1.2.1.all jobWf

private def opAssignOk (o : ℕ × List ℕ) (p : ℕ × ℕ) : Bool :=
  o.2.any fun M => decide (M = p.1)

private def opsChainOk (C : ℕ) : List (ℕ × ℕ) → Bool
  | [] => false
  | [p] => decide (p.2 + 1 = C)
  | p :: q :: rest => decide (p.2 < q.2) && opsChainOk C (q :: rest)

private def jobOpsOk (job : List (ℕ × List ℕ)) (e : JobCert) : Bool :=
  decide (job.length = e.2.2.2.2.2.1.length) &&
    ((job.zip e.2.2.2.2.2.1).all fun pq => opAssignOk pq.1 pq.2) &&
    opsChainOk e.2.1 e.2.2.2.2.2.1

private def mulStepOk (w : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | [a], P => decide (a + w = P)
  | a :: b :: rest, P => decide (a + w = b) && mulStepOk w (b :: rest) P

private def mulOk (w T P : ℕ) (ms : List ℕ) : Bool :=
  decide (ms.length = T) &&
    if ms.isEmpty then decide (P = 0)
    else decide (ms.headD 0 = 0) && mulStepOk w ms P

private def jobDwOk (dw : ℕ × ℕ) (e : JobCert) : Bool :=
  ((!decide (dw.1 < e.2.1) && decide (e.2.2.1 = 0)) || decide (dw.1 + e.2.2.1 = e.2.1)) &&
    mulOk dw.2 e.2.2.1 e.2.2.2.1 e.2.2.2.2.2.2

private def pairNoOverlap (e f : JobCert) : Bool :=
  decide (e.1 = f.1) ||
    e.2.2.2.2.2.1.all fun p => f.2.2.2.2.2.1.all fun q =>
      !(decide (p.1 = q.1) && decide (p.2 = q.2))

private def noOverlapOk (cert : Certificate) : Bool :=
  cert.all fun e => cert.all (pairNoOverlap e)

private def sumChainOk (K : ℕ) : Certificate → Bool
  | [] => true
  | [e] => decide (e.2.2.2.2.1 ≤ K)
  | e :: f :: rest =>
      decide (e.1 < f.1) && decide (e.2.2.2.2.1 + f.2.2.2.1 = f.2.2.2.2.1) &&
        sumChainOk K (f :: rest)

private def sumOk (K : ℕ) : Certificate → Bool
  | [] => true
  | e :: rest => decide (e.2.2.2.2.1 = e.2.2.2.1) && sumChainOk K (e :: rest)

private def check (i : MultiPurposeUnitJobShopWeightedTardinessInstance) (cert : Certificate) :
    Bool :=
  instWf i &&
    (decide (i.1.2.1.length = cert.length) && ((i.1.2.1.zip cert).all fun p => jobOpsOk p.1 p.2)) &&
    (decide (i.2.length = cert.length) && ((i.2.zip cert).all fun p => jobDwOk p.1 p.2)) &&
    noOverlapOk cert &&
    sumOk i.1.2.2 cert

/-! ### Soundness of the decoded check -/

private theorem opsChainOk_sound {C : ℕ} :
    ∀ {ops : List (ℕ × ℕ)}, opsChainOk C ops = true →
      (ops.map Prod.snd).Pairwise (· < ·) ∧
      (∀ (k : Fin ops.length), k.1 + 1 = ops.length → ops[k.1].2 + 1 = C)
  | [], h => by simp [opsChainOk] at h
  | [p], h => by
    simp only [opsChainOk, decide_eq_true_eq] at h
    refine ⟨by simp, fun k hk => ?_⟩
    have hk0 : k.1 = 0 := by have h1 := k.isLt; simp only [List.length_singleton] at h1 hk; omega
    simpa [hk0] using h
  | p :: q :: rest, h => by
    simp only [opsChainOk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hpw, hrest⟩ := opsChainOk_sound h.2
    refine ⟨?_, fun k hk => ?_⟩
    · simp only [List.map_cons, List.pairwise_cons] at hpw ⊢
      refine ⟨fun x hx => ?_, hpw⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h.1
      · exact lt_trans h.1 (hpw.1 x hx)
    · rcases k with ⟨k, hklt⟩
      simp only [List.length_cons] at hklt hk
      cases k with
      | zero => simp at hk
      | succ m =>
        simpa using hrest ⟨m, by simp only [List.length_cons]; omega⟩
          (by simp only [List.length_cons] at hk ⊢; omega)

private theorem mulStepOk_sound {w : ℕ} :
    ∀ (a : ℕ) (rest : List ℕ) (P : ℕ),
      mulStepOk w (a :: rest) P = true → P = a + w * (rest.length + 1)
  | a, [], P, h => by
    simp only [mulStepOk, decide_eq_true_eq] at h
    rw [← h]
    simp
  | a, b :: rest, P, h => by
    simp only [mulStepOk, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := mulStepOk_sound b rest P h.2
    simp only [List.length_cons]
    rw [ih, ← h.1]
    ring

private theorem mulOk_sound {w T P : ℕ} {ms : List ℕ} (h : mulOk w T P ms = true) :
    P = w * T := by
  simp only [mulOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hlen, hbody⟩ := h
  cases ms with
  | nil =>
    simp only [List.isEmpty_nil, ite_true, decide_eq_true_eq] at hbody
    simp only [List.length_nil] at hlen
    subst hlen
    simp [hbody]
  | cons a rest =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false, Bool.and_eq_true,
      List.headD_cons] at hbody
    have ha : a = 0 := of_decide_eq_true hbody.1
    have hs := mulStepOk_sound a rest P hbody.2
    rw [hs, ha, Nat.zero_add, ← hlen]
    rfl

private theorem sumChainOk_sound {K : ℕ} :
    ∀ {e : JobCert} {rest : Certificate},
      sumChainOk K (e :: rest) = true →
        ((e :: rest).map Prod.fst).Pairwise (· < ·) ∧
        e.2.2.2.2.1 + (rest.map fun f => f.2.2.2.1).sum ≤ K
  | e, [], h => by
    simp only [sumChainOk, decide_eq_true_eq] at h
    simpa using h
  | e, f :: rest, h => by
    simp only [sumChainOk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hlt, hadd⟩, hrest⟩ := h
    obtain ⟨hpw, hsum⟩ := sumChainOk_sound hrest
    refine ⟨?_, ?_⟩
    · simp only [List.map_cons, List.pairwise_cons] at hpw ⊢
      refine ⟨fun x hx => ?_, hpw⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hlt
      · exact lt_trans hlt (hpw.1 x hx)
    · simp only [List.map_cons, List.sum_cons]
      omega

private theorem sumOk_sound {K : ℕ} {cert : Certificate} (h : sumOk K cert = true) :
    (cert.map Prod.fst).Pairwise (· < ·) ∧ (cert.map fun e => e.2.2.2.1).sum ≤ K := by
  cases cert with
  | nil => simp
  | cons e rest =>
    simp only [sumOk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hpw, hsum⟩ := sumChainOk_sound h.2
    exact ⟨hpw, by simp only [List.map_cons, List.sum_cons]; omega⟩

private theorem check_sound {i : MultiPurposeUnitJobShopWeightedTardinessInstance}
    {cert : Certificate} (h : check i cert = true) :
    WellFormed i ∧ MultiPurposeUnitJobShopWeightedTardinessFeasible i := by
  obtain ⟨⟨m, jobs, K⟩, dw⟩ := i
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hwfRaw, hjl, hjops⟩, hdwl, hdws⟩, hnoov⟩, hsum⟩ := h
  simp only [instWf, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hwfRaw
  obtain ⟨hm, hjobsWf⟩ := hwfRaw
  have hwf : WellFormed ((m, jobs, K), dw) := by
    refine ⟨⟨hm, fun job hjob => ?_, fun job hjob o ho => ?_, fun job hjob o ho M hM => ?_⟩,
      fun job hjob o ho => ?_, by dsimp only; omega⟩
    · have hj := hjobsWf job hjob
      simp only [jobWf, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hj
      exact hj.1
    · have hj := hjobsWf job hjob
      simp only [jobWf, Bool.and_eq_true, List.all_eq_true] at hj
      have ho' := hj.2 o ho
      simp only [opWf, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at ho'
      exact ho'.1.2
    · have hj := hjobsWf job hjob
      simp only [jobWf, Bool.and_eq_true, List.all_eq_true] at hj
      have ho' := hj.2 o ho
      simp only [opWf, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
        decide_eq_true_eq] at ho'
      dsimp only
      rcases ho'.2 M hM with rfl | rfl <;> omega
    · have hj := hjobsWf job hjob
      simp only [jobWf, Bool.and_eq_true, List.all_eq_true] at hj
      have ho' := hj.2 o ho
      simp only [opWf, Bool.and_eq_true, decide_eq_true_eq] at ho'
      exact ho'.1.1
  have hjobOpsAt : ∀ j : Fin jobs.length, jobOpsOk jobs[j.1] (cert[j.1]'(by omega)) = true :=
    fun j => by
    have hmem : (jobs[j.1], cert[j.1]'(by omega)) ∈ jobs.zip cert := by
      have hj : j.1 < (jobs.zip cert).length := by rw [List.length_zip]; omega
      have hg := List.getElem_mem hj
      simpa [List.getElem_zip] using hg
    exact List.all_eq_true.mp hjops _ hmem
  have hjobDwAt : ∀ j : Fin jobs.length,
      jobDwOk (dw[j.1]'(by omega)) (cert[j.1]'(by omega)) = true := fun j => by
    have hmem : (dw[j.1]'(by omega), cert[j.1]'(by omega)) ∈ dw.zip cert := by
      have hj : j.1 < (dw.zip cert).length := by simp [hdwl, ← hjl]
      have hg := List.getElem_mem hj
      simpa [List.getElem_zip] using hg
    exact List.all_eq_true.mp hdws _ hmem
  have hopsLen : ∀ j : Fin jobs.length,
      jobs[j.1].length = (cert[j.1]'(by omega)).2.2.2.2.2.1.length := by
    intro j
    have hjo := hjobOpsAt j
    simp only [jobOpsOk, Bool.and_eq_true, decide_eq_true_eq] at hjo
    exact hjo.1.1
  have hchain : ∀ j : Fin jobs.length,
      ((cert[j.1]'(by omega)).2.2.2.2.2.1.map Prod.snd).Pairwise (· < ·) ∧
      (∀ (k : Fin (cert[j.1]'(by omega)).2.2.2.2.2.1.length),
        k.1 + 1 = (cert[j.1]'(by omega)).2.2.2.2.2.1.length →
        (cert[j.1]'(by omega)).2.2.2.2.2.1[k.1].2 + 1 = (cert[j.1]'(by omega)).2.1) := fun j => by
    have hjo := hjobOpsAt j
    simp only [jobOpsOk, Bool.and_eq_true] at hjo
    exact opsChainOk_sound hjo.2
  obtain ⟨hpw, htot⟩ := sumOk_sound hsum
  have hjlt : ∀ t : Operation (m, jobs, K), t.1.1 < cert.length := fun t => by
    have := t.1.isLt; dsimp only at this; omega
  have hklt : ∀ t : Operation (m, jobs, K), t.2.1 < (cert[t.1.1]'(hjlt t)).2.2.2.2.2.1.length :=
    fun t => by
    have h1 := hopsLen t.1
    have h2 := t.2.isLt
    simp only [List.get_eq_getElem] at h2
    omega
  let a : Operation (m, jobs, K) → ℕ := fun t =>
    ((cert[t.1.1]'(hjlt t)).2.2.2.2.2.1[t.2.1]'(hklt t)).1
  let σ : Operation (m, jobs, K) → ℕ := fun t =>
    ((cert[t.1.1]'(hjlt t)).2.2.2.2.2.1[t.2.1]'(hklt t)).2
  have hop1 : ∀ t : Operation (m, jobs, K), opLength (m, jobs, K) t = 1 := fun t =>
    hwf.2.1 _ (List.get_mem _ _) _ (List.get_mem _ _)
  have hsch : IsMPMJobShopSchedule (m, jobs, K) a σ := by
    refine ⟨?_, ?_, ?_⟩
    · intro t
      have hjo := hjobOpsAt t.1
      simp only [jobOpsOk, Bool.and_eq_true, List.all_eq_true] at hjo
      have hk : t.2.1 < (jobs[t.1.1].zip (cert[t.1.1]'(hjlt t)).2.2.2.2.2.1).length := by
        have hlt := t.2.isLt
        simp only [List.get_eq_getElem] at hlt
        simp [← hopsLen t.1, hlt]
      have hm' := List.getElem_mem hk
      rw [List.getElem_zip] at hm'
      have hok := hjo.1.2 _ hm'
      simp only [opAssignOk, List.any_eq_true, decide_eq_true_eq] at hok
      obtain ⟨M, hM, rfl⟩ := hok
      exact hM
    · intro t t' hne ha _ _
      rw [hop1 t, hop1 t']
      by_cases hj : t.1 = t'.1
      · rcases t with ⟨j, k⟩
        rcases t' with ⟨j', k'⟩
        dsimp only at hj
        subst hj
        have hkne : k.1 ≠ k'.1 := fun h => hne (by congr; exact Fin.ext h)
        rcases lt_or_gt_of_ne hkne with hlt | hlt
        · left
          have := (hchain j).1.rel_getElem_of_lt (i := k.1) (j := k'.1)
            (hi := by simp [hklt ⟨j, k⟩]) (hj := by simp [hklt ⟨j, k'⟩]) hlt
          simp only [List.getElem_map] at this
          exact this
        · right
          have := (hchain j).1.rel_getElem_of_lt (i := k'.1) (j := k.1)
            (hi := by simp [hklt ⟨j, k'⟩]) (hj := by simp [hklt ⟨j, k⟩]) hlt
          simp only [List.getElem_map] at this
          exact this
      · have hneidx : (cert[t.1.1]'(hjlt t)).1 ≠ (cert[t'.1.1]'(hjlt t')).1 := by
          have hjne : t.1.1 ≠ t'.1.1 := fun h => hj (Fin.ext h)
          rcases lt_or_gt_of_ne hjne with hlt | hlt
          · have := hpw.rel_getElem_of_lt (i := t.1.1) (j := t'.1.1)
              (hi := by simp [hjlt t]) (hj := by simp [hjlt t']) hlt
            simp only [List.getElem_map] at this
            omega
          · have := hpw.rel_getElem_of_lt (i := t'.1.1) (j := t.1.1)
              (hi := by simp [hjlt t']) (hj := by simp [hjlt t]) hlt
            simp only [List.getElem_map] at this
            omega
        have hpair := List.all_eq_true.mp (List.all_eq_true.mp hnoov _ (List.getElem_mem (hjlt t)))
          _ (List.getElem_mem (hjlt t'))
        simp only [pairNoOverlap, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
          Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at hpair
        rcases hpair with heq | hdisj
        · exact absurd heq hneidx
        · have hcl := hdisj _ (List.getElem_mem (hklt t)) _ (List.getElem_mem (hklt t'))
          rcases hcl with ha' | hσ'
          · exact absurd ha ha'
          · dsimp only [σ]
            omega
    · intro j k k' hk
      rw [hop1 ⟨j, k⟩]
      have := (hchain j).1.rel_getElem_of_lt (i := k.1) (j := k'.1)
        (hi := by simp [hklt ⟨j, k⟩]) (hj := by simp [hklt ⟨j, k'⟩]) (by omega)
      simp only [List.getElem_map] at this
      exact this
  let C : Fin jobs.length → ℕ := fun j => (cert[j.1]'(by omega)).2.1
  refine ⟨hwf, a, σ, hsch, C, ?_, ?_⟩
  · intro j k hk
    rw [hop1 ⟨j, k⟩]
    have hlast := (hchain j).2 ⟨k.1, hklt ⟨j, k⟩⟩ (by
      have := hopsLen j
      dsimp only
      simp only [List.get_eq_getElem] at hk
      omega)
    exact hlast.symm
  · have hP : ∀ j : Fin jobs.length,
        (dw.getD j (0, 0)).2 * (C j - (dw.getD j (0, 0)).1) =
          (cert[j.1]'(by omega)).2.2.2.1 := by
      intro j
      have hdw := hjobDwAt j
      simp only [jobDwOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not, decide_eq_true_eq] at hdw
      have hT : (cert[j.1]'(by omega)).2.2.1 = C j - dw[j.1].1 := by
        rcases hdw.1 with ⟨hle, h0⟩ | hadd
        · rw [h0]; dsimp [C]; omega
        · dsimp [C]; omega
      have hmul := mulOk_sound hdw.2
      rw [List.getD_eq_getElem _ _ (by omega : j.1 < dw.length), hmul, hT]
    have hsumEq :
        ∑ j : Fin jobs.length, (dw.getD j (0, 0)).2 * (C j - (dw.getD j (0, 0)).1) =
          (cert.map fun e => e.2.2.2.1).sum := by
      have hlist : ∑ j : Fin cert.length, (cert.get j).2.2.2.1 =
          (cert.map fun e => e.2.2.2.1).sum := by
        rw [← List.sum_ofFn]
        congr 1
        apply List.ext_getElem <;> simp
      rw [← hlist]
      refine Finset.sum_equiv (finCongr hjl) (fun _ => by simp) fun j _ => ?_
      simpa [finCongr, List.get_eq_getElem] using hP j
    rw [hsumEq]
    exact htot

/-! ### Completeness of the decoded check -/

-- The `n` partial multiples `a, a + w, …, a + (n - 1) * w`.
private def mulChain (a w : ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 => a :: mulChain (a + w) w n

private theorem length_mulChain (a w n : ℕ) : (mulChain a w n).length = n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp [mulChain, ih]

private theorem mem_mulChain_le {a w n x : ℕ} (hx : x ∈ mulChain a w n) : x ≤ a + w * n := by
  induction n generalizing a with
  | zero => simp [mulChain] at hx
  | succ n ih =>
    simp only [mulChain, List.mem_cons] at hx
    rcases hx with rfl | hx
    · omega
    · have := ih hx
      rw [Nat.mul_succ]
      omega

private theorem mulStepOk_mulChain (a w : ℕ) :
    ∀ n : ℕ, mulStepOk w (mulChain a w (n + 1)) (a + w * (n + 1)) = true
  | 0 => by simp [mulChain, mulStepOk]
  | n + 1 => by
    have ih := mulStepOk_mulChain (a + w) w n
    have he : a + w + w * (n + 1) = a + w * (n + 2) := by ring
    rw [he] at ih
    simpa [mulChain, mulStepOk] using ih

private theorem mulOk_mulChain (w T : ℕ) : mulOk w T (w * T) (mulChain 0 w T) = true := by
  cases T with
  | zero => simp [mulOk, mulChain]
  | succ n =>
    rw [mulOk, length_mulChain]
    simp only [decide_true, Bool.true_and, mulChain, List.isEmpty_cons, Bool.false_eq_true,
      ite_false, List.headD_cons]
    simpa [mulChain] using mulStepOk_mulChain 0 w n

private theorem opsChainOk_ofFn {C : ℕ} :
    ∀ {m : ℕ} (f : Fin (m + 1) → ℕ × ℕ),
      (∀ k : Fin m, (f k.castSucc).2 < (f k.succ).2) →
      (f (Fin.last m)).2 + 1 = C →
      opsChainOk C (List.ofFn f) = true
  | 0, f, _, hlast => by
    rw [Fin.last_zero] at hlast
    simp [opsChainOk, hlast]
  | m + 1, f, hstep, hlast => by
    rw [List.ofFn_succ, List.ofFn_succ]
    simp only [opsChainOk, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨hstep 0, ?_⟩
    have ih := opsChainOk_ofFn (f ∘ Fin.succ) (fun k => hstep k.succ) hlast
    rw [List.ofFn_succ] at ih
    exact ih

private theorem sumChainOk_ofFn {K : ℕ} :
    ∀ {m : ℕ} (f : Fin (m + 1) → JobCert),
      (∀ k : Fin m, (f k.castSucc).1 < (f k.succ).1 ∧
        (f k.castSucc).2.2.2.2.1 + (f k.succ).2.2.2.1 = (f k.succ).2.2.2.2.1) →
      (f (Fin.last m)).2.2.2.2.1 ≤ K →
      sumChainOk K (List.ofFn f) = true
  | 0, f, _, hlast => by
    rw [Fin.last_zero] at hlast
    simp [sumChainOk, hlast]
  | m + 1, f, hstep, hlast => by
    rw [List.ofFn_succ, List.ofFn_succ]
    simp only [sumChainOk, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨hstep 0, ?_⟩
    have ih := sumChainOk_ofFn (f ∘ Fin.succ) (fun k => hstep k.succ) hlast
    rw [List.ofFn_succ] at ih
    exact ih

private theorem check_complete {i : MultiPurposeUnitJobShopWeightedTardinessInstance}
    (hw : WellFormed i) (hf : MultiPurposeUnitJobShopWeightedTardinessFeasible i) :
    ∃ cert : Certificate, check i cert = true ∧ cert.length = i.1.2.1.length ∧
      ∀ e ∈ cert,
        let N := (i.1.2.1.map List.length).sum
        e.1 < i.1.2.1.length ∧ e.2.1 ≤ N ∧ e.2.2.1 ≤ N ∧
          (∃ j : Fin i.2.length, e.2.2.2.1 ≤ i.2[j.1].2 * N ∧
            ∀ u ∈ e.2.2.2.2.2.2, u ≤ i.2[j.1].2 * N) ∧
          e.2.2.2.2.1 ≤
            i.1.2.1.length * ((Finset.univ.sup fun j : Fin i.2.length => i.2[j.1].2) * N) ∧
          e.2.2.2.2.2.1.length ≤ N ∧
          (∀ p ∈ e.2.2.2.2.2.1, p.1 ≤ 2 ∧ p.2 < N) ∧
          e.2.2.2.2.2.2.length ≤ N := by
  obtain ⟨a, σ, hsch, hσ_lt, C, hC, hK⟩ := exists_bounded_schedule hw hf
  obtain ⟨⟨m, jobs, K⟩, dw⟩ := i
  dsimp only at hw hsch hσ_lt hC hK ⊢
  set N := (jobs.map List.length).sum
  let P (j : Fin jobs.length) : ℕ := (dw.getD j (0, 0)).2 * (C j - (dw.getD j (0, 0)).1)
  let S (j : Fin jobs.length) : ℕ := ∑ r : Fin (j.1 + 1), P ⟨r.1, by omega⟩
  let mkJob (j : Fin jobs.length) : JobCert :=
    (j.1, C j, C j - (dw.getD j (0, 0)).1, P j, S j,
      List.ofFn fun k : Fin (jobs.get j).length => (a ⟨j, k⟩, σ ⟨j, k⟩),
      mulChain 0 (dw.getD j (0, 0)).2 (C j - (dw.getD j (0, 0)).1))
  let cert : Certificate := List.ofFn mkJob
  have hpos : ∀ j : Fin jobs.length, 0 < (jobs.get j).length := fun j =>
    List.length_pos_iff.mpr (hw.1.2.1 _ (List.get_mem _ _))
  have hCle : ∀ j : Fin jobs.length, C j ≤ N := fun j => by
    let last : Fin (jobs.get j).length := ⟨(jobs.get j).length - 1, Nat.sub_lt (hpos j) (by decide)⟩
    rw [hC j last (by
      change (jobs.get j).length - 1 + 1 = (jobs.get j).length
      have := hpos j
      omega)]
    exact hσ_lt ⟨j, last⟩
  have hop1 : ∀ t : Operation (m, jobs, K), opLength (m, jobs, K) t = 1 := fun t =>
    hw.2.1 _ (List.get_mem _ _) _ (List.get_mem _ _)
  have hwfB : instWf ((m, jobs, K), dw) = true := by
    simp only [instWf, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨hw.1.1, fun job hjob => ?_⟩
    simp only [jobWf, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      List.all_eq_true]
    refine ⟨hw.1.2.1 job hjob, fun o ho => ?_⟩
    simp only [opWf, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      List.isEmpty_eq_false_iff, List.all_eq_true, Bool.or_eq_true]
    refine ⟨⟨hw.2.1 job hjob o ho, hw.1.2.2.1 job hjob o ho⟩, fun M hM => ?_⟩
    have := hw.1.2.2.2 job hjob o ho M hM
    rw [hw.1.1] at this
    omega
  have hjopsB : ((jobs.zip cert).all fun p => jobOpsOk p.1 p.2) = true := by
    rw [List.all_eq_true]
    intro p hp
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
    simp only [List.length_zip, cert, List.length_ofFn, Nat.min_self] at hj
    simp only [List.getElem_zip, cert, List.getElem_ofFn, jobOpsOk, mkJob, Bool.and_eq_true,
      decide_eq_true_eq, List.length_ofFn, List.get_eq_getElem, true_and]
    refine ⟨?_, ?_⟩
    · rw [List.all_eq_true]
      intro pq hpq
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hpq
      simp only [List.length_zip, List.length_ofFn, Nat.min_self] at hk
      simp only [List.getElem_zip, List.getElem_ofFn, opAssignOk, List.any_eq_true,
        decide_eq_true_eq]
      exact ⟨a ⟨⟨j, hj⟩, ⟨k, hk⟩⟩, hsch.1 ⟨⟨j, hj⟩, ⟨k, hk⟩⟩, rfl⟩
    · have hpj := hpos ⟨j, hj⟩
      simp only [List.get_eq_getElem] at hpj
      obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpj)
      let f : Fin (d + 1) → ℕ × ℕ := fun k =>
        (a ⟨⟨j, hj⟩, ⟨k.1, by simp only [List.get_eq_getElem]; omega⟩⟩,
         σ ⟨⟨j, hj⟩, ⟨k.1, by simp only [List.get_eq_getElem]; omega⟩⟩)
      have heq : (List.ofFn fun k : Fin jobs[j].length => (a ⟨⟨j, hj⟩, k⟩, σ ⟨⟨j, hj⟩, k⟩)) =
          List.ofFn f := by
        apply List.ext_getElem
        · simp [hd]
        · intro k h1 h2
          simp only [List.getElem_ofFn, f]
      rw [heq]
      refine opsChainOk_ofFn f (fun k => ?_) ?_
      · have hprec := hsch.2.2 ⟨j, hj⟩ ⟨k.1, by simp only [List.get_eq_getElem]; omega⟩
          ⟨k.1 + 1, by simp only [List.get_eq_getElem]; omega⟩ rfl
        rw [hop1] at hprec
        dsimp [f]
        omega
      · exact (hC ⟨j, hj⟩ ⟨d, by simp only [List.get_eq_getElem]; omega⟩ (by
          simp only [List.get_eq_getElem]; omega)).symm
  have hdwsB : ((dw.zip cert).all fun p => jobDwOk p.1 p.2) = true := by
    rw [List.all_eq_true]
    intro p hp
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
    simp only [List.length_zip, cert, List.length_ofFn, hw.2.2, Nat.min_self] at hj
    simp only [List.getElem_zip, cert, List.getElem_ofFn, jobDwOk, mkJob, Bool.and_eq_true,
      Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    rw [← List.getD_eq_getElem dw (0, 0) (by rw [hw.2.2]; exact hj)]
    refine ⟨?_, mulOk_mulChain _ _⟩
    by_cases hlt : (dw.getD j (0, 0)).1 < C ⟨j, hj⟩
    · exact Or.inr (by omega)
    · exact Or.inl ⟨hlt, by omega⟩
  have hnoovB : noOverlapOk cert = true := by
    simp only [noOverlapOk, List.all_eq_true]
    intro e he f hf'
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
    obtain ⟨j', hj', rfl⟩ := List.mem_iff_getElem.mp hf'
    simp only [cert, List.length_ofFn] at hj hj'
    simp only [cert, List.getElem_ofFn, pairNoOverlap, mkJob, Bool.or_eq_true, decide_eq_true_eq,
      List.all_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
    by_cases hjj : j = j'
    · exact Or.inl hjj
    · right
      intro p hp q hq
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
      obtain ⟨k', hk', rfl⟩ := List.mem_iff_getElem.mp hq
      simp only [List.length_ofFn] at hk hk'
      simp only [List.getElem_ofFn]
      by_cases ha : a ⟨⟨j, hj⟩, ⟨k, hk⟩⟩ = a ⟨⟨j', hj'⟩, ⟨k', hk'⟩⟩
      · right
        have hne : (⟨⟨j, hj⟩, ⟨k, hk⟩⟩ : Operation (m, jobs, K)) ≠ ⟨⟨j', hj'⟩, ⟨k', hk'⟩⟩ := by
          intro heq
          have := congrArg (fun t : Operation (m, jobs, K) => t.1.1) heq
          exact hjj this
        have hdisj := hsch.2.1 _ _ hne ha (by rw [hop1]; omega) (by rw [hop1]; omega)
        rw [hop1, hop1] at hdisj
        omega
      · exact Or.inl ha
  have hsumB : sumOk K cert = true := by
    cases hlen : jobs.length with
    | zero =>
      have : cert = [] := List.eq_nil_of_length_eq_zero (by simp [cert, hlen])
      simp [this, sumOk]
    | succ d =>
      let g : Fin (d + 1) → JobCert := fun j => mkJob ⟨j.1, by omega⟩
      have hcert : cert = List.ofFn g := by
        apply List.ext_getElem
        · simp [cert, hlen]
        · intro k h1 h2
          simp only [cert, List.getElem_ofFn, g]
      rw [hcert, List.ofFn_succ]
      simp only [sumOk, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨?_, ?_⟩
      · simp [g, mkJob, S]
      · rw [← List.ofFn_succ]
        refine sumChainOk_ofFn g (fun k => ⟨Nat.lt_succ_self k.1, ?_⟩) ?_
        · simp only [g, mkJob, S]
          symm
          rw [Fin.sum_univ_castSucc]
          rfl
        · simp only [g, mkJob, S, Fin.val_last]
          have hfin : ∑ r : Fin (d + 1), P ⟨r.1, by omega⟩ = ∑ r : Fin jobs.length, P r :=
            Finset.sum_equiv (finCongr hlen.symm) (fun _ => by simp) fun r _ => rfl
          rw [hfin]
          exact hK
  refine ⟨cert, ?_, by simp [cert], ?_⟩
  · simp [check, hwfB, cert, hw.2.2, hjopsB, hdwsB, hnoovB, hsumB]
  · intro e he
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
    simp only [cert, List.length_ofFn] at hj
    simp only [cert, List.getElem_ofFn, mkJob]
    have hjdw : j < dw.length := by have := hw.2.2; dsimp only at this; omega
    have hgdw : dw.getD j (0, 0) = dw[j] := List.getD_eq_getElem dw (0, 0) hjdw
    have hCj := hCle ⟨j, hj⟩
    have hTj : C ⟨j, hj⟩ - (dw.getD j (0, 0)).1 ≤ N := (Nat.sub_le _ _).trans hCj
    have hTj' : C ⟨j, hj⟩ - dw[j].1 ≤ N := hgdw ▸ hTj
    have hPj : P ⟨j, hj⟩ ≤ dw[j].2 * N := by
      dsimp [P]
      rw [hgdw]
      exact Nat.mul_le_mul_left _ hTj'
    have hSj : S ⟨j, hj⟩ ≤
        jobs.length * ((Finset.univ.sup fun r : Fin dw.length => dw[r.1].2) * N) := by
      dsimp [S]
      have hterm : ∀ r : Fin (j + 1),
          P ⟨r.1, by omega⟩ ≤ (Finset.univ.sup fun q : Fin dw.length => dw[q.1].2) * N := by
        intro r
        have hr : r.1 < dw.length := by have := hw.2.2; dsimp only at this; omega
        have hwle : dw[r.1].2 ≤ Finset.univ.sup (fun q : Fin dw.length => dw[q.1].2) :=
          Finset.le_sup (f := fun q : Fin dw.length => dw[q.1].2) (Finset.mem_univ ⟨r.1, hr⟩)
        dsimp [P]
        rw [List.getD_eq_getElem dw (0, 0) hr]
        exact Nat.mul_le_mul hwle ((Nat.sub_le _ _).trans (hCle ⟨r.1, by omega⟩))
      calc ∑ r : Fin (j + 1), P ⟨r.1, by omega⟩
          ≤ ∑ _r : Fin (j + 1), ((Finset.univ.sup fun q : Fin dw.length => dw[q.1].2) * N) :=
            Finset.sum_le_sum fun r _ => hterm r
        _ = (j + 1) * ((Finset.univ.sup fun q : Fin dw.length => dw[q.1].2) * N) := by simp
        _ ≤ jobs.length * ((Finset.univ.sup fun q : Fin dw.length => dw[q.1].2) * N) :=
            Nat.mul_le_mul_right _ (by omega)
    have hlenj : jobs[j].length ≤ N :=
      List.le_sum_of_mem (List.mem_map_of_mem (f := List.length) (List.getElem_mem hj))
    refine ⟨hj, hCj, hTj, ⟨⟨j, hjdw⟩, hPj, fun u hu => ?_⟩, hSj,
      by simp [hlenj], fun p hp => ?_, by rw [length_mulChain]; exact hTj⟩
    · have := mem_mulChain_le hu
      rw [Nat.zero_add, hgdw] at this
      exact this.trans (Nat.mul_le_mul_left _ hTj')
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
      simp only [List.length_ofFn] at hk
      simp only [List.getElem_ofFn]
      have haMem := hsch.1 ⟨⟨j, hj⟩, ⟨k, hk⟩⟩
      have haBound := hw.1.2.2.2 _ (List.get_mem _ _) _ (List.get_mem _ _) _ haMem
      rw [hw.1.1] at haBound
      exact ⟨haBound.2, hσ_lt _⟩

/-! ### The check on raw bit strings -/

private def instM (x : List Bool) : List Bool := firstFrame (firstFrame x)

private def instJobs (x : List Bool) : List Bool := firstFrame (afterFrame (firstFrame x))

private def instK (x : List Bool) : List Bool := afterFrame (afterFrame (firstFrame x))

private def instDw (x : List Bool) : List Bool := afterFrame x

private def jIdx (e : List Bool) : List Bool := firstFrame e

private def jComp (e : List Bool) : List Bool := firstFrame (afterFrame e)

private def jTard (e : List Bool) : List Bool := firstFrame (afterFrame (afterFrame e))

private def jProd (e : List Bool) : List Bool :=
  firstFrame (afterFrame (afterFrame (afterFrame e)))

private def jSum (e : List Bool) : List Bool :=
  firstFrame (afterFrame (afterFrame (afterFrame (afterFrame e))))

private def jOps (e : List Bool) : List Bool :=
  firstFrame (afterFrame (afterFrame (afterFrame (afterFrame (afterFrame e)))))

private def jMul (e : List Bool) : List Bool :=
  afterFrame (afterFrame (afterFrame (afterFrame (afterFrame (afterFrame e)))))

private def machineOkRaw (_ M : List Bool) : Bool :=
  decide (decodeNat M = 1) || decide (decodeNat M = 2)

private def opWfRaw (_ o : List Bool) : Bool :=
  decide (decodeNat (firstFrame o) = 1) && !(afterFrame o).isEmpty &&
    allF machineOkRaw [] (afterFrame o)

private def jobWfRaw (_ job : List Bool) : Bool :=
  !job.isEmpty && allF opWfRaw [] job

private def instWfRaw (x : List Bool) : Bool :=
  decide (decodeNat (instM x) = 2) && allF jobWfRaw [] (instJobs x)

private def opAssignRaw (_ o p : List Bool) : Bool :=
  anyF (fun a M => decide (decodeNat M = decodeNat a)) (firstFrame p) (afterFrame o)

private def opLinkRaw (C p q : List Bool) : Bool :=
  if q.isEmpty then decide (decodeNat (afterFrame p) + 1 = decodeNat C)
  else decide (decodeNat (afterFrame p) < decodeNat (afterFrame q))

private def jobOpsRaw (_ job e : List Bool) : Bool :=
  all2 opAssignRaw [] job (jOps e) &&
    all2 opLinkRaw (jComp e) (jOps e) (afterFrame (jOps e) ++ delimit [])

private def mulLinkRaw (w a b : List Bool) : Bool :=
  decide (decodeNat a + decodeNat w = decodeNat b)

private def mulOkRaw (w T P ms : List Bool) : Bool :=
  frameCountEq T ms &&
    if ms.isEmpty then decide (decodeNat P = 0)
    else decide (decodeNat (firstFrame ms) = 0) &&
      all2 mulLinkRaw w ms (afterFrame ms ++ delimit P)

private def jobDwRaw (_ dw e : List Bool) : Bool :=
  ((!decide (decodeNat (firstFrame dw) < decodeNat (jComp e)) &&
      decide (decodeNat (jTard e) = 0)) ||
    decide (decodeNat (firstFrame dw) + decodeNat (jTard e) = decodeNat (jComp e))) &&
  mulOkRaw (afterFrame dw) (jTard e) (jProd e) (jMul e)

private def opClashFreeRaw (p q : List Bool) : Bool :=
  !(decide (decodeNat (firstFrame p) = decodeNat (firstFrame q)) &&
    decide (decodeNat (afterFrame p) = decodeNat (afterFrame q)))

private def pairNoOverlapRaw (e f : List Bool) : Bool :=
  decide (decodeNat (jIdx e) = decodeNat (jIdx f)) ||
    allF (fun fOps p => allF opClashFreeRaw p fOps) (jOps f) (jOps e)

private def noOverlapRaw (w : List Bool) : Bool :=
  allF (fun w' e => allF pairNoOverlapRaw e w') w w

private def sumLinkRaw (K e f : List Bool) : Bool :=
  if f.isEmpty then !decide (decodeNat K < decodeNat (jSum e))
  else decide (decodeNat (jIdx e) < decodeNat (jIdx f)) &&
    decide (decodeNat (jSum e) + decodeNat (jProd f) = decodeNat (jSum f))

private def sumOkRaw (K w : List Bool) : Bool :=
  if w.isEmpty then true
  else decide (decodeNat (jSum (firstFrame w)) = decodeNat (jProd (firstFrame w))) &&
    all2 sumLinkRaw K w (afterFrame w ++ delimit [])

private def checkRaw (x w : List Bool) : Bool :=
  instWfRaw x &&
    all2 jobOpsRaw [] (instJobs x) w &&
    all2 jobDwRaw [] (instDw x) w &&
    noOverlapRaw w &&
    sumOkRaw (instK x) w

/-! ### Relating `checkRaw` to `check` on decoded inputs -/

private theorem frames_of_decode {α : Type} [BitstringEncoding α] {x : List Bool} {as : List α}
    (h : bitDecode (α := List α) x = some as) :
    ∃ bs, x = (bs.map delimit).flatten ∧
      List.Forall₂ (fun b a => bitDecode (α := α) b = some a) bs as := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨bs, Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb,
    List.mapM_eq_some_iff_forall₂.mp hm⟩

private theorem isEmpty_of_decode_list {α : Type} [BitstringEncoding α] {r : List Bool}
    {as : List α} (h : bitDecode (α := List α) r = some as) : r.isEmpty = as.isEmpty := by
  obtain ⟨bs, rfl, hf⟩ := frames_of_decode h
  cases hf with
  | nil => rfl
  | @cons b a bs as _ _ =>
    simp only [List.map_cons, List.flatten_cons]
    cases b <;> simp [delimit]

private theorem pair_ne_nil_of_decode {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {q : List Bool} {p : α × β} (h : bitDecode q = some p) : q ≠ [] := by
  rintro rfl
  have := decode_pair_isSome (α := α) (β := β) []
  simp [h, undelimit] at this

private theorem pair_nat_fields {q : List Bool} {a b : ℕ} (h : bitDecode q = some (a, b)) :
    decodeNat (firstFrame q) = a ∧ decodeNat (afterFrame q) = b :=
  ⟨Option.some.inj (decode_pair_fields h).1, Option.some.inj (decode_pair_fields h).2⟩

private theorem inst_fields {x : List Bool} {m K : ℕ} {jobs : List (List (ℕ × List ℕ))}
    {dw : List (ℕ × ℕ)} (hx : bitDecode x = some ((m, jobs, K), dw)) :
    decodeNat (instM x) = m ∧ bitDecode (instJobs x) = some jobs ∧
      decodeNat (instK x) = K ∧ bitDecode (instDw x) = some dw := by
  obtain ⟨h1, hdw⟩ := decode_pair_fields hx
  obtain ⟨hm, h2⟩ := decode_pair_fields h1
  obtain ⟨hjobs, hK⟩ := decode_pair_fields h2
  exact ⟨Option.some.inj hm, hjobs, Option.some.inj hK, hdw⟩

private theorem jobCert_fields {e : List Bool} {c : JobCert} (he : bitDecode e = some c) :
    decodeNat (jIdx e) = c.1 ∧ decodeNat (jComp e) = c.2.1 ∧
      decodeNat (jTard e) = c.2.2.1 ∧ decodeNat (jProd e) = c.2.2.2.1 ∧
      decodeNat (jSum e) = c.2.2.2.2.1 ∧ bitDecode (jOps e) = some c.2.2.2.2.2.1 ∧
      bitDecode (jMul e) = some c.2.2.2.2.2.2 := by
  obtain ⟨idx, C, T, P, S, ops, ms⟩ := c
  obtain ⟨h0, r1⟩ := decode_pair_fields he
  obtain ⟨h1, r2⟩ := decode_pair_fields r1
  obtain ⟨h2, r3⟩ := decode_pair_fields r2
  obtain ⟨h3, r4⟩ := decode_pair_fields r3
  obtain ⟨h4, r5⟩ := decode_pair_fields r4
  obtain ⟨h5, h6⟩ := decode_pair_fields r5
  exact ⟨Option.some.inj h0, Option.some.inj h1, Option.some.inj h2, Option.some.inj h3,
    Option.some.inj h4, h5, h6⟩

private theorem instWfRaw_eq {x : List Bool} {i : MultiPurposeUnitJobShopWeightedTardinessInstance}
    (hx : bitDecode x = some i) : instWfRaw x = instWf i := by
  obtain ⟨⟨m, jobs, K⟩, dw⟩ := i
  obtain ⟨hm, hjobs, -, -⟩ := inst_fields hx
  have hall : allF jobWfRaw [] (instJobs x) = jobs.all jobWf := by
    refine allF_decode hjobs fun jobR job hjob => ?_
    have hempty := isEmpty_of_decode_list hjob
    have hops : allF opWfRaw [] jobR = job.all opWf := by
      refine allF_decode hjob fun oR o ho => ?_
      obtain ⟨p, μ⟩ := o
      obtain ⟨hp, hμ⟩ := decode_pair_fields ho
      have hμe := isEmpty_of_decode_list hμ
      have hmach : allF machineOkRaw [] (afterFrame oR) = μ.all (fun M =>
          decide (M = 1) || decide (M = 2)) :=
        allF_decode hμ fun MR M hM => by simp [machineOkRaw, Option.some.inj hM]
      simp [opWfRaw, opWf, Option.some.inj hp, hμe, hmach]
    simp [jobWfRaw, jobWf, hempty, hops]
  simp [instWfRaw, instWf, hm, hall]

private theorem all2_opLink {C : List Bool} :
    ∀ {b : List Bool} {bs : List (List Bool)} {p : ℕ × ℕ} {ps : List (ℕ × ℕ)},
      bitDecode b = some p → List.Forall₂ (fun b a => bitDecode (α := ℕ × ℕ) b = some a) bs ps →
      ((b :: bs).zip (bs ++ [[]])).all (fun pq => opLinkRaw C pq.1 pq.2) =
        opsChainOk (decodeNat C) (p :: ps)
  | b, [], p, [], hb, .nil => by
    obtain ⟨-, hp₂⟩ := pair_nat_fields hb
    simp [opLinkRaw, opsChainOk, hp₂]
  | b, b' :: bs, p, p' :: ps, hb, .cons hb' hrest => by
    obtain ⟨-, hp₂⟩ := pair_nat_fields hb
    obtain ⟨-, hp'₂⟩ := pair_nat_fields hb'
    have hne : b'.isEmpty = false := List.isEmpty_eq_false_iff.mpr (pair_ne_nil_of_decode hb')
    rw [List.cons_append, List.zip_cons_cons, List.all_cons, all2_opLink hb' hrest]
    simp [opLinkRaw, opsChainOk, hne, hp₂, hp'₂]

private theorem jobOpsRaw_eq {jobR eR : List Bool} {job : List (ℕ × List ℕ)} {e : JobCert}
    (hjob : bitDecode jobR = some job) (he : bitDecode eR = some e) :
    jobOpsRaw [] jobR eR = jobOpsOk job e := by
  obtain ⟨idx, C, T, P, S, ops, ms⟩ := e
  obtain ⟨-, hC, -, -, -, hops, -⟩ := jobCert_fields he
  dsimp only at hC hops
  have hassign : all2 opAssignRaw [] jobR (jOps eR) =
      (decide (job.length = ops.length) &&
        (job.zip ops).all fun pq => opAssignOk pq.1 pq.2) := by
    refine all2_decode hjob hops fun oR pR o p ho hp => ?_
    obtain ⟨-, hμ⟩ := decode_pair_fields ho
    obtain ⟨ha, -⟩ := pair_nat_fields hp
    refine anyF_decode hμ fun MR M hM => ?_
    simp [Option.some.inj hM, ha]
  have hchain : all2 opLinkRaw (jComp eR) (jOps eR) (afterFrame (jOps eR) ++ delimit []) =
      opsChainOk C ops := by
    obtain ⟨bs, hbs, hf⟩ := frames_of_decode hops
    rw [hbs]
    cases hf with
    | nil =>
      have h := all2_frames opLinkRaw (jComp eR) [] [[]]
      simpa [opsChainOk] using h
    | @cons b p bs ps hb hrest =>
      have hafter : afterFrame ((b :: bs).map delimit).flatten = (bs.map delimit).flatten := by
        simp [afterFrame_delimit]
      rw [hafter, show (bs.map delimit).flatten ++ delimit [] =
        ((bs ++ [[]]).map delimit).flatten by simp, all2_frames]
      have hl : (b :: bs).length = (bs ++ [[]]).length := by simp
      rw [decide_eq_true hl, Bool.true_and, all2_opLink hb hrest, hC]
  simp only [jobOpsRaw, jobOpsOk, hassign, hchain]

private theorem all2_mulLink {wR PR : List Bool} {P : ℕ} (hP : decodeNat PR = P) :
    ∀ {b : List Bool} {bs : List (List Bool)} {a : ℕ} {as : List ℕ},
      bitDecode b = some a → List.Forall₂ (fun b a => bitDecode (α := ℕ) b = some a) bs as →
      ((b :: bs).zip (bs ++ [PR])).all (fun pq => mulLinkRaw wR pq.1 pq.2) =
        mulStepOk (decodeNat wR) (a :: as) P
  | b, [], a, [], hb, .nil => by
    simp [mulLinkRaw, mulStepOk, Option.some.inj hb, hP]
  | b, b' :: bs, a, a' :: as, hb, .cons hb' hrest => by
    rw [List.cons_append, List.zip_cons_cons, List.all_cons, all2_mulLink hP hb' hrest]
    simp [mulLinkRaw, mulStepOk, Option.some.inj hb, Option.some.inj hb']

private theorem mulOkRaw_eq {wR TR PR msR : List Bool} {w T P : ℕ} {ms : List ℕ}
    (hw : decodeNat wR = w) (hT : decodeNat TR = T) (hP : decodeNat PR = P)
    (hms : bitDecode msR = some ms) :
    mulOkRaw wR TR PR msR = mulOk w T P ms := by
  have hcnt : frameCountEq TR msR = decide (ms.length = T) := by
    rw [frameCountEq_decode hms, hT]
  obtain ⟨bs, hbs, hf⟩ := frames_of_decode hms
  cases hf with
  | nil =>
    simp only [List.map_nil, List.flatten_nil] at hbs
    rw [hbs] at hcnt
    simp [mulOkRaw, mulOk, hbs, hcnt, hP]
  | @cons b a bs as hb hrest =>
    have hne : msR.isEmpty = false := by
      rw [hbs]
      cases b <;> simp [delimit]
    have hfirst : firstFrame msR = b := by
      rw [hbs]; simp [firstFrame_delimit]
    have hafter : afterFrame msR = (bs.map delimit).flatten := by
      rw [hbs]; simp [afterFrame_delimit]
    have hall2 : all2 mulLinkRaw wR msR (afterFrame msR ++ delimit PR) =
        mulStepOk w (a :: as) P := by
      rw [hafter, hbs, show (bs.map delimit).flatten ++ delimit PR =
        ((bs ++ [PR]).map delimit).flatten by simp, all2_frames]
      have hl : (b :: bs).length = (bs ++ [PR]).length := by simp
      rw [decide_eq_true hl, Bool.true_and, all2_mulLink hP hb hrest, hw]
    simp [mulOkRaw, mulOk, hcnt, hne, hfirst, Option.some.inj hb, hall2]

private theorem jobDwRaw_eq {dwR eR : List Bool} {dw : ℕ × ℕ} {e : JobCert}
    (hdw : bitDecode dwR = some dw) (he : bitDecode eR = some e) :
    jobDwRaw [] dwR eR = jobDwOk dw e := by
  obtain ⟨hd, hw⟩ := pair_nat_fields hdw
  obtain ⟨-, hC, hT, hP, -, -, hms⟩ := jobCert_fields he
  simp only [jobDwRaw, jobDwOk, hd, hC, hT, mulOkRaw_eq hw hT hP hms]

private theorem noOverlapRaw_eq {w : List Bool} {cert : Certificate}
    (hw : bitDecode w = some cert) : noOverlapRaw w = noOverlapOk cert := by
  refine allF_decode hw fun eR e he => ?_
  obtain ⟨hidx, -, -, -, -, hops, -⟩ := jobCert_fields he
  refine allF_decode hw fun fR f hf => ?_
  obtain ⟨hidx', -, -, -, -, hops', -⟩ := jobCert_fields hf
  have hinner : allF (fun fOps p => allF opClashFreeRaw p fOps) (jOps fR) (jOps eR) =
      e.2.2.2.2.2.1.all fun p => f.2.2.2.2.2.1.all fun q =>
        !(decide (p.1 = q.1) && decide (p.2 = q.2)) := by
    refine allF_decode hops fun pR p hp => ?_
    obtain ⟨hp1, hp2⟩ := pair_nat_fields hp
    refine allF_decode hops' fun qR q hq => ?_
    obtain ⟨hq1, hq2⟩ := pair_nat_fields hq
    simp [opClashFreeRaw, hp1, hp2, hq1, hq2]
  simp [pairNoOverlapRaw, pairNoOverlap, hidx, hidx', hinner]

private theorem all2_sumLink {KR : List Bool} {K : ℕ} (hK : decodeNat KR = K) :
    ∀ {b : List Bool} {bs : List (List Bool)} {e : JobCert} {es : Certificate},
      bitDecode b = some e → List.Forall₂ (fun b a => bitDecode (α := JobCert) b = some a) bs es →
      ((b :: bs).zip (bs ++ [[]])).all (fun pq => sumLinkRaw KR pq.1 pq.2) =
        sumChainOk K (e :: es)
  | b, [], e, [], hb, .nil => by
    obtain ⟨-, -, -, -, hS, -⟩ := jobCert_fields hb
    simp [sumLinkRaw, sumChainOk, hK, hS, ← decide_not, not_lt]
  | b, b' :: bs, e, e' :: es, hb, .cons hb' hrest => by
    obtain ⟨hidx, -, -, -, hS, -⟩ := jobCert_fields hb
    obtain ⟨hidx', -, -, hP', hS', -⟩ := jobCert_fields hb'
    have hne : b'.isEmpty = false := List.isEmpty_eq_false_iff.mpr (pair_ne_nil_of_decode hb')
    rw [List.cons_append, List.zip_cons_cons, List.all_cons, all2_sumLink hK hb' hrest]
    simp [sumLinkRaw, sumChainOk, hne, hidx, hidx', hS, hP', hS']

private theorem sumOkRaw_eq {KR w : List Bool} {K : ℕ} {cert : Certificate}
    (hK : decodeNat KR = K) (hw : bitDecode w = some cert) :
    sumOkRaw KR w = sumOk K cert := by
  obtain ⟨bs, hbs, hf⟩ := frames_of_decode hw
  cases hf with
  | nil =>
    simp only [List.map_nil, List.flatten_nil] at hbs
    simp [sumOkRaw, sumOk, hbs]
  | @cons b e bs es hb hrest =>
    have hne : w.isEmpty = false := by
      rw [hbs]
      cases b <;> simp [delimit]
    have hfirst : firstFrame w = b := by
      rw [hbs]; simp [firstFrame_delimit]
    have hafter : afterFrame w = (bs.map delimit).flatten := by
      rw [hbs]; simp [afterFrame_delimit]
    obtain ⟨-, -, -, hP, hS, -⟩ := jobCert_fields hb
    have hall2 : all2 sumLinkRaw KR w (afterFrame w ++ delimit []) = sumChainOk K (e :: es) := by
      rw [hafter, hbs, show (bs.map delimit).flatten ++ delimit [] =
        ((bs ++ [[]]).map delimit).flatten by simp, all2_frames]
      have hl : (b :: bs).length = (bs ++ [[]]).length := by simp
      rw [decide_eq_true hl, Bool.true_and, all2_sumLink hK hb hrest]
    simp [sumOkRaw, sumOk, hne, hfirst, hP, hS, hall2]

private theorem checkRaw_eq {x w : List Bool}
    {i : MultiPurposeUnitJobShopWeightedTardinessInstance} {cert : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some cert) :
    checkRaw x w = check i cert := by
  obtain ⟨⟨m, jobs, K⟩, dw⟩ := i
  obtain ⟨-, hjobs, hK, hdw⟩ := inst_fields hx
  have hjops : all2 jobOpsRaw [] (instJobs x) w =
      (decide (jobs.length = cert.length) && ((jobs.zip cert).all fun p => jobOpsOk p.1 p.2)) :=
    all2_decode hjobs hw fun _ _ _ _ hj he => jobOpsRaw_eq hj he
  have hdws : all2 jobDwRaw [] (instDw x) w =
      (decide (dw.length = cert.length) && ((dw.zip cert).all fun p => jobDwOk p.1 p.2)) :=
    all2_decode hdw hw fun _ _ _ _ hd he => jobDwRaw_eq hd he
  simp only [checkRaw, check, instWfRaw_eq hx, hjops, hdws, noOverlapRaw_eq hw, sumOkRaw_eq hK hw]

/-! ### Binary addition and the polynomial-time verifier -/

-- `a + b = c` on raw payloads, checked by `ssCheck` on `[a, b]` with target `c` and mask `[1, 1]`
-- (adapted from `CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP`).
private theorem polyNatAdd {a b c : List Bool → List Bool} (ha : IsPolyTime a)
    (hb : IsPolyTime b) (hc : IsPolyTime c) :
    IsPolyTime fun s => decide (decodeNat (a s) + decodeNat (b s) = decodeNat (c s)) := by
  have hn := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hin : IsPolyTime fun s => delimit (Cslib.Complexity.FramedCNF.normalizeNat (c s)) ++
      (delimit (Cslib.Complexity.FramedCNF.normalizeNat (a s)) ++
        delimit (Cslib.Complexity.FramedCNF.normalizeNat (b s))) :=
    polyPack (hc.comp hn) (polyPack (ha.comp hn)
      ((hb.comp hn).comp Cslib.Complexity.PolynomialEncoding.StreamScan.polyDelimit))
  have h := (Cslib.Complexity.PolynomialEncoding.StreamScan.polyPair hin
    (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst [true, true])).comp
      Cslib.Complexity.Karp.isPolyTime_ssCheck
  convert h using 1
  funext s
  have he : delimit (Cslib.Complexity.FramedCNF.normalizeNat (c s)) ++
      (delimit (Cslib.Complexity.FramedCNF.normalizeNat (a s)) ++
        delimit (Cslib.Complexity.FramedCNF.normalizeNat (b s))) =
      Cslib.Complexity.Karp.encodeSS [decodeNat (a s), decodeNat (b s)] (decodeNat (c s)) := by
    simp [Cslib.Complexity.Karp.encodeSS, Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  simp only [Function.comp_apply, he]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, Cslib.Complexity.Karp.SSVerify.ssCheck_encode]
  simp [Cslib.Complexity.Karp.SSVerify.pick]

private theorem polyInstM : IsPolyTime instM := polyFirstFrame.comp polyFirstFrame

private theorem polyInstJobs : IsPolyTime instJobs :=
  (polyFirstFrame.comp polyAfterFrame).comp polyFirstFrame

private theorem polyInstK : IsPolyTime instK :=
  (polyFirstFrame.comp polyAfterFrame).comp polyAfterFrame

private theorem polyInstDw : IsPolyTime instDw := polyAfterFrame

private theorem polyJIdx : IsPolyTime jIdx := polyFirstFrame

private theorem polyJComp : IsPolyTime jComp := polyAfterFrame.comp polyFirstFrame

private theorem polyJTard : IsPolyTime jTard :=
  (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame

private theorem polyJProd : IsPolyTime jProd :=
  ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame

private theorem polyJSum : IsPolyTime jSum :=
  (((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame).comp
    polyFirstFrame

private theorem polyJOps : IsPolyTime jOps :=
  ((((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame).comp
    polyAfterFrame).comp polyFirstFrame

private theorem polyJMul : IsPolyTime jMul :=
  ((((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame).comp
    polyAfterFrame).comp polyAfterFrame

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hC := MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst
  have hApp := @Cslib.Complexity.PolynomialEncoding.StreamScan.polyAppend
  have hDel := Cslib.Complexity.PolynomialEncoding.StreamScan.polyDelimit
  -- Instance well-formedness.
  have hMach : IsPolyTime fun s => machineOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNatEq hA (hC (encodeNat 1))) (polyNatEq hA (hC (encodeNat 2)))
  have hOpWf : IsPolyTime fun s => opWfRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and
      (combine Bool.and (polyNatEq (hA.comp hF) (hC (encodeNat 1)))
        (polyNotB ((hA.comp hA).comp polyIsEmpty)))
      (polyAllF hMach (hC []) (hA.comp hA))
  have hJobWf : IsPolyTime fun s => jobWfRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNotB (hA.comp polyIsEmpty)) (polyAllF hOpWf (hC []) hA)
  have hInstWf : IsPolyTime fun s => instWfRaw (X s) :=
    combine Bool.and (polyNatEq (hX.comp polyInstM) (hC (encodeNat 2)))
      (polyAllF hJobWf (hC []) (hX.comp polyInstJobs))
  -- Per-job schedule check.
  have hMem : IsPolyTime fun s => decide (decodeNat (afterFrame s) = decodeNat (firstFrame s)) :=
    polyNatEq hA hF
  have hOpAssign : IsPolyTime fun s =>
      opAssignRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyAnyF hMem ((hA.comp hA).comp hF) ((hA.comp hF).comp hA)
  have hOpLink : IsPolyTime fun s =>
      opLinkRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyIteB ((hA.comp hA).comp polyIsEmpty)
      (polyNatAdd ((hA.comp hF).comp hA) (hC (encodeNat 1)) hF)
      (polyNatLt ((hA.comp hF).comp hA) ((hA.comp hA).comp hA))
  have hJobOps : IsPolyTime fun s =>
      jobOpsRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    combine Bool.and
      (polyAll2 hOpAssign (hC []) (hA.comp hF) ((hA.comp hA).comp polyJOps))
      (polyAll2 hOpLink ((hA.comp hA).comp polyJComp) ((hA.comp hA).comp polyJOps)
        (hApp (((hA.comp hA).comp polyJOps).comp hA) (hC (delimit []))))
  -- Per-job tardiness and multiplication check.
  have hMulLink : IsPolyTime fun s =>
      mulLinkRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyNatAdd (hA.comp hF) hF (hA.comp hA)
  have hdw := hA.comp hF
  have he := hA.comp hA
  have hms := he.comp polyJMul
  have hMulOk : IsPolyTime fun s =>
      mulOkRaw (afterFrame (firstFrame (afterFrame s)))
        (jTard (afterFrame (afterFrame s)))
        (jProd (afterFrame (afterFrame s)))
        (jMul (afterFrame (afterFrame s))) :=
    combine Bool.and (polyFrameCountEq (he.comp polyJTard) hms)
      (polyIteB (hms.comp polyIsEmpty) (polyNatEq (he.comp polyJProd) (hC []))
        (combine Bool.and (polyNatEq (hms.comp hF) (hC []))
          (polyAll2 hMulLink (hdw.comp hA) hms
            (hApp (hms.comp hA) ((he.comp polyJProd).comp hDel)))))
  have hJobDw : IsPolyTime fun s =>
      jobDwRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    combine Bool.and
      (combine Bool.or
        (combine Bool.and (polyNotB (polyNatLt (hdw.comp hF) (he.comp polyJComp)))
          (polyNatEq (he.comp polyJTard) (hC [])))
        (polyNatAdd (hdw.comp hF) (he.comp polyJTard) (he.comp polyJComp)))
      hMulOk
  -- Cross-job machine non-overlap check.
  have hClash : IsPolyTime fun s => opClashFreeRaw (firstFrame s) (afterFrame s) :=
    polyNotB (combine Bool.and (polyNatEq (hF.comp hF) (hA.comp hF))
      (polyNatEq (hF.comp hA) (hA.comp hA)))
  have hInnerNoOv : IsPolyTime fun s => allF opClashFreeRaw (afterFrame s) (firstFrame s) :=
    polyAllF hClash hA hF
  have hPairNoOv : IsPolyTime fun s => pairNoOverlapRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNatEq (hF.comp polyJIdx) (hA.comp polyJIdx))
      (polyAllF hInnerNoOv (hA.comp polyJOps) (hF.comp polyJOps))
  have hOuterNoOv : IsPolyTime fun s => allF pairNoOverlapRaw (afterFrame s) (firstFrame s) :=
    polyAllF hPairNoOv hA hF
  have hNoOv : IsPolyTime fun s => noOverlapRaw (W s) :=
    polyAllF hOuterNoOv hW hW
  -- Running sum and strict job-key chain check.
  have hSumLink : IsPolyTime fun s =>
      sumLinkRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyIteB ((hA.comp hA).comp polyIsEmpty)
      (polyNotB (polyNatLt hF ((hA.comp hF).comp polyJSum)))
      (combine Bool.and (polyNatLt ((hA.comp hF).comp polyJIdx) ((hA.comp hA).comp polyJIdx))
        (polyNatAdd ((hA.comp hF).comp polyJSum) ((hA.comp hA).comp polyJProd)
          ((hA.comp hA).comp polyJSum)))
  have hSumOk : IsPolyTime fun s => sumOkRaw (instK (X s)) (W s) :=
    polyIteB (hW.comp polyIsEmpty) (polyHead (hC [true]))
      (combine Bool.and
        (polyNatEq ((hW.comp hF).comp polyJSum) ((hW.comp hF).comp polyJProd))
        (polyAll2 hSumLink (hX.comp polyInstK) hW (hApp (hW.comp hA) (hC (delimit [])))))
  exact combine Bool.and
    (combine Bool.and
      (combine Bool.and
        (combine Bool.and hInstWf (polyAll2 hJobOps (hC []) (hX.comp polyInstJobs) hW))
        (polyAll2 hJobDw (hC []) (hX.comp polyInstDw) hW))
      hNoOv)
    hSumOk

private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := MultiPurposeUnitJobShopWeightedTardinessInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome &&
    checkRaw q.1 q.2

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hnat := polyDecodable_nat
  have hpair : PolyDecodable (ℕ × ℕ) := polyDecodable_prod hnat hnat
  have hop : PolyDecodable (ℕ × List ℕ) := polyDecodable_prod hnat (polyDecodable_list hnat)
  have hinst : PolyDecodable MultiPurposeUnitJobShopWeightedTardinessInstance :=
    polyDecodable_prod
      (polyDecodable_prod hnat
        (polyDecodable_prod (polyDecodable_list (polyDecodable_list hop)) hnat))
      (polyDecodable_list hpair)
  have hcert : PolyDecodable Certificate :=
    polyDecodable_list
      (polyDecodable_prod hnat (polyDecodable_prod hnat (polyDecodable_prod hnat
        (polyDecodable_prod hnat (polyDecodable_prod hnat
          (polyDecodable_prod (polyDecodable_list hpair) (polyDecodable_list hnat)))))))
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-! ### The certificate is short -/

private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

private theorem length_encode_list_le {α : Type} [BitstringEncoding α] (m : ℕ) :
    ∀ l : List α, (∀ e ∈ l, (bitEncode e).length ≤ m) →
      (bitEncode l).length ≤ l.length * (2 * m + 1)
  | [], _ => by simp only [List.length_nil, Nat.zero_mul]; rfl
  | e :: l, h => by
    have he := h e List.mem_cons_self
    have hl := length_encode_list_le m l fun f hf => h f (List.mem_cons_of_mem _ hf)
    change (delimit (bitEncode e) ++ bitEncode l).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul]
    omega

private theorem length_certificate_le {x : List Bool}
    {i : MultiPurposeUnitJobShopWeightedTardinessInstance}
    (hx : bitDecode x = some i) {cert : Certificate}
    (hlen : cert.length = i.1.2.1.length)
    (hb : ∀ e ∈ cert,
      let N := (i.1.2.1.map List.length).sum
      e.1 < i.1.2.1.length ∧ e.2.1 ≤ N ∧ e.2.2.1 ≤ N ∧
        (∃ j : Fin i.2.length, e.2.2.2.1 ≤ i.2[j.1].2 * N ∧
          ∀ u ∈ e.2.2.2.2.2.2, u ≤ i.2[j.1].2 * N) ∧
        e.2.2.2.2.1 ≤
          i.1.2.1.length * ((Finset.univ.sup fun j : Fin i.2.length => i.2[j.1].2) * N) ∧
        e.2.2.2.2.2.1.length ≤ N ∧
        (∀ p ∈ e.2.2.2.2.2.1, p.1 ≤ 2 ∧ p.2 < N) ∧
        e.2.2.2.2.2.2.length ≤ N) :
    (bitEncode cert).length ≤ 200 * (x.length + 1) ^ 3 := by
  obtain ⟨⟨m, jobs, K⟩, dw⟩ := i
  obtain ⟨-, hjobs, -, hdw⟩ := inst_fields hx
  dsimp only at hlen hb
  set L := x.length
  set N := (jobs.map List.length).sum
  have f1 := length_frames x
  have f2 := length_frames (firstFrame x)
  have f3 := length_frames (afterFrame (firstFrame x))
  have hjobsL : (instJobs x).length ≤ L := by simp only [instJobs, L]; omega
  have hdwL : (instDw x).length ≤ L := by simp only [instDw, L]; omega
  have hnL : jobs.length ≤ L :=
    (Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hjobs).trans hjobsL
  have hNL : N ≤ L :=
    (sum_le_of_decode List.length
      (fun _ _ h => Cslib.Complexity.PolynomialEncoding.decoded_list_length_le h) hjobs).trans
      hjobsL
  have hdwSize : ∀ a ∈ dw, a.2.size ≤ L := by
    have hpart : ∀ q (a : ℕ × ℕ), bitDecode q = some a → a.2.size ≤ q.length := by
      intro q a hq
      obtain ⟨p, t, rfl, -, ht⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hq
      have h2 := size_decodeNat_le t
      rw [Option.some.inj ht] at h2
      simp only [List.length_append, length_delimit]
      omega
    have hsum := sum_le_of_decode (fun a : ℕ × ℕ => a.2.size) hpart hdw
    intro a ha
    exact ((List.le_sum_of_mem (List.mem_map_of_mem (f := fun a : ℕ × ℕ => a.2.size) ha)).trans
      hsum).trans hdwL
  have hdwLt : ∀ a ∈ dw, a.2 < 2 ^ L := fun a ha => Nat.size_le.mp (hdwSize a ha)
  have hmaxLe : (Finset.univ.sup fun j : Fin dw.length => dw[j.1].2) ≤ 2 ^ L :=
    Finset.sup_le fun j _ => (hdwLt _ (List.getElem_mem j.isLt)).le
  have hLpow : L < 2 ^ L := Nat.lt_two_pow_self
  have hpow2 : 2 ^ L * L < 2 ^ (2 * L) := by
    rw [two_mul, pow_add]
    exact Nat.mul_lt_mul_of_pos_left hLpow (Nat.two_pow_pos L)
  have hpow3 : L * (2 ^ L * L) < 2 ^ (3 * L) := by
    calc L * (2 ^ L * L) ≤ L * 2 ^ (2 * L) := Nat.mul_le_mul_left L hpow2.le
      _ < 2 ^ L * 2 ^ (2 * L) := Nat.mul_lt_mul_of_pos_right hLpow (Nat.two_pow_pos _)
      _ = 2 ^ (3 * L) := by rw [← pow_add, show L + 2 * L = 3 * L by omega]
  have hentry : ∀ e ∈ cert, (bitEncode e).length ≤ 8 * L ^ 2 + 39 * L + 6 := by
    intro e he
    obtain ⟨hidx, hC, hT, ⟨j, hP, hms⟩, hS, hopsLen, hopsB, hmsLen⟩ := hb e he
    have hidxS : e.1.size ≤ L := Nat.size_le.mpr (lt_of_lt_of_le (hidx.trans_le hnL) hLpow.le)
    have hCS : e.2.1.size ≤ L := Nat.size_le.mpr ((hC.trans hNL).trans_lt hLpow)
    have hTS : e.2.2.1.size ≤ L := Nat.size_le.mpr ((hT.trans hNL).trans_lt hLpow)
    have hwj : dw[j.1].2 ≤ 2 ^ L := (hdwLt _ (List.getElem_mem j.isLt)).le
    have hPS : e.2.2.2.1.size ≤ 2 * L := Nat.size_le.mpr <|
      (hP.trans (Nat.mul_le_mul hwj hNL)).trans_lt hpow2
    have hSS : e.2.2.2.2.1.size ≤ 3 * L := Nat.size_le.mpr <|
      (hS.trans (Nat.mul_le_mul hnL (Nat.mul_le_mul hmaxLe hNL))).trans_lt hpow3
    have hopsEnc : (bitEncode e.2.2.2.2.2.1).length ≤ L * (2 * L + 11) := by
      have h1 := length_encode_list_le (L + 5) e.2.2.2.2.2.1 fun p hp => by
        obtain ⟨ha, hσ⟩ := hopsB p hp
        have haS : p.1.size ≤ 2 := Nat.size_le.mpr (by omega)
        have hσS : p.2.size ≤ L := Nat.size_le.mpr ((hσ.trans_le hNL).trans hLpow)
        rw [BinaryNatEncoding.bitEncode_pair_nat_length]
        omega
      exact h1.trans (Nat.mul_le_mul (hopsLen.trans hNL) (by omega))
    have hmsEnc : (bitEncode e.2.2.2.2.2.2).length ≤ L * (4 * L + 1) := by
      have h1 := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le
        e.2.2.2.2.2.2 (2 * L) fun u hu =>
          Nat.size_le.mpr ((hms u hu).trans (Nat.mul_le_mul hwj hNL) |>.trans_lt hpow2)
      exact h1.trans (Nat.mul_le_mul (hmsLen.trans hNL) (by omega))
    obtain ⟨idx, C, T, P, S, ops, ms⟩ := e
    change (delimit (bitEncode idx) ++ (delimit (bitEncode C) ++ (delimit (bitEncode T) ++
      (delimit (bitEncode P) ++ (delimit (bitEncode S) ++
        (delimit (bitEncode ops) ++ bitEncode ms)))))).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    dsimp only at hidxS hCS hTS hPS hSS hopsEnc hmsEnc
    nlinarith
  have hlist := length_encode_list_le (8 * L ^ 2 + 39 * L + 6) cert hentry
  have hcertLen : cert.length ≤ L := hlen.symm ▸ hnL
  have hbound : (bitEncode cert).length ≤ L * (2 * (8 * L ^ 2 + 39 * L + 6) + 1) :=
    hlist.trans (Nat.mul_le_mul_right _ hcertLen)
  nlinarith

/-- **MULTIPURPOSE-MACHINE JOB SHOP `JMPM2|p_ij=1|Σw_iT_i` belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem multiPurposeUnitJobShopWeightedTardiness_mem_NP :
    multiPurposeUnitJobShopWeightedTardinessDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 200 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := MultiPurposeUnitJobShopWeightedTardinessInstance) x with
  | none =>
    simp [multiPurposeUnitJobShopWeightedTardinessDec, hx, verify]
  | some i =>
    simp only [multiPurposeUnitJobShopWeightedTardinessDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨cert, hcert, hlen, hb⟩ := check_complete hw hf
      refine ⟨bitEncode cert, ?_, ?_⟩
      · have hle := length_certificate_le hx hlen hb
        simpa [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
          Polynomial.eval_X, Polynomial.eval_one] using hle
      · simp [verify, hx, checkRaw_eq hx (bitDecode_bitEncode cert), hcert]
    · rintro ⟨w, -, hv⟩
      simp only [verify, Bool.and_eq_true] at hv
      obtain ⟨⟨-, hwd⟩, hc⟩ := hv
      obtain ⟨cert, hcert⟩ := Option.isSome_iff_exists.mp hwd
      rw [checkRaw_eq hx hcert] at hc
      exact check_sound hc

end MetaMathlibExt.Complexity.NPComplete.MultiPurposeUnitJobShopWeightedTardiness
