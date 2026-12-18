/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.O3UnitChainsLateJobsDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.List.Sort
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# OPEN SHOP `O3|p_ij=1;chains|ΣU_i` belongs to NP

This module proves `o3UnitChainsLateJobs_mem_NP`: the decision problem `o3UnitChainsLateJobsDec`
(defined in `CSLibExt.Complexity.NPComplete.O3UnitChainsLateJobsDefs`) belongs to
`Cslib.Complexity.NP`.

* **Schedule compression.** Given any feasible three-machine unit-time open-shop schedule on `n`
  jobs, replacing each start time `t` by the number of distinct occupied start times strictly below
  `t` preserves strict order among start times, never increases any start time, keeps every
  schedule constraint, does not increase the number of late jobs, and places all `3n` start times
  strictly below `3n`.
* **Certificate.** For an instance `(d, chains, K)` with `n = d.length` jobs and
  `m = chains.length` chain arcs, a certificate records:
  - for each job `j`, its three start times `(s₀, s₁, s₂)`, a strictly increasing job identifier
    `jid`, and a slot index `lidx` among late jobs, used only if the job is late;
  - the list `jobIds` of job identifiers and three machine inverse tables `mInv₀, mInv₁, mInv₂`
    mapping each start time on machine `k` back to `jid` (certifying machine injectivity);
  - a strictly increasing list `arcIds` of length `m` and two chain inverse tables `cInv₁, cInv₂`
    mapping arc endpoints back to `arcIds` (certifying `chains.Nodup`, out-degree at most `1`, and
    in-degree at most `1`);
  - a table `lateInv` of length `L ≤ K` mapping each late job's slot back to `jid` (certifying at
    most `K` late jobs), together with `L` and a strict upper bound `top` for `jobIds` and
    `arcIds`.
  Acyclicity of `chains` follows from the precedence inequalities on machine `0`.
* **Verifier.** `o3UnitChainsLateJobsVerify` checks that the instance and certificate are decodable
  under the repository encoding (accepting noncanonical binary natural payloads as well as
  canonical ones) and runs the raw check composed from
  `Cslib.Complexity.PolynomialEncoding.FrameLoop` and
  `Cslib.Complexity.PolynomialEncoding.StreamScan`.

Source: derived here.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.O3UnitChainsLateJobs

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open F3UnitChainsLateJobs (F3UnitChainsLateJobsInstance ChainsWellFormed WellFormed)
open UnitOpenShopOutTreeMaxLateness (IsUnitOpenShopSchedule)
open UnitFlowShopPrecedenceMakespan (Prec)
open MultipurposeFlowShopPrecedenceMakespan (completionTime)
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### Schedule compression -/

private theorem completionTime_eq_max {n : ℕ} (σ : Fin 3 → Fin n → ℕ) (j : Fin n) :
    completionTime (fun _ _ => 1) (fun j k => σ k j) j =
      max (σ 0 j + 1) (max (σ 1 j + 1) (σ 2 j + 1)) := by
  unfold completionTime
  have h : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  rw [h, Finset.sup_insert, Finset.sup_insert, Finset.sup_singleton]

private theorem lt_completionTime_iff {n : ℕ} (σ : Fin 3 → Fin n → ℕ) (j : Fin n) (dj : ℕ) :
    dj < completionTime (fun _ _ => 1) (fun j k => σ k j) j ↔
      ¬ (σ 0 j < dj ∧ σ 1 j < dj ∧ σ 2 j < dj) := by
  rw [completionTime_eq_max]
  omega

/-- Compressing occupied time slots keeps feasibility, does not increase the number of late jobs,
and places every start time strictly below `3n`. -/
private theorem exists_bounded_schedule (i : F3UnitChainsLateJobsInstance)
    (h : O3UnitChainsLateJobsFeasible i) :
    ∃ σ : Fin 3 → Fin i.1.length → ℕ,
      IsUnitOpenShopSchedule 3 i.1.length i.2.1 σ ∧
      (∀ k j, σ k j < 3 * i.1.length) ∧
      (Finset.univ.filter fun j : Fin i.1.length =>
        i.1.get j < completionTime (fun _ _ => 1) (fun j k => σ k j) j).card ≤ i.2.2 := by
  classical
  obtain ⟨σ, hS, hcard⟩ := h
  let n := i.1.length
  let T : Finset ℕ := Finset.univ.image fun p : Fin 3 × Fin n => σ p.1 p.2
  let f : ℕ → ℕ := fun t => (T.filter (· < t)).card
  have hTcard : T.card ≤ 3 * n := by
    calc T.card ≤ (Finset.univ : Finset (Fin 3 × Fin n)).card := Finset.card_image_le
      _ = 3 * n := by simp
  have hmem : ∀ k j, σ k j ∈ T := fun k j =>
    Finset.mem_image.mpr ⟨(k, j), Finset.mem_univ _, rfl⟩
  have hf_lt : ∀ {a b}, a ∈ T → a < b → f a < f b := by
    intro a b ha hab
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
    · intro x hx
      simp only [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, hx.2.trans hab⟩
    · intro heq
      have hmem_b : a ∈ T.filter (· < b) := Finset.mem_filter.mpr ⟨ha, hab⟩
      rw [← heq] at hmem_b
      exact lt_irrefl a (Finset.mem_filter.mp hmem_b).2
  have hf_le : ∀ t, f t ≤ t := by
    intro t
    calc (T.filter (· < t)).card ≤ (Finset.range t).card := by
          refine Finset.card_le_card fun x hx => ?_
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
      _ = t := Finset.card_range t
  have hf_bound : ∀ {a}, a ∈ T → f a < 3 * n := by
    intro a ha
    have hlt : (T.filter (· < a)).card < T.card := by
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩)
      intro heq
      have hmem_a : a ∈ T.filter (· < a) := heq.symm ▸ ha
      exact lt_irrefl a (Finset.mem_filter.mp hmem_a).2
    exact hlt.trans_le hTcard
  have hf_inj : ∀ {a b}, a ∈ T → b ∈ T → f a = f b → a = b := by
    intro a b ha hb heq
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact absurd heq (hf_lt ha hlt).ne
    · rfl
    · exact absurd heq.symm (hf_lt hb hgt).ne
  let σ' : Fin 3 → Fin n → ℕ := fun k j => f (σ k j)
  refine ⟨σ', ⟨?_, ?_, ?_⟩, fun k j => hf_bound (hmem k j), ?_⟩
  · intro k j₁ j₂ heq
    exact hS.1 k (hf_inj (hmem k j₁) (hmem k j₂) heq)
  · intro j k₁ k₂ heq
    exact hS.2.1 j (hf_inj (hmem k₁ j) (hmem k₂ j) heq)
  · intro a b hab k k'
    have hlt : σ k a < σ k' b := by have := hS.2.2 a b hab k k'; omega
    change f (σ k a) + 1 ≤ f (σ k' b)
    have := hf_lt (hmem k a) hlt
    omega
  · refine (Finset.card_le_card fun j hj => ?_).trans hcard
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_completionTime_iff] at hj ⊢
    intro ⟨h0, h1, h2⟩
    exact hj ⟨(hf_le _).trans_lt h0, (hf_le _).trans_lt h1, (hf_le _).trans_lt h2⟩

/-! ### The certificate and decoded check -/

/-- Per-job certificate record: `((s₀, s₁, s₂), (jid, lidx))`. -/
private abbrev JobCert := (ℕ × ℕ × ℕ) × (ℕ × ℕ)

/-- Full certificate:
`((jobs, jobIds, mInv0, mInv1, mInv2), (arcIds, cInv1, cInv2), (lateInv, L, top))`. -/
private abbrev Cert :=
  (List JobCert × List ℕ × List ℕ × List ℕ × List ℕ) ×
  (List ℕ × List ℕ × List ℕ) ×
  (List ℕ × ℕ × ℕ)

/-- Every entry of `xs` is strictly below the next entry, and the last is strictly below `top`. -/
private def strictInc (top : ℕ) (xs : List ℕ) : Bool :=
  xs.isEmpty || (xs.zip (xs.tail ++ [top])).all fun p => decide (p.1 < p.2)

/-- Per-job check: distinct operation start times, machine inverse consistency, and late-slot
consistency when the job exceeds its due date. -/
private def jobOk (m0 m1 m2 linv : List ℕ) (dj : ℕ) (je : JobCert) : Bool :=
  let s0 := je.1.1
  let s1 := je.1.2.1
  let s2 := je.1.2.2
  let jid := je.2.1
  let lidx := je.2.2
  !decide (s0 = s1) && !decide (s0 = s2) && !decide (s1 = s2) &&
    decide (m0.getD s0 0 = jid) &&
    decide (m1.getD s1 0 = jid) &&
    decide (m2.getD s2 0 = jid) &&
    ((decide (s0 < dj) && decide (s1 < dj) && decide (s2 < dj)) ||
      (decide (lidx < linv.length) && decide (linv.getD lidx 0 = jid)))

/-- Chain endpoint uniqueness check via the inverse tables `c1` and `c2`. -/
private def arcInvOk (c1 c2 : List ℕ) (arc : ℕ × ℕ) (aid : ℕ) : Bool :=
  decide (c1.getD arc.1 0 = aid) && decide (c2.getD arc.2 0 = aid)

/-- Chain range and precedence check for one arc `(u, v)`. -/
private def chainOk (d : List ℕ) (jobs : List JobCert) (arc : ℕ × ℕ) : Bool :=
  let u := arc.1
  let v := arc.2
  let us := (jobs.getD u ((0, 0, 0), (0, 0))).1
  let vs := (jobs.getD v ((0, 0, 0), (0, 0))).1
  decide (u < d.length) && decide (v < d.length) &&
    decide (u < jobs.length) && decide (v < jobs.length) &&
    decide (us.1 < vs.1) && decide (us.1 < vs.2.1) && decide (us.1 < vs.2.2) &&
    decide (us.2.1 < vs.1) && decide (us.2.1 < vs.2.1) && decide (us.2.1 < vs.2.2) &&
    decide (us.2.2 < vs.1) && decide (us.2.2 < vs.2.1) && decide (us.2.2 < vs.2.2)

/-- Decoded certificate check. -/
private def check (i : F3UnitChainsLateJobsInstance) (cert : Cert) : Bool :=
  let (d, chains, K) := i
  let ((jobs, jobIds, m0, m1, m2), (arcIds, c1, c2), (linv, L, top)) := cert
  strictInc top jobIds &&
    (decide (jobs.length = jobIds.length) &&
      (jobs.zip jobIds).all fun p => decide (p.1.2.1 = p.2)) &&
    (decide (d.length = jobs.length) &&
      (d.zip jobs).all fun p => jobOk m0 m1 m2 linv p.1 p.2) &&
    strictInc top arcIds &&
    (decide (chains.length = arcIds.length) &&
      (chains.zip arcIds).all fun p => arcInvOk c1 c2 p.1 p.2) &&
    chains.all (chainOk d jobs) &&
    decide (linv.length = L) &&
    !decide (K < L)

/-! ### Soundness and completeness of the decoded check -/

private theorem strictInc_step {top : ℕ} {xs : List ℕ} (h : strictInc top xs = true)
    {k : ℕ} (hk : k + 1 < xs.length) : xs[k] < xs[k + 1] := by
  cases xs with
  | nil => simp at hk
  | cons a rest =>
    simp only [strictInc, List.isEmpty_cons, Bool.false_or, List.tail_cons, List.all_eq_true,
      decide_eq_true_eq] at h
    have hlen : k < ((a :: rest).zip (rest ++ [top])).length := by
      simp only [List.length_zip, List.length_cons, List.length_append, List.length_nil] at hk ⊢
      omega
    have hmem : ((a :: rest).zip (rest ++ [top]))[k] ∈ (a :: rest).zip (rest ++ [top]) :=
      List.getElem_mem hlen
    have hlt := h _ hmem
    rw [List.getElem_zip] at hlt
    have hk' : k < rest.length := by simp at hk; omega
    simp only [List.getElem_append_left hk'] at hlt
    simpa [List.getElem_cons_succ] using hlt

private theorem strictInc_inj {top : ℕ} {xs : List ℕ} (h : strictInc top xs = true)
    {p q : Fin xs.length} (heq : xs[p.1] = xs[q.1]) : p = q :=
  (List.isChain_iff_getElem.mpr fun _ hk => strictInc_step h hk).sortedLT.strictMono_get.injective
    (by simpa only [List.get_eq_getElem] using heq)

private theorem strictInc_range {k top : ℕ} (h : k ≤ top) :
    strictInc top (List.range k) = true := by
  cases k with
  | zero => rfl
  | succ k =>
    have hne : (List.range (k + 1)).isEmpty = false := by simp
    rw [strictInc, hne, Bool.false_or, List.all_eq_true]
    intro p hp
    rw [decide_eq_true_eq]
    rw [List.mem_iff_getElem] at hp
    obtain ⟨idx, hidx, rfl⟩ := hp
    have hlt_len : idx < k + 1 := by
      simp only [List.length_zip, List.length_range, List.length_append, List.length_tail,
        List.length_cons, List.length_nil] at hidx
      omega
    rw [List.getElem_zip, List.getElem_range]
    by_cases hlast : idx < k
    · have htail : idx < (List.range (k + 1)).tail.length := by simp; omega
      rw [List.getElem_append_left htail, List.getElem_tail, List.getElem_range]
      omega
    · have htail : (List.range (k + 1)).tail.length = k := by simp
      have hidx_eq : idx = k := by omega
      subst hidx_eq
      rw [List.getElem_append_right (by omega)]
      simp only [htail, Nat.sub_self, List.getElem_singleton]
      omega

private theorem zip_all_getElem {α β : Type} {xs : List α} {ys : List β} {P : α → β → Bool}
    (hlen : xs.length = ys.length) (h : (xs.zip ys).all (fun p => P p.1 p.2) = true)
    {k : ℕ} (hk : k < xs.length) : P xs[k] (ys[k]'(by rw [← hlen]; exact hk)) = true := by
  have hzk : k < (xs.zip ys).length := by rw [List.length_zip, ← hlen, min_self]; exact hk
  have hmem := (List.all_eq_true.mp h) _ (List.getElem_mem hzk)
  simpa [List.getElem_zip] using hmem

/-- **Soundness.** A passing certificate yields a well-formed, feasible instance. -/
private theorem check_sound {i : F3UnitChainsLateJobsInstance} {cert : Cert}
    (h : check i cert = true) : WellFormed i ∧ O3UnitChainsLateJobsFeasible i := by
  obtain ⟨d, chains, K⟩ := i
  obtain ⟨⟨jobs, jobIds, m0, m1, m2⟩, ⟨arcIds, c1, c2⟩, ⟨linv, L, top⟩⟩ := cert
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hJInc, hJLen, hJMatch⟩, hDLen, hJobsOk⟩, hAInc⟩, hALen, hArcInv⟩,
    hChainsOk⟩, hLLen⟩, hKLe⟩ := h
  have hK : L ≤ K := Nat.not_lt.mp hKLe
  let σ : Fin 3 → Fin d.length → ℕ := fun k j =>
    let s := (jobs[j.1]'(hDLen ▸ j.2)).1
    match k with
    | ⟨0, _⟩ => s.1
    | ⟨1, _⟩ => s.2.1
    | ⟨2, _⟩ => s.2.2
  have hJid : ∀ j : Fin d.length,
      (jobs[j.1]'(hDLen ▸ j.2)).2.1 = jobIds[j.1]'(hJLen ▸ hDLen ▸ j.2) := by
    intro j
    have hj : j.1 < jobs.length := by rw [← hDLen]; exact j.2
    have hm := zip_all_getElem (P := fun e k => decide (e.2.1 = k)) hJLen hJMatch hj
    simpa using hm
  have hJid_inj : ∀ {j₁ j₂ : Fin d.length},
      (jobs[j₁.1]'(hDLen ▸ j₁.2)).2.1 = (jobs[j₂.1]'(hDLen ▸ j₂.2)).2.1 → j₁ = j₂ := by
    intro j₁ j₂ heq
    rw [hJid j₁, hJid j₂] at heq
    have hfin := strictInc_inj hJInc (p := ⟨j₁.1, hJLen ▸ hDLen ▸ j₁.2⟩)
      (q := ⟨j₂.1, hJLen ▸ hDLen ▸ j₂.2⟩) heq
    exact Fin.ext (congrArg (·.1) hfin)
  have hJob : ∀ j : Fin d.length,
      jobOk m0 m1 m2 linv d[j.1] (jobs[j.1]'(hDLen ▸ j.2)) = true :=
    fun j => zip_all_getElem hDLen hJobsOk j.2
  have hChain : ∀ a ∈ chains, chainOk d jobs a = true := List.all_eq_true.mp hChainsOk
  have hbounds : ∀ a ∈ chains, a.1 < d.length ∧ a.2 < d.length := by
    intro a ha
    have hc := hChain a ha
    simp only [chainOk, Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨hc.1.1.1.1.1.1.1.1.1.1.1.1, hc.1.1.1.1.1.1.1.1.1.1.1.2⟩
  have hSched : IsUnitOpenShopSchedule 3 d.length chains σ := by
    refine ⟨?_, ?_, ?_⟩
    · intro k j₁ j₂ heq
      have h1 := hJob j₁
      have h2 := hJob j₂
      simp only [jobOk, Bool.and_eq_true, decide_eq_true_eq] at h1 h2
      fin_cases k
      · exact hJid_inj (h1.1.1.1.2.symm.trans
          (by simpa [σ] using (congrArg (m0.getD · 0) heq).trans h2.1.1.1.2))
      · exact hJid_inj (h1.1.1.2.symm.trans
          (by simpa [σ] using (congrArg (m1.getD · 0) heq).trans h2.1.1.2))
      · exact hJid_inj (h1.1.2.symm.trans
          (by simpa [σ] using (congrArg (m2.getD · 0) heq).trans h2.1.2))
    · intro j k₁ k₂ heq
      have hj := hJob j
      simp only [jobOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hj
      obtain ⟨h01, h02⟩ := hj.1.1.1.1.1
      have h12 := hj.1.1.1.1.2
      fin_cases k₁ <;> fin_cases k₂ <;> first | rfl | exact absurd heq (by simpa [σ] using h01) |
        exact absurd heq (by simpa [σ] using h02) | exact absurd heq (by simpa [σ] using h12) |
        exact absurd heq.symm (by simpa [σ] using h01) |
        exact absurd heq.symm (by simpa [σ] using h02) |
        exact absurd heq.symm (by simpa [σ] using h12)
    · intro a b hab k k'
      have ha : a.1 < jobs.length := by rw [← hDLen]; exact a.2
      have hb : b.1 < jobs.length := by rw [← hDLen]; exact b.2
      have hc := hChain (a.1, b.1) hab
      simp only [chainOk, Bool.and_eq_true, decide_eq_true_eq,
        List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb] at hc
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, h00⟩, h01⟩, h02⟩, h10⟩, h11⟩, h12⟩, h20⟩, h21⟩, h22⟩ := hc
      fin_cases k <;> fin_cases k' <;> simp only [σ] <;> omega
  have hLateCard : (Finset.univ.filter fun j : Fin d.length =>
      d.get j < completionTime (fun _ _ => 1) (fun j k => σ k j) j).card ≤ K := by
    let S := Finset.univ.filter fun j : Fin d.length =>
      d.get j < completionTime (fun _ _ => 1) (fun j k => σ k j) j
    have hS : ∀ j ∈ S, (jobs[j.1]'(hDLen ▸ j.2)).2.2 < linv.length ∧
        linv.getD (jobs[j.1]'(hDLen ▸ j.2)).2.2 0 = (jobs[j.1]'(hDLen ▸ j.2)).2.1 := by
      intro j hj
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, List.get_eq_getElem,
        lt_completionTime_iff] at hj
      have ho := hJob j
      simp only [jobOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ho
      rcases ho.2 with ⟨⟨h0, h1⟩, h2⟩ | ⟨hlt, heq⟩
      · exact absurd ⟨h0, h1, h2⟩ hj
      · exact ⟨hlt, heq⟩
    have hcard_le : S.card ≤ (Finset.range linv.length).card := by
      refine Finset.card_le_card_of_injOn (fun j => (jobs[j.1]'(hDLen ▸ j.2)).2.2)
        (fun j hj => Finset.mem_coe.mpr (Finset.mem_range.mpr (hS j hj).1)) ?_
      intro j₁ hj₁ j₂ hj₂ heq
      have e1 := (hS j₁ hj₁).2
      have e2 := (hS j₂ hj₂).2
      exact hJid_inj (e1.symm.trans ((congrArg (linv.getD · 0) heq).trans e2))
    rw [Finset.card_range, hLLen] at hcard_le
    exact hcard_le.trans hK
  have hfst_inj : ∀ {p q : Fin chains.length}, chains[p.1].1 = chains[q.1].1 → p = q := by
    intro p q heq
    have hp := zip_all_getElem hALen hArcInv p.2
    have hq := zip_all_getElem hALen hArcInv q.2
    simp only [arcInvOk, Bool.and_eq_true, decide_eq_true_eq] at hp hq
    have hfin := strictInc_inj hAInc (p := ⟨p.1, hALen ▸ p.2⟩) (q := ⟨q.1, hALen ▸ q.2⟩)
      (hp.1.symm.trans ((congrArg (c1.getD · 0) heq).trans hq.1))
    exact Fin.ext (congrArg (·.1) hfin)
  have hsnd_inj : ∀ {p q : Fin chains.length}, chains[p.1].2 = chains[q.1].2 → p = q := by
    intro p q heq
    have hp := zip_all_getElem hALen hArcInv p.2
    have hq := zip_all_getElem hALen hArcInv q.2
    simp only [arcInvOk, Bool.and_eq_true, decide_eq_true_eq] at hp hq
    have hfin := strictInc_inj hAInc (p := ⟨p.1, hALen ▸ p.2⟩) (q := ⟨q.1, hALen ▸ q.2⟩)
      (hp.2.symm.trans ((congrArg (c2.getD · 0) heq).trans hq.2))
    exact Fin.ext (congrArg (·.1) hfin)
  have hwf : WellFormed (d, chains, K) := by
    refine ⟨?_, hbounds, ?_, ?_, ?_⟩
    · rw [List.nodup_iff_injective_getElem]
      intro p q heq
      exact hfst_inj (congrArg Prod.fst heq)
    · intro a ha b hb hab
      obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.mp ha
      obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hb
      have heq := congrArg Fin.val (hfst_inj (p := ⟨p, hp⟩) (q := ⟨q, hq⟩) hab)
      subst heq
      rfl
    · intro a ha b hb hab
      obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.mp ha
      obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hb
      have heq := congrArg Fin.val (hsnd_inj (p := ⟨p, hp⟩) (q := ⟨q, hq⟩) hab)
      subst heq
      rfl
    · have hpath : ∀ a b, Relation.TransGen (fun x y => (x, y) ∈ chains) a b →
          ∃ ha : a < d.length, ∃ hb : b < d.length, σ 0 ⟨a, ha⟩ < σ 0 ⟨b, hb⟩ := by
        intro a b hab
        induction hab with
        | single hstep =>
          obtain ⟨ha, hb⟩ := hbounds _ hstep
          dsimp only at ha hb
          have hle := hSched.2.2 ⟨a, ha⟩ ⟨_, hb⟩ hstep 0 0
          exact ⟨ha, hb, by omega⟩
        | tail _ hstep ih =>
          obtain ⟨ha, hc, hlt1⟩ := ih
          obtain ⟨hc', hb⟩ := hbounds _ hstep
          dsimp only at hc' hb
          have hle := hSched.2.2 ⟨_, hc'⟩ ⟨_, hb⟩ hstep 0 0
          exact ⟨ha, hb, lt_of_lt_of_le hlt1 (by omega)⟩
      intro v hv
      obtain ⟨_, _, hlt⟩ := hpath v v hv
      exact lt_irrefl _ hlt
  exact ⟨hwf, σ, hSched, hLateCard⟩

/-- Indices of late jobs under `σ`. -/
private def lateJobsOf (d : List ℕ) (σ : Fin 3 → Fin d.length → ℕ) : List ℕ :=
  (List.range d.length).filter fun j =>
    if hj : j < d.length then
      !(decide (σ 0 ⟨j, hj⟩ < d[j]) && decide (σ 1 ⟨j, hj⟩ < d[j]) && decide (σ 2 ⟨j, hj⟩ < d[j]))
    else false

/-- Inverse table mapping occupied start times on machine `k` back to job indices. -/
private def mInvOf (n : ℕ) (σ : Fin 3 → Fin n → ℕ) (k : Fin 3) : List ℕ :=
  (List.range (3 * n)).map fun t =>
    (((List.finRange n).find? fun j => decide (σ k j = t)).map Fin.val).getD 0

/-- Construct a certificate from a compressed feasible schedule. -/
private def certOf (d : List ℕ) (chains : List (ℕ × ℕ))
    (σ : Fin 3 → Fin d.length → ℕ) : Cert :=
  let lateList := lateJobsOf d σ
  let jobs : List JobCert := (List.finRange d.length).map fun j =>
    ((σ 0 j, σ 1 j, σ 2 j), (j.1, lateList.idxOf j.1))
  let cInv1 : List ℕ := (List.range d.length).map fun u => (chains.map Prod.fst).idxOf u
  let cInv2 : List ℕ := (List.range d.length).map fun v => (chains.map Prod.snd).idxOf v
  ((jobs, List.range d.length, mInvOf d.length σ 0, mInvOf d.length σ 1, mInvOf d.length σ 2),
    (List.range chains.length, cInv1, cInv2), (lateList, lateList.length, d.length))

private theorem chains_fst_nodup {n : ℕ} {chains : List (ℕ × ℕ)}
    (hw : ChainsWellFormed n chains) : (chains.map Prod.fst).Nodup := by
  rw [List.nodup_map_iff_inj_on hw.1]
  intro a ha b hb hab
  exact hw.2.2.1 a ha b hb hab

private theorem chains_snd_nodup {n : ℕ} {chains : List (ℕ × ℕ)}
    (hw : ChainsWellFormed n chains) : (chains.map Prod.snd).Nodup := by
  rw [List.nodup_map_iff_inj_on hw.1]
  intro a ha b hb hab
  exact hw.2.2.2.1 a ha b hb hab

private theorem chains_length_le {n : ℕ} {chains : List (ℕ × ℕ)}
    (hw : ChainsWellFormed n chains) : chains.length ≤ n := by
  have hnd := chains_fst_nodup hw
  have hsub : (chains.map Prod.fst).toFinset ⊆ Finset.range n := by
    intro u hu
    rw [List.mem_toFinset, List.mem_map] at hu
    obtain ⟨a, ha, rfl⟩ := hu
    exact Finset.mem_range.mpr (hw.2.1 a ha).1
  calc chains.length = (chains.map Prod.fst).length := (List.length_map _).symm
    _ = (chains.map Prod.fst).toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ (Finset.range n).card := Finset.card_le_card hsub
    _ = n := Finset.card_range n

/-- **Completeness.** A well-formed instance with a bounded feasible schedule passes `check`. -/
private theorem check_complete {i : F3UnitChainsLateJobsInstance} (hw : WellFormed i)
    {σ : Fin 3 → Fin i.1.length → ℕ} (hS : IsUnitOpenShopSchedule 3 i.1.length i.2.1 σ)
    (hbound : ∀ k j, σ k j < 3 * i.1.length)
    (hcard : (Finset.univ.filter fun j : Fin i.1.length =>
      i.1.get j < completionTime (fun _ _ => 1) (fun j k => σ k j) j).card ≤ i.2.2) :
    check i (certOf i.1 i.2.1 σ) = true := by
  obtain ⟨d, chains, K⟩ := i
  dsimp only at hw σ hS hbound hcard ⊢
  let lateList := lateJobsOf d σ
  let jobs : List JobCert := (List.finRange d.length).map fun j =>
    ((σ 0 j, σ 1 j, σ 2 j), (j.1, lateList.idxOf j.1))
  let cInv1 : List ℕ := (List.range d.length).map fun u => (chains.map Prod.fst).idxOf u
  let cInv2 : List ℕ := (List.range d.length).map fun v => (chains.map Prod.snd).idxOf v
  have hmInv : ∀ (k : Fin 3) (j : Fin d.length), (mInvOf d.length σ k).getD (σ k j) 0 = j.1 := by
    intro k j
    have hlt : σ k j < (mInvOf d.length σ k).length := by
      simp only [mInvOf, List.length_map, List.length_range]
      exact hbound k j
    rw [List.getD_eq_getElem _ _ hlt]
    simp only [mInvOf, List.getElem_map, List.getElem_range]
    have hsome : ((List.finRange d.length).find? fun j' => decide (σ k j' = σ k j)).isSome = true :=
      List.find?_isSome.mpr ⟨j, List.mem_finRange j, by simp⟩
    obtain ⟨j', hj'⟩ := Option.isSome_iff_exists.mp hsome
    have hpred := List.find?_some hj'
    simp only [decide_eq_true_eq] at hpred
    have heq : j' = j := hS.1 k hpred
    subst heq
    simp [hj']
  have hlate_nodup : lateList.Nodup := List.nodup_range.filter _
  have hlate_len : lateList.length ≤ K := by
    have heq : lateList.toFinset = (Finset.univ.filter fun j : Fin d.length =>
        d.get j < completionTime (fun _ _ => 1) (fun j k => σ k j) j).image Fin.val := by
      ext x
      simp only [lateList, lateJobsOf, List.mem_toFinset, List.mem_filter, List.mem_range,
        Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, List.get_eq_getElem,
        lt_completionTime_iff]
      constructor
      · rintro ⟨hx, hnot⟩
        refine ⟨⟨x, hx⟩, ?_, rfl⟩
        simp only [hx, ↓reduceDIte] at hnot
        intro ⟨h0, h1, h2⟩
        simp [h0, h1, h2] at hnot
      · rintro ⟨⟨x, hx⟩, hnot, rfl⟩
        refine ⟨hx, ?_⟩
        simp only [hx, ↓reduceDIte]
        cases h0 : decide (σ 0 ⟨x, hx⟩ < d[x]) <;> cases h1 : decide (σ 1 ⟨x, hx⟩ < d[x]) <;>
          cases h2 : decide (σ 2 ⟨x, hx⟩ < d[x])
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · exfalso
          exact hnot ⟨of_decide_eq_true h0, of_decide_eq_true h1, of_decide_eq_true h2⟩
    calc lateList.length = lateList.toFinset.card := (List.toFinset_card_of_nodup hlate_nodup).symm
      _ = ((Finset.univ.filter fun j : Fin d.length =>
            d.get j < completionTime (fun _ _ => 1) (fun j k => σ k j) j).image Fin.val).card := by
          rw [heq]
      _ ≤ (Finset.univ.filter fun j : Fin d.length =>
            d.get j < completionTime (fun _ _ => 1) (fun j k => σ k j) j).card :=
          Finset.card_image_le
      _ ≤ K := hcard
  have hJMatch : (jobs.zip (List.range d.length)).all (fun p => decide (p.1.2.1 = p.2)) = true := by
    rw [List.all_eq_true]
    intro p hp
    rw [List.mem_iff_getElem] at hp
    obtain ⟨idx, hidx, rfl⟩ := hp
    simp [jobs, List.getElem_zip]
  have hJobsOk : (d.zip jobs).all
      (fun p => jobOk (mInvOf d.length σ 0) (mInvOf d.length σ 1) (mInvOf d.length σ 2) lateList
        p.1 p.2) = true := by
    rw [List.all_eq_true]
    intro p hp
    rw [List.mem_iff_getElem] at hp
    obtain ⟨idx, hidx, rfl⟩ := hp
    have hlt : idx < d.length := by simp [jobs] at hidx; omega
    let j : Fin d.length := ⟨idx, hlt⟩
    simp only [List.getElem_zip, jobs, List.getElem_map, List.getElem_finRange, Fin.cast_mk,
      jobOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not]
    refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, hmInv 0 j⟩, hmInv 1 j⟩, hmInv 2 j⟩, ?_⟩
    · exact fun he => absurd (hS.2.1 j he) (by decide)
    · exact fun he => absurd (hS.2.1 j he) (by decide)
    · exact fun he => absurd (hS.2.1 j he) (by decide)
    · by_cases hon : σ 0 j < d[idx] ∧ σ 1 j < d[idx] ∧ σ 2 j < d[idx]
      · exact Or.inl ⟨⟨hon.1, hon.2.1⟩, hon.2.2⟩
      · right
        have hmem : idx ∈ lateList := by
          simp only [lateList, lateJobsOf, List.mem_filter, List.mem_range, hlt, true_and,
            ↓reduceDIte]
          cases h0 : decide (σ 0 j < d[idx]) <;> cases h1 : decide (σ 1 j < d[idx]) <;>
            cases h2 : decide (σ 2 j < d[idx])
          · rfl
          · rfl
          · rfl
          · rfl
          · rfl
          · rfl
          · rfl
          · exact absurd ⟨of_decide_eq_true h0, of_decide_eq_true h1, of_decide_eq_true h2⟩ hon
        have hidx_lt : lateList.idxOf idx < lateList.length := List.idxOf_lt_length_of_mem hmem
        refine ⟨hidx_lt, ?_⟩
        rw [List.getD_eq_getElem _ _ hidx_lt]
        exact List.getElem_idxOf hidx_lt
  have hArcInv : (chains.zip (List.range chains.length)).all
      (fun p => arcInvOk cInv1 cInv2 p.1 p.2) = true := by
    rw [List.all_eq_true]
    intro p hp
    rw [List.mem_iff_getElem] at hp
    obtain ⟨idx, hidx, rfl⟩ := hp
    have hlt : idx < chains.length := by
      simp only [List.length_zip, List.length_range, min_self] at hidx
      exact hidx
    have hb := hw.2.1 chains[idx] (List.getElem_mem hlt)
    have hlt1 : chains[idx].1 < cInv1.length := by
      simp only [cInv1, List.length_map, List.length_range]
      exact hb.1
    have hlt2 : chains[idx].2 < cInv2.length := by
      simp only [cInv2, List.length_map, List.length_range]
      exact hb.2
    simp only [List.getElem_zip, List.getElem_range, arcInvOk, Bool.and_eq_true, decide_eq_true_eq,
      List.getD_eq_getElem _ _ hlt1, List.getD_eq_getElem _ _ hlt2]
    simp only [cInv1, cInv2, List.getElem_map, List.getElem_range]
    have hnd1 := chains_fst_nodup hw
    have hnd2 := chains_snd_nodup hw
    have hlt1m : idx < (chains.map Prod.fst).length := by simp [hlt]
    have hlt2m : idx < (chains.map Prod.snd).length := by simp [hlt]
    have e1 := List.Nodup.idxOf_getElem hnd1 idx hlt1m
    have e2 := List.Nodup.idxOf_getElem hnd2 idx hlt2m
    exact ⟨by simpa using e1, by simpa using e2⟩
  have hChainsOk : chains.all (chainOk d jobs) = true := by
    rw [List.all_eq_true]
    intro a ha
    obtain ⟨hu, hv⟩ := hw.2.1 a ha
    have hju : a.1 < jobs.length := by
      simp only [jobs, List.length_map, List.length_finRange]
      exact hu
    have hjv : a.2 < jobs.length := by
      simp only [jobs, List.length_map, List.length_finRange]
      exact hv
    have hprec : ∀ k k' : Fin 3, σ k ⟨a.1, hu⟩ + 1 ≤ σ k' ⟨a.2, hv⟩ :=
      hS.2.2 ⟨a.1, hu⟩ ⟨a.2, hv⟩ ha
    simp only [chainOk, Bool.and_eq_true, decide_eq_true_eq, List.getD_eq_getElem _ _ hju,
      List.getD_eq_getElem _ _ hjv, jobs, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hu, hv⟩, hju⟩, hjv⟩, by have := hprec 0 0; omega⟩,
      by have := hprec 0 1; omega⟩, by have := hprec 0 2; omega⟩,
      by have := hprec 1 0; omega⟩, by have := hprec 1 1; omega⟩,
      by have := hprec 1 2; omega⟩, by have := hprec 2 0; omega⟩,
      by have := hprec 2 1; omega⟩, by have := hprec 2 2; omega⟩
  simp only [certOf, check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨⟨⟨strictInc_range le_rfl, by simp, hJMatch⟩,
    by simp, hJobsOk⟩, strictInc_range (chains_length_le hw)⟩,
    by simp, hArcInv⟩, hChainsOk⟩, trivial⟩, decide_eq_false_iff_not.mpr (Nat.not_lt.mpr hlate_len)⟩

/-! ### The raw bitstring verifier -/

/-- **Certificate verifier for `O3|p_ij=1;chains|ΣU_i`.** Given a pair `(x, w)` of bit strings,
`o3UnitChainsLateJobsVerify (x, w)` returns `true` if and only if `x` is decodable under the
repository encoding as an instance `(d, chains, K)` of type `List ℕ × List (ℕ × ℕ) × ℕ`, `w` is
decodable under the repository encoding as a certificate
`((jobs, jobIds, mInv0, mInv1, mInv2), (arcIds, cInv1, cInv2), (lateInv, L, top))` of type
`(List ((ℕ × ℕ × ℕ) × (ℕ × ℕ)) × List ℕ × List ℕ × List ℕ × List ℕ) ×`
`(List ℕ × List ℕ × List ℕ) × (List ℕ × ℕ × ℕ)`
(with natural-number payloads decoded by `Computability.decodeNat`, so noncanonical binary natural
payloads are accepted), and the decoded fields satisfy:
- `jobIds` and `arcIds` are strictly increasing with all entries strictly below `top`;
- `jobs` has the length of `d` and of `jobIds`, with each entry `((s0, s1, s2), (jid, lidx))`
  at position `j` having `jid = jobIds[j]` and distinct start times `s0, s1, s2`, satisfying
  `mInv0.getD s0 0 = jid`, `mInv1.getD s1 0 = jid`, `mInv2.getD s2 0 = jid`, and either
  `s0 < d_j ∧ s1 < d_j ∧ s2 < d_j` or `lidx < lateInv.length ∧ lateInv.getD lidx 0 = jid`;
- `chains` has the length of `arcIds`, with each arc `(u, v)` matching `arcIds` via
  `cInv1.getD u 0 = aid` and `cInv2.getD v 0 = aid`, satisfying `u < d.length`, `v < d.length`,
  `u < jobs.length`, `v < jobs.length`, and `s_k(u) < s_{k'}(v)` for all `k, k' ∈ {0, 1, 2}`;
- `lateInv.length = L` and `L ≤ K`.

Source: derived here. -/
public def o3UnitChainsLateJobsVerify (q : List Bool × List Bool) : Bool :=
  let x := q.1
  let w := q.2
  let d := firstFrame x
  let chains := firstFrame (afterFrame x)
  let K := afterFrame (afterFrame x)
  let g1 := firstFrame w
  let jobs := firstFrame g1
  let jobIds := firstFrame (afterFrame g1)
  let m0 := firstFrame (afterFrame (afterFrame g1))
  let m1 := firstFrame (afterFrame (afterFrame (afterFrame g1)))
  let m2 := afterFrame (afterFrame (afterFrame (afterFrame g1)))
  let g2 := firstFrame (afterFrame w)
  let arcIds := firstFrame g2
  let c1 := firstFrame (afterFrame g2)
  let c2 := afterFrame (afterFrame g2)
  let g3 := afterFrame (afterFrame w)
  let linv := firstFrame g3
  let L := firstFrame (afterFrame g3)
  let top := afterFrame (afterFrame g3)
  (bitDecode (α := F3UnitChainsLateJobsInstance) x).isSome &&
    (bitDecode (α :=
      (List ((ℕ × ℕ × ℕ) × (ℕ × ℕ)) × List ℕ × List ℕ × List ℕ × List ℕ) ×
      (List ℕ × List ℕ × List ℕ) × (List ℕ × ℕ × ℕ)) w).isSome &&
    (jobIds.isEmpty ||
      all2 (fun _ a b => decide (decodeNat a < decodeNat b)) [] jobIds
        (afterFrame jobIds ++ delimit top)) &&
    all2 (fun _ e jid => decide (decodeNat (firstFrame (afterFrame e)) = decodeNat jid)) []
      jobs jobIds &&
    all2 (fun ctx dj je =>
      let rm0 := firstFrame ctx
      let rm1 := firstFrame (afterFrame ctx)
      let rm2 := firstFrame (afterFrame (afterFrame ctx))
      let rlinv := afterFrame (afterFrame (afterFrame ctx))
      let st := firstFrame je
      let s0 := firstFrame st
      let s1 := firstFrame (afterFrame st)
      let s2 := afterFrame (afterFrame st)
      let jid := firstFrame (afterFrame je)
      let lidx := afterFrame (afterFrame je)
      !decide (decodeNat s0 = decodeNat s1) &&
        !decide (decodeNat s0 = decodeNat s2) &&
        !decide (decodeNat s1 = decodeNat s2) &&
        decide (decodeNat (frameAt s0 rm0) = decodeNat jid) &&
        decide (decodeNat (frameAt s1 rm1) = decodeNat jid) &&
        decide (decodeNat (frameAt s2 rm2) = decodeNat jid) &&
        ((decide (decodeNat s0 < decodeNat dj) &&
            decide (decodeNat s1 < decodeNat dj) &&
            decide (decodeNat s2 < decodeNat dj)) ||
          (frameLt lidx rlinv && decide (decodeNat (frameAt lidx rlinv) = decodeNat jid))))
      (delimit m0 ++ (delimit m1 ++ (delimit m2 ++ linv))) d jobs &&
    (arcIds.isEmpty ||
      all2 (fun _ a b => decide (decodeNat a < decodeNat b)) [] arcIds
        (afterFrame arcIds ++ delimit top)) &&
    all2 (fun ctx arc aid =>
      decide (decodeNat (frameAt (firstFrame arc) (firstFrame ctx)) = decodeNat aid) &&
        decide (decodeNat (frameAt (afterFrame arc) (afterFrame ctx)) = decodeNat aid))
      (delimit c1 ++ c2) chains arcIds &&
    allF (fun ctx arc =>
      let rd := firstFrame ctx
      let rjobs := afterFrame ctx
      let u := firstFrame arc
      let v := afterFrame arc
      let us := firstFrame (frameAt u rjobs)
      let vs := firstFrame (frameAt v rjobs)
      let u0 := firstFrame us
      let u1 := firstFrame (afterFrame us)
      let u2 := afterFrame (afterFrame us)
      let v0 := firstFrame vs
      let v1 := firstFrame (afterFrame vs)
      let v2 := afterFrame (afterFrame vs)
      frameLt u rd && frameLt v rd && frameLt u rjobs && frameLt v rjobs &&
        decide (decodeNat u0 < decodeNat v0) &&
        decide (decodeNat u0 < decodeNat v1) &&
        decide (decodeNat u0 < decodeNat v2) &&
        decide (decodeNat u1 < decodeNat v0) &&
        decide (decodeNat u1 < decodeNat v1) &&
        decide (decodeNat u1 < decodeNat v2) &&
        decide (decodeNat u2 < decodeNat v0) &&
        decide (decodeNat u2 < decodeNat v1) &&
        decide (decodeNat u2 < decodeNat v2))
      (delimit d ++ jobs) chains &&
    frameCountEq L linv &&
    !decide (decodeNat K < decodeNat L)

/-! ### The raw verifier matches the decoded check -/

private theorem decodeNat_frameAt {xs : List Bool} {as : List ℕ}
    (h : bitDecode (α := List ℕ) xs = some as) (j : List Bool) :
    decodeNat (frameAt j xs) = as.getD (decodeNat j) 0 := by
  rw [Cslib.Complexity.PolynomialEncoding.decode_list_nat] at h
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp h
  simp only [frameAt, hb]
  by_cases hk : decodeNat j < bs.length
  · rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ (by simp [hk]), List.getElem_map]
  · rw [List.getD_eq_default _ _ (Nat.not_lt.mp hk),
      List.getD_eq_default _ _ (by simp only [List.length_map]; exact Nat.not_lt.mp hk)]
    rfl

private theorem all_zip_map_nat (bs cs : List (List Bool)) :
    ((bs.zip cs).all fun p => decide (decodeNat p.1 < decodeNat p.2)) =
      (((bs.map decodeNat).zip (cs.map decodeNat)).all fun p => decide (p.1 < p.2)) := by
  induction bs generalizing cs with
  | nil => rfl
  | cons b bs ih =>
    cases cs with
    | nil => rfl
    | cons c cs => simp [ih]

private theorem strictIncRaw_eq {xs : List Bool} {as : List ℕ}
    (h : bitDecode (α := List ℕ) xs = some as) (top : List Bool) :
    (xs.isEmpty ||
      all2 (fun _ a b => decide (decodeNat a < decodeNat b)) [] xs (afterFrame xs ++ delimit top)) =
      strictInc (decodeNat top) as := by
  rw [Cslib.Complexity.PolynomialEncoding.decode_list_nat] at h
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp h
  have ex := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb
  cases bs with
  | nil =>
    simp [strictInc, ex]
  | cons b bs' =>
    have hne : (delimit b ++ (bs'.map delimit).flatten).isEmpty = false := by
      cases b <;> simp [delimit]
    have happ : (bs'.map delimit).flatten ++ delimit top =
        ((bs' ++ [top]).map delimit).flatten := by
      simp
    simp only [strictInc, ex, List.map_cons, List.flatten_cons, hne, Bool.false_or,
      afterFrame_delimit, happ, List.isEmpty_cons, List.tail_cons]
    have hfrm := all2_frames (fun _ x y => decide (decodeNat x < decodeNat y)) [] (b :: bs')
      (bs' ++ [top])
    simp only [List.map_cons, List.flatten_cons] at hfrm
    rw [hfrm]
    simp only [List.length_cons, List.length_append, List.length_nil, zero_add, decide_true,
      Bool.true_and, all_zip_map_nat, List.map_append, List.map_cons, List.map_nil]

private theorem verify_of_decode {x w : List Bool} {i : F3UnitChainsLateJobsInstance}
    {cert : Cert} (hx : bitDecode x = some i) (hw : bitDecode w = some cert) :
    o3UnitChainsLateJobsVerify (x, w) = check i cert := by
  obtain ⟨d, chains, K⟩ := i
  obtain ⟨⟨jobs, jobIds, m0, m1, m2⟩, ⟨arcIds, c1, c2⟩, ⟨linv, L, top⟩⟩ := cert
  obtain ⟨hd, hx1⟩ := decode_pair_fields hx
  obtain ⟨hch, hK⟩ := decode_pair_fields hx1
  obtain ⟨hg1, hw1⟩ := decode_pair_fields hw
  obtain ⟨hg2, hg3⟩ := decode_pair_fields hw1
  obtain ⟨hjobs, hg1a⟩ := decode_pair_fields hg1
  obtain ⟨hjids, hg1b⟩ := decode_pair_fields hg1a
  obtain ⟨hm0, hg1c⟩ := decode_pair_fields hg1b
  obtain ⟨hm1, hm2⟩ := decode_pair_fields hg1c
  obtain ⟨haids, hg2a⟩ := decode_pair_fields hg2
  obtain ⟨hc1, hc2⟩ := decode_pair_fields hg2a
  obtain ⟨hlinv, hg3a⟩ := decode_pair_fields hg3
  obtain ⟨hL, htop⟩ := decode_pair_fields hg3a
  have eK : decodeNat (afterFrame (afterFrame x)) = K := Option.some.inj hK
  have eL : decodeNat (firstFrame (afterFrame (afterFrame (afterFrame w)))) = L :=
    Option.some.inj hL
  have etop : decodeNat (afterFrame (afterFrame (afterFrame (afterFrame w)))) = top :=
    Option.some.inj htop
  have hJobEq : ∀ (dj je : List Bool) (d0 : ℕ) (j0 : JobCert),
      bitDecode dj = some d0 → bitDecode je = some j0 →
      (fun ctx dj je =>
        let rm0 := firstFrame ctx
        let rm1 := firstFrame (afterFrame ctx)
        let rm2 := firstFrame (afterFrame (afterFrame ctx))
        let rlinv := afterFrame (afterFrame (afterFrame ctx))
        let st := firstFrame je
        let s0 := firstFrame st
        let s1 := firstFrame (afterFrame st)
        let s2 := afterFrame (afterFrame st)
        let jid := firstFrame (afterFrame je)
        let lidx := afterFrame (afterFrame je)
        !decide (decodeNat s0 = decodeNat s1) &&
          !decide (decodeNat s0 = decodeNat s2) &&
          !decide (decodeNat s1 = decodeNat s2) &&
          decide (decodeNat (frameAt s0 rm0) = decodeNat jid) &&
          decide (decodeNat (frameAt s1 rm1) = decodeNat jid) &&
          decide (decodeNat (frameAt s2 rm2) = decodeNat jid) &&
          ((decide (decodeNat s0 < decodeNat dj) &&
              decide (decodeNat s1 < decodeNat dj) &&
              decide (decodeNat s2 < decodeNat dj)) ||
            (frameLt lidx rlinv && decide (decodeNat (frameAt lidx rlinv) = decodeNat jid))))
        (delimit (firstFrame (afterFrame (afterFrame (firstFrame w)))) ++
          (delimit (firstFrame (afterFrame (afterFrame (afterFrame (firstFrame w))))) ++
            (delimit (afterFrame (afterFrame (afterFrame (afterFrame (firstFrame w))))) ++
              firstFrame (afterFrame (afterFrame w))))) dj je =
      jobOk m0 m1 m2 linv d0 j0 := by
    intro dj je d0 j0 hd0 hj0
    obtain ⟨⟨s0, s1, s2⟩, ⟨jid, lidx⟩⟩ := j0
    obtain ⟨hst, hjl⟩ := decode_pair_fields hj0
    obtain ⟨hs0, hs12⟩ := decode_pair_fields hst
    obtain ⟨hs1, hs2⟩ := decode_pair_fields hs12
    obtain ⟨hjid, hlidx⟩ := decode_pair_fields hjl
    have ed : decodeNat dj = d0 := Option.some.inj hd0
    have es0 : decodeNat (firstFrame (firstFrame je)) = s0 := Option.some.inj hs0
    have es1 : decodeNat (firstFrame (afterFrame (firstFrame je))) = s1 := Option.some.inj hs1
    have es2 : decodeNat (afterFrame (afterFrame (firstFrame je))) = s2 := Option.some.inj hs2
    have ejid : decodeNat (firstFrame (afterFrame je)) = jid := Option.some.inj hjid
    have elidx : decodeNat (afterFrame (afterFrame je)) = lidx := Option.some.inj hlidx
    simp only [firstFrame_delimit, afterFrame_delimit, jobOk,
      decodeNat_frameAt hm0, decodeNat_frameAt hm1, decodeNat_frameAt hm2, decodeNat_frameAt hlinv,
      frameLt_decode hlinv, ed, es0, es1, es2, ejid, elidx]
  have hArcEq : ∀ (arc aid : List Bool) (a : ℕ × ℕ) (k : ℕ),
      bitDecode arc = some a → bitDecode aid = some k →
      (decide (decodeNat (frameAt (firstFrame arc)
          (firstFrame (delimit (firstFrame (afterFrame (firstFrame (afterFrame w)))) ++
            afterFrame (afterFrame (firstFrame (afterFrame w)))))) = decodeNat aid) &&
        decide (decodeNat (frameAt (afterFrame arc)
          (afterFrame (delimit (firstFrame (afterFrame (firstFrame (afterFrame w)))) ++
            afterFrame (afterFrame (firstFrame (afterFrame w)))))) = decodeNat aid)) =
      arcInvOk c1 c2 a k := by
    intro arc aid a k ha hk
    obtain ⟨hu, hv⟩ := decode_pair_fields ha
    have eu : decodeNat (firstFrame arc) = a.1 := Option.some.inj hu
    have ev : decodeNat (afterFrame arc) = a.2 := Option.some.inj hv
    have ek : decodeNat aid = k := Option.some.inj hk
    simp only [firstFrame_delimit, afterFrame_delimit, arcInvOk,
      decodeNat_frameAt hc1, decodeNat_frameAt hc2, eu, ev, ek]
  have hChainEq : ∀ (arc : List Bool) (a : ℕ × ℕ), bitDecode arc = some a →
      (fun ctx arc =>
        let rd := firstFrame ctx
        let rjobs := afterFrame ctx
        let u := firstFrame arc
        let v := afterFrame arc
        let us := firstFrame (frameAt u rjobs)
        let vs := firstFrame (frameAt v rjobs)
        let u0 := firstFrame us
        let u1 := firstFrame (afterFrame us)
        let u2 := afterFrame (afterFrame us)
        let v0 := firstFrame vs
        let v1 := firstFrame (afterFrame vs)
        let v2 := afterFrame (afterFrame vs)
        frameLt u rd && frameLt v rd && frameLt u rjobs && frameLt v rjobs &&
          decide (decodeNat u0 < decodeNat v0) &&
          decide (decodeNat u0 < decodeNat v1) &&
          decide (decodeNat u0 < decodeNat v2) &&
          decide (decodeNat u1 < decodeNat v0) &&
          decide (decodeNat u1 < decodeNat v1) &&
          decide (decodeNat u1 < decodeNat v2) &&
          decide (decodeNat u2 < decodeNat v0) &&
          decide (decodeNat u2 < decodeNat v1) &&
          decide (decodeNat u2 < decodeNat v2))
        (delimit (firstFrame x) ++ firstFrame (firstFrame w)) arc =
      chainOk d jobs a := by
    intro arc a ha
    obtain ⟨hu, hv⟩ := decode_pair_fields ha
    have eu : decodeNat (firstFrame arc) = a.1 := Option.some.inj hu
    have ev : decodeNat (afterFrame arc) = a.2 := Option.some.inj hv
    simp only [firstFrame_delimit, afterFrame_delimit, chainOk,
      frameLt_decode hd, frameLt_decode hjobs, eu, ev]
    by_cases hlt : a.1 < d.length ∧ a.2 < d.length ∧ a.1 < jobs.length ∧ a.2 < jobs.length
    · obtain ⟨_, _, hju, hjv⟩ := hlt
      have hfu := frameAt_decode hjobs (by rw [eu]; exact hju)
      have hfv := frameAt_decode hjobs (by rw [ev]; exact hjv)
      simp only [eu] at hfu
      simp only [ev] at hfv
      obtain ⟨hus, -⟩ := decode_pair_fields hfu
      obtain ⟨hu0, hu12⟩ := decode_pair_fields hus
      obtain ⟨hu1, hu2⟩ := decode_pair_fields hu12
      obtain ⟨hvs, -⟩ := decode_pair_fields hfv
      obtain ⟨hv0, hv12⟩ := decode_pair_fields hvs
      obtain ⟨hv1, hv2⟩ := decode_pair_fields hv12
      have eu0 : decodeNat (firstFrame (firstFrame (frameAt (firstFrame arc)
          (firstFrame (firstFrame w))))) = jobs[a.1].1.1 := Option.some.inj hu0
      have eu1 : decodeNat (firstFrame (afterFrame (firstFrame (frameAt (firstFrame arc)
          (firstFrame (firstFrame w)))))) = jobs[a.1].1.2.1 := Option.some.inj hu1
      have eu2 : decodeNat (afterFrame (afterFrame (firstFrame (frameAt (firstFrame arc)
          (firstFrame (firstFrame w)))))) = jobs[a.1].1.2.2 := Option.some.inj hu2
      have ev0 : decodeNat (firstFrame (firstFrame (frameAt (afterFrame arc)
          (firstFrame (firstFrame w))))) = jobs[a.2].1.1 := Option.some.inj hv0
      have ev1 : decodeNat (firstFrame (afterFrame (firstFrame (frameAt (afterFrame arc)
          (firstFrame (firstFrame w)))))) = jobs[a.2].1.2.1 := Option.some.inj hv1
      have ev2 : decodeNat (afterFrame (afterFrame (firstFrame (frameAt (afterFrame arc)
          (firstFrame (firstFrame w)))))) = jobs[a.2].1.2.2 := Option.some.inj hv2
      rw [List.getD_eq_getElem _ _ hju, List.getD_eq_getElem _ _ hjv,
        eu0, eu1, eu2, ev0, ev1, ev2]
    · have hfalse : (decide (a.1 < d.length) && decide (a.2 < d.length) &&
          decide (a.1 < jobs.length) && decide (a.2 < jobs.length)) = false := by
        by_cases h1 : a.1 < d.length
        · by_cases h2 : a.2 < d.length
          · by_cases h3 : a.1 < jobs.length
            · have h4 : ¬ a.2 < jobs.length := fun h4 => hlt ⟨h1, h2, h3, h4⟩
              simp [h1, h2, h3, h4]
            · simp [h1, h2, h3]
          · simp [h1, h2]
        · simp [h1]
      rw [hfalse]
      simp only [Bool.false_and]
  simp only [o3UnitChainsLateJobsVerify, check, hx, hw, Option.isSome_some, Bool.true_and]
  rw [strictIncRaw_eq hjids, etop,
    all2_decode hjobs hjids (fun e jid je k he hk => by
      obtain ⟨-, hjl⟩ := decode_pair_fields he
      obtain ⟨hjid', -⟩ := decode_pair_fields hjl
      rw [Option.some.inj hjid', Option.some.inj hk]),
    all2_decode hd hjobs hJobEq,
    strictIncRaw_eq haids, etop,
    all2_decode hch haids hArcEq,
    allF_decode hch hChainEq,
    frameCountEq_decode hlinv, eL, eK]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := F3UnitChainsLateJobsInstance) x = none) (w : List Bool) :
    o3UnitChainsLateJobsVerify (x, w) = false := by
  simp [o3UnitChainsLateJobsVerify, hx]

private theorem verify_of_decode_none_right {w : List Bool}
    (hw : bitDecode (α := Cert) w = none) (x : List Bool) :
    o3UnitChainsLateJobsVerify (x, w) = false := by
  simp [o3UnitChainsLateJobsVerify, hw]

/-! ### Polynomial-time verification -/

private theorem polyStrictInc {T Xs : List Bool → List Bool} (hT : IsPolyTime T)
    (hXs : IsPolyTime Xs) :
    IsPolyTime fun s => (Xs s).isEmpty ||
      all2 (fun _ a b => decide (decodeNat a < decodeNat b)) [] (Xs s)
        (afterFrame (Xs s) ++ delimit (T s)) := by
  have hlt : IsPolyTime fun s => decide (decodeNat (firstFrame (afterFrame s)) <
      decodeNat (afterFrame (afterFrame s))) :=
    polyNatLt (polyAfterFrame.comp polyFirstFrame) (polyAfterFrame.comp polyAfterFrame)
  exact combine Bool.or (hXs.comp polyIsEmpty)
    (polyAll2 (P := fun _ a b => decide (decodeNat a < decodeNat b)) hlt (polyConst []) hXs
      (polyAppend (hXs.comp polyAfterFrame) (hT.comp polyDelimit)))

private theorem polyVerify : IsPolyTime o3UnitChainsLateJobsVerify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable F3UnitChainsLateJobsInstance :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat
        polyDecodable_nat)) polyDecodable_nat)
  have hjob : PolyDecodable JobCert :=
    polyDecodable_prod
      (polyDecodable_prod polyDecodable_nat
        (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hln : PolyDecodable (List ℕ) := polyDecodable_list polyDecodable_nat
  have hcert : PolyDecodable Cert :=
    polyDecodable_prod
      (polyDecodable_prod (polyDecodable_list hjob)
        (polyDecodable_prod hln (polyDecodable_prod hln (polyDecodable_prod hln hln))))
      (polyDecodable_prod (polyDecodable_prod hln (polyDecodable_prod hln hln))
        (polyDecodable_prod hln (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hMatchP : IsPolyTime fun s =>
      decide (decodeNat (firstFrame (afterFrame (firstFrame (afterFrame s)))) =
        decodeNat (afterFrame (afterFrame s))) :=
    polyNatEq (((hA.comp hF).comp hA).comp hF) (hA.comp hA)
  let jobP : List Bool → List Bool → List Bool → Bool := fun ctx dj je =>
    let rm0 := firstFrame ctx
    let rm1 := firstFrame (afterFrame ctx)
    let rm2 := firstFrame (afterFrame (afterFrame ctx))
    let rlinv := afterFrame (afterFrame (afterFrame ctx))
    let st := firstFrame je
    let s0 := firstFrame st
    let s1 := firstFrame (afterFrame st)
    let s2 := afterFrame (afterFrame st)
    let jid := firstFrame (afterFrame je)
    let lidx := afterFrame (afterFrame je)
    !decide (decodeNat s0 = decodeNat s1) &&
      !decide (decodeNat s0 = decodeNat s2) &&
      !decide (decodeNat s1 = decodeNat s2) &&
      decide (decodeNat (frameAt s0 rm0) = decodeNat jid) &&
      decide (decodeNat (frameAt s1 rm1) = decodeNat jid) &&
      decide (decodeNat (frameAt s2 rm2) = decodeNat jid) &&
      ((decide (decodeNat s0 < decodeNat dj) &&
          decide (decodeNat s1 < decodeNat dj) &&
          decide (decodeNat s2 < decodeNat dj)) ||
        (frameLt lidx rlinv && decide (decodeNat (frameAt lidx rlinv) = decodeNat jid)))
  have hJobP : IsPolyTime fun s =>
      jobP (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
    have hm0 := hF.comp hF
    have hm1 := (hF.comp hA).comp hF
    have hm2 := ((hF.comp hA).comp hA).comp hF
    have hlinv := ((hF.comp hA).comp hA).comp hA
    have hdj := hA.comp hF
    have hje := hA.comp hA
    have hst := hje.comp hF
    have hs0 := hst.comp hF
    have hs1 := (hst.comp hA).comp hF
    have hs2 := (hst.comp hA).comp hA
    have hjid := (hje.comp hA).comp hF
    have hlidx := (hje.comp hA).comp hA
    exact combine Bool.and
      (combine Bool.and
        (combine Bool.and
          (combine Bool.and
            (combine Bool.and
              (combine Bool.and (polyNotB (polyNatEq hs0 hs1)) (polyNotB (polyNatEq hs0 hs2)))
              (polyNotB (polyNatEq hs1 hs2)))
            (polyNatEq (polyFrameAt hs0 hm0) hjid))
          (polyNatEq (polyFrameAt hs1 hm1) hjid))
        (polyNatEq (polyFrameAt hs2 hm2) hjid))
      (combine Bool.or
        (combine Bool.and (combine Bool.and (polyNatLt hs0 hdj) (polyNatLt hs1 hdj))
          (polyNatLt hs2 hdj))
        (combine Bool.and (polyFrameLt hlidx hlinv) (polyNatEq (polyFrameAt hlidx hlinv) hjid)))
  let arcP : List Bool → List Bool → List Bool → Bool := fun ctx arc aid =>
    decide (decodeNat (frameAt (firstFrame arc) (firstFrame ctx)) = decodeNat aid) &&
      decide (decodeNat (frameAt (afterFrame arc) (afterFrame ctx)) = decodeNat aid)
  have hArcP : IsPolyTime fun s =>
      arcP (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    combine Bool.and
      (polyNatEq (polyFrameAt ((hA.comp hF).comp hF) (hF.comp hF)) (hA.comp hA))
      (polyNatEq (polyFrameAt ((hA.comp hF).comp hA) (hF.comp hA)) (hA.comp hA))
  let chainP : List Bool → List Bool → Bool := fun ctx arc =>
    let rd := firstFrame ctx
    let rjobs := afterFrame ctx
    let u := firstFrame arc
    let v := afterFrame arc
    let us := firstFrame (frameAt u rjobs)
    let vs := firstFrame (frameAt v rjobs)
    let u0 := firstFrame us
    let u1 := firstFrame (afterFrame us)
    let u2 := afterFrame (afterFrame us)
    let v0 := firstFrame vs
    let v1 := firstFrame (afterFrame vs)
    let v2 := afterFrame (afterFrame vs)
    frameLt u rd && frameLt v rd && frameLt u rjobs && frameLt v rjobs &&
      decide (decodeNat u0 < decodeNat v0) &&
      decide (decodeNat u0 < decodeNat v1) &&
      decide (decodeNat u0 < decodeNat v2) &&
      decide (decodeNat u1 < decodeNat v0) &&
      decide (decodeNat u1 < decodeNat v1) &&
      decide (decodeNat u1 < decodeNat v2) &&
      decide (decodeNat u2 < decodeNat v0) &&
      decide (decodeNat u2 < decodeNat v1) &&
      decide (decodeNat u2 < decodeNat v2)
  have hChainP : IsPolyTime fun s => chainP (firstFrame s) (afterFrame s) := by
    have hd := hF.comp hF
    have hjobs := hF.comp hA
    have hu := hA.comp hF
    have hv := hA.comp hA
    have hus := (polyFrameAt hu hjobs).comp hF
    have hvs := (polyFrameAt hv hjobs).comp hF
    have hu0 := hus.comp hF
    have hu1 := (hus.comp hA).comp hF
    have hu2 := (hus.comp hA).comp hA
    have hv0 := hvs.comp hF
    have hv1 := (hvs.comp hA).comp hF
    have hv2 := (hvs.comp hA).comp hA
    exact combine Bool.and
      (combine Bool.and
        (combine Bool.and
          (combine Bool.and
            (combine Bool.and
              (combine Bool.and
                (combine Bool.and
                  (combine Bool.and
                    (combine Bool.and
                      (combine Bool.and
                        (combine Bool.and
                          (combine Bool.and (polyFrameLt hu hd) (polyFrameLt hv hd))
                          (polyFrameLt hu hjobs))
                        (polyFrameLt hv hjobs))
                      (polyNatLt hu0 hv0))
                    (polyNatLt hu0 hv1))
                  (polyNatLt hu0 hv2))
                (polyNatLt hu1 hv0))
              (polyNatLt hu1 hv1))
            (polyNatLt hu1 hv2))
          (polyNatLt hu2 hv0))
        (polyNatLt hu2 hv1))
      (polyNatLt hu2 hv2)
  have hd := hX.comp hF
  have hch := (hX.comp hA).comp hF
  have hK := (hX.comp hA).comp hA
  have hg1 := hW.comp hF
  have hjobs := hg1.comp hF
  have hjids := (hg1.comp hA).comp hF
  have hm0 := ((hg1.comp hA).comp hA).comp hF
  have hm1 := (((hg1.comp hA).comp hA).comp hA).comp hF
  have hm2 := (((hg1.comp hA).comp hA).comp hA).comp hA
  have hg2 := (hW.comp hA).comp hF
  have haids := hg2.comp hF
  have hc1 := (hg2.comp hA).comp hF
  have hc2 := (hg2.comp hA).comp hA
  have hg3 := (hW.comp hA).comp hA
  have hlinv := hg3.comp hF
  have hL := (hg3.comp hA).comp hF
  have htop := (hg3.comp hA).comp hA
  have h := combine Bool.and
    (combine Bool.and
      (combine Bool.and
        (combine Bool.and
          (combine Bool.and
            (combine Bool.and
              (combine Bool.and
                (combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW))
                  (polyStrictInc htop hjids))
                (polyAll2 (P := fun _ e jid =>
                  decide (decodeNat (firstFrame (afterFrame e)) = decodeNat jid))
                  hMatchP (polyConst []) hjobs hjids))
              (polyAll2 hJobP (polyPack hm0 (polyPack hm1 (polyPack hm2 hlinv))) hd hjobs))
            (polyStrictInc htop haids))
          (polyAll2 hArcP (polyPack hc1 hc2) hch haids))
        (polyAllF hChainP (polyPack hd hjobs) hch))
      (polyFrameCountEq hL hlinv))
    (polyNotB (polyNatLt hK hL))
  refine polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, o3UnitChainsLateJobsVerify]
  rfl

/-! ### Polynomial certificate size bound -/

private theorem length_bitEncode_prod {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) :
    (bitEncode (a, b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length := by
  change (delimit (bitEncode a) ++ bitEncode b).length = _
  rw [List.length_append, length_delimit]

private theorem length_bitEncode_list_le {α : Type} [BitstringEncoding α]
    (as : List α) (B : ℕ) (h : ∀ a ∈ as, (bitEncode a).length ≤ B) :
    (bitEncode as).length ≤ as.length * (2 * B + 1) := by
  induction as with
  | nil => change 0 ≤ _; exact Nat.zero_le _
  | cons a as ih =>
    have ha := h a (by simp)
    have ht := ih fun b hb => h b (by simp [hb])
    change (delimit (bitEncode a) ++ bitEncode as).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul]
    omega

private theorem length_certOf_le {x : List Bool} {i : F3UnitChainsLateJobsInstance}
    (hx : bitDecode x = some i)
    {σ : Fin 3 → Fin i.1.length → ℕ} (hbound : ∀ k j, σ k j < 3 * i.1.length) :
    (bitEncode (certOf i.1 i.2.1 σ)).length ≤ 1500 * (x.length + 1) ^ 2 := by
  obtain ⟨d, chains, K⟩ := i
  dsimp only at σ hbound ⊢
  have hn : d.length ≤ x.length :=
    Cslib.Complexity.PolynomialEncoding.decoded_fst_list_length_le hx
  have hm : chains.length ≤ x.length :=
    Cslib.Complexity.PolynomialEncoding.decoded_middle_list_length_le hx
  set X := x.length
  set M := 3 * X + 1
  have hlate_len : (lateJobsOf d σ).length ≤ 3 * X := by
    have := List.length_filter_le (l := List.range d.length) (p := fun j =>
      if hj : j < d.length then
        !(decide (σ 0 ⟨j, hj⟩ < d[j]) && decide (σ 1 ⟨j, hj⟩ < d[j]) && decide (σ 2 ⟨j, hj⟩ < d[j]))
      else false)
    rw [List.length_range] at this
    change (List.filter _ (List.range d.length)).length ≤ 3 * X
    omega
  have hlate_mem : ∀ a ∈ lateJobsOf d σ, a < M := by
    intro a ha
    have := List.mem_range.mp (List.mem_filter.mp ha).1
    omega
  have hjobs_len :
      (bitEncode ((List.finRange d.length).map fun j =>
        ((σ 0 j, σ 1 j, σ 2 j), (j.1, (lateJobsOf d σ).idxOf j.1)))).length ≤
      X * (2 * (39 * X + 6) + 1) := by
    refine (length_bitEncode_list_le _ (39 * X + 6) fun je hje => ?_).trans
      (Nat.mul_le_mul_right _ (by simp [hn]))
    rw [List.mem_map] at hje
    obtain ⟨j, -, rfl⟩ := hje
    have hsz : ∀ a : ℕ, a ≤ 3 * X → a.size ≤ 3 * X := fun a ha =>
      (Nat.size_le.mpr Nat.lt_two_pow_self).trans ha
    have hs0 := hsz (σ 0 j) (by have := hbound 0 j; omega)
    have hs1 := hsz (σ 1 j) (by have := hbound 1 j; omega)
    have hs2 := hsz (σ 2 j) (by have := hbound 2 j; omega)
    have hj1 := hsz j.1 (by omega)
    have hlidx := hsz ((lateJobsOf d σ).idxOf j.1) ((List.idxOf_le_length).trans hlate_len)
    simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    omega
  have hjobIds_len : (bitEncode (List.range d.length)).length ≤ M * (2 * M + 1) :=
    Cslib.Complexity.PolynomialEncoding.bounded_nat_list_encode_length_le _ M (by simp; omega)
      (fun a ha => by have := List.mem_range.mp ha; omega)
  have hmInv_len : ∀ k : Fin 3, (bitEncode (mInvOf d.length σ k)).length ≤ M * (2 * M + 1) := by
    intro k
    refine Cslib.Complexity.PolynomialEncoding.bounded_nat_list_encode_length_le _ M
      (by simp [mInvOf]; omega) fun a ha => ?_
    rw [mInvOf, List.mem_map] at ha
    obtain ⟨t, -, rfl⟩ := ha
    cases h : (List.finRange d.length).find? fun j => decide (σ k j = t) with
    | none => simp [M]
    | some j => simp only [Option.map_some, Option.getD_some]; omega
  have harcIds_len : (bitEncode (List.range chains.length)).length ≤ M * (2 * M + 1) :=
    Cslib.Complexity.PolynomialEncoding.bounded_nat_list_encode_length_le _ M (by simp; omega)
      (fun a ha => by have := List.mem_range.mp ha; omega)
  have hcInv1_len :
      (bitEncode ((List.range d.length).map fun u => (chains.map Prod.fst).idxOf u)).length ≤
      M * (2 * M + 1) :=
    Cslib.Complexity.PolynomialEncoding.bounded_nat_list_encode_length_le _ M (by simp; omega)
      fun a ha => by
        rw [List.mem_map] at ha
        obtain ⟨u, -, rfl⟩ := ha
        have := List.idxOf_le_length (l := chains.map Prod.fst) (a := u)
        simp only [List.length_map] at this
        omega
  have hcInv2_len :
      (bitEncode ((List.range d.length).map fun v => (chains.map Prod.snd).idxOf v)).length ≤
      M * (2 * M + 1) :=
    Cslib.Complexity.PolynomialEncoding.bounded_nat_list_encode_length_le _ M (by simp; omega)
      fun a ha => by
        rw [List.mem_map] at ha
        obtain ⟨v, -, rfl⟩ := ha
        have := List.idxOf_le_length (l := chains.map Prod.snd) (a := v)
        simp only [List.length_map] at this
        omega
  have hlateInv_len : (bitEncode (lateJobsOf d σ)).length ≤ M * (2 * M + 1) :=
    Cslib.Complexity.PolynomialEncoding.bounded_nat_list_encode_length_le _ M
      (by omega) hlate_mem
  have hL_len : (bitEncode (lateJobsOf d σ).length).length ≤ M := by
    rw [BinaryNatEncoding.length_bitEncode]
    exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)
  have htop_len : (bitEncode d.length).length ≤ M := by
    rw [BinaryNatEncoding.length_bitEncode]
    exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)
  dsimp only [certOf]
  simp only [length_bitEncode_prod]
  have hm0 := hmInv_len 0
  have hm1 := hmInv_len 1
  have hm2 := hmInv_len 2
  dsimp only [M] at *
  nlinarith

/-- **OPEN SHOP `O3|p_ij=1;chains|ΣU_i` belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem o3UnitChainsLateJobs_mem_NP :
    o3UnitChainsLateJobsDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 1500 * (Polynomial.X + 1) ^ 2, o3UnitChainsLateJobsVerify, polyVerify,
    fun x => ?_⟩
  cases hx : bitDecode (α := F3UnitChainsLateJobsInstance) x with
  | none =>
    simp [o3UnitChainsLateJobsDec, hx, verify_of_decode_none_left hx]
  | some i =>
    simp only [o3UnitChainsLateJobsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hfeas⟩
      obtain ⟨σ, hS, hbound, hcard⟩ := exists_bounded_schedule i hfeas
      refine ⟨bitEncode (certOf i.1 i.2.1 σ), ?_, ?_⟩
      · simpa using length_certOf_le hx hbound
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        exact check_complete hw hS hbound hcard
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Cert) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some cert =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.O3UnitChainsLateJobs
