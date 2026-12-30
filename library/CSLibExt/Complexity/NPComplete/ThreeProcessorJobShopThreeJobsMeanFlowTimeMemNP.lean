/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ThreeProcessorJobShopThreeJobsMeanFlowTimeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.DefEqTransformations
import Mathlib.Tactic.IntervalCases

/-!
# THREE-PROCESSOR JOB-SHOP MEAN FLOW TIME with three jobs belongs to NP

THREE-PROCESSOR JOB-SHOP MEAN FLOW TIME with three jobs (`J3|n=3|ΣC_i`, the decision problem
`ThreeProcessorJobShopThreeJobsMeanFlowTime.threeProcessorJobShopThreeJobsMeanFlowTimeDec`)
belongs to `Cslib.Complexity.NP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeProcessorJobShopThreeJobsMeanFlowTime

open BitstringEncoding
open JobShopScheduling (JobShopSchedulingInstance Task taskLength taskProcessor)
open TwoProcessorJobShopMeanFlowTime (TwoProcessorJobShopMeanFlowTimeFeasible)
open ThreeProcessorJobShopThreeJobs (RestrictedWellFormed)
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### Certificates on decoded data -/

-- A slot: the start of a task and a copy `(l, p)` of the task, its length and its processor.
private abbrev Slot := ℕ × (ℕ × ℕ)

-- A certificate: for each of the three jobs, a line `(C, slots)` of its completion time and one
-- slot per task, in order.
private abbrev Cert := (ℕ × List Slot) × (ℕ × List Slot) × (ℕ × List Slot)

-- The line of job `j` (`0`, `1` or `2`) of a certificate.
private def lineAt (c : Cert) (j : ℕ) : ℕ × List Slot := [c.1, c.2.1, c.2.2].getD j (0, [])

-- `R` relates each slot of `l` to the slot `d` places after it.
private def AtGap (R : Slot → Slot → Prop) (d : ℕ) (l : List Slot) : Prop :=
  ∀ k (hk : k + d < l.length), R l[k] l[k + d]

-- Consecutive tasks of a job: the first ends by the start of the second, which runs elsewhere.
private abbrev Next (s s' : Slot) : Prop :=
  s.1 + s.2.1 ≤ s'.1 ∧ s.2.2 ≠ s'.2.2

-- Two tasks of a job on the same processor start at different times.
private abbrev Spread (s s' : Slot) : Prop :=
  s.1 = s'.1 → s.2.2 ≠ s'.2.2

-- Tasks of two different jobs run on different processors, or start at different times with the
-- one starting first ending by the start of the other.
private abbrev NoClash (s s' : Slot) : Prop :=
  s.2.2 ≠ s'.2.2 ∨
    (s.1 ≠ s'.1 ∧ (s.1 < s'.1 → s.1 + s.2.1 ≤ s'.1) ∧ (s'.1 < s.1 → s'.1 + s'.2.1 ≤ s.1))

-- The line of a job: its slots copy the tasks, which run on processors `1` to `3` and end by the
-- completion time; some task ends at it; and the slots one, two and three places apart satisfy
-- `Next`, `Spread` and `Spread`.
private def LineOk (job : List (ℕ × ℕ)) (line : ℕ × List Slot) : Prop :=
  (line.2.map Prod.snd = job ∧ ∀ s ∈ line.2, 1 ≤ s.2.2 ∧ s.2.2 ≤ 3 ∧ s.1 + s.2.1 ≤ line.1) ∧
    (∃ s ∈ line.2, s.1 + s.2.1 = line.1) ∧ AtGap Next 1 line.2 ∧ AtGap Spread 2 line.2 ∧
    AtGap Spread 3 line.2

-- Every slot of the line `a` against every slot of the line `b`.
private abbrev Apart (a b : ℕ × List Slot) : Prop :=
  ∀ s ∈ a.2, ∀ s' ∈ b.2, NoClash s s'

-- The certificate `c` for the instance `i = (m, jobs, K)`.
private abbrev Certifies (i : JobShopSchedulingInstance) (c : Cert) : Prop :=
  i.1 = 3 ∧ 0 < i.2.2 ∧ i.2.1.length = 3 ∧ LineOk (i.2.1.getD 0 []) c.1 ∧
    LineOk (i.2.1.getD 1 []) c.2.1 ∧ LineOk (i.2.1.getD 2 []) c.2.2 ∧ Apart c.1 c.2.1 ∧
    Apart c.1 c.2.2 ∧ Apart c.2.1 c.2.2 ∧ c.1.1 + c.2.1.1 + c.2.2.1 ≤ i.2.2

-- Along a line whose consecutive slots satisfy `Next`, a task ends by the start of every later
-- task.
private theorem finish_le_start {l : List Slot} (h : AtGap Next 1 l) {a b : ℕ} (hab : a < b)
    (hb : b < l.length) : l[a].1 + l[a].2.1 ≤ l[b].1 := by
  induction b with
  | zero => omega
  | succ b ih =>
    have hstep : l[b].1 + l[b].2.1 ≤ l[b + 1].1 := (h b hb).1
    rcases Nat.lt_succ_iff_lt_or_eq.mp hab with hlt | rfl
    · exact (ih hlt (by omega)).trans ((Nat.le_add_right _ _).trans hstep)
    · exact hstep

private theorem start_le_start {l : List Slot} (h : AtGap Next 1 l) {a b : ℕ} (hab : a ≤ b)
    (hb : b < l.length) : l[a].1 ≤ l[b].1 := by
  rcases hab.lt_or_eq with hlt | rfl
  · exact (Nat.le_add_right _ _).trans (finish_le_start h hlt hb)
  · exact le_rfl

-- On three processors, two tasks of a valid line on the same processor start at different times:
-- otherwise every slot between them starts at that time, and four consecutive ones, or two that
-- are one, two or three places apart, break `Next` or `Spread`.
private theorem start_ne_of_proc_eq {l : List Slot} (hp : ∀ s ∈ l, 1 ≤ s.2.2 ∧ s.2.2 ≤ 3)
    (h₁ : AtGap Next 1 l) (h₂ : AtGap Spread 2 l) (h₃ : AtGap Spread 3 l) {a b : ℕ}
    (hab : a < b) (hb : b < l.length) (hpr : l[a].2.2 = l[b].2.2) : l[a].1 ≠ l[b].1 := by
  intro hst
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
  have hmid (k : ℕ) (hk₁ : a ≤ k) (hk₂ : k ≤ a + d) : l[k].1 = l[a].1 := by
    have := start_le_start h₁ hk₂ hb
    have := start_le_start h₁ hk₁ (by omega)
    omega
  rcases (show d = 1 ∨ d = 2 ∨ d = 3 ∨ 4 ≤ d by omega) with rfl | rfl | rfl | hd
  · exact (h₁ a hb).2 hpr
  · exact h₂ a hb hst hpr
  · exact h₃ a hb hst hpr
  · have e₁ : l[a].2.2 ≠ l[a + 1].2.2 := (h₁ a (by omega)).2
    have e₂ : l[a + 1].2.2 ≠ l[a + 2].2.2 := (h₁ (a + 1) (by omega)).2
    have e₃ : l[a + 2].2.2 ≠ l[a + 3].2.2 := (h₁ (a + 2) (by omega)).2
    have f₁ : l[a].2.2 ≠ l[a + 2].2.2 :=
      h₂ a (by omega) (hmid (a + 2) (by omega) (by omega)).symm
    have f₂ : l[a + 1].2.2 ≠ l[a + 3].2.2 := h₂ (a + 1) (by omega) (by
      rw [hmid (a + 1) (by omega) (by omega), hmid (a + 3) (by omega) (by omega)])
    have f₃ : l[a].2.2 ≠ l[a + 3].2.2 :=
      h₃ a (by omega) (hmid (a + 3) (by omega) (by omega)).symm
    have p₀ := hp l[a] (List.getElem_mem _)
    have p₁ := hp l[a + 1] (List.getElem_mem _)
    have p₂ := hp l[a + 2] (List.getElem_mem _)
    have p₃ := hp l[a + 3] (List.getElem_mem _)
    omega

-- A certificate yields a schedule: the starts of the slots.
private theorem feasible_of_certifies {i : JobShopSchedulingInstance} {c : Cert}
    (h : Certifies i c) : RestrictedWellFormed i ∧ TwoProcessorJobShopMeanFlowTimeFeasible i := by
  obtain ⟨m, jobs, K⟩ := i
  obtain ⟨hm, hK, h3, h0, h1, h2, a01, a02, a12, hsum⟩ := h
  simp only at hm hK h3 h0 h1 h2 hsum
  subst hm
  have hL (j : Fin jobs.length) : LineOk (jobs.get j) (lineAt c j) := by
    obtain ⟨j, hj⟩ := j
    have hget : jobs.get ⟨j, hj⟩ = jobs.getD j [] := by simp [List.getD_eq_getElem?_getD, hj]
    have hj3 : j < 3 := h3 ▸ hj
    rw [hget]
    interval_cases j
    · exact h0
    · exact h1
    · exact h2
  have hA (j j' : Fin jobs.length) (hjj : j.1 < j'.1) : Apart (lineAt c j) (lineAt c j') := by
    have hj' : j'.1 < 3 := h3 ▸ j'.2
    generalize j.1 = a at hjj ⊢
    generalize j'.1 = b at hjj hj' ⊢
    interval_cases b <;> interval_cases a
    · exact a01
    · exact a02
    · exact a12
  have htasks (j : Fin jobs.length) : (lineAt c j).2.map Prod.snd = jobs.get j := (hL j).1.1
  have hlenj (j : Fin jobs.length) : (lineAt c j).2.length = (jobs.get j).length := by
    rw [← htasks j, List.length_map]
  -- the slot of a task, its start and its copy of the task
  let slot (t : Task (3, jobs, K)) : Slot := (lineAt c t.1).2[t.2.1]'((hlenj t.1).symm ▸ t.2.2)
  have hcopy (t : Task (3, jobs, K)) : (jobs.get t.1).get t.2 = (slot t).2 := by
    rw [List.get_eq_getElem, List.getElem_of_eq (htasks t.1).symm, List.getElem_map]
  have hlen (t : Task (3, jobs, K)) : taskLength (3, jobs, K) t = (slot t).2.1 := by
    rw [taskLength, ← hcopy]
  have hproc (t : Task (3, jobs, K)) : taskProcessor (3, jobs, K) t = (slot t).2.2 := by
    rw [taskProcessor, ← hcopy]
  have hpline (j : Fin jobs.length) : ∀ s ∈ (lineAt c j).2, 1 ≤ s.2.2 ∧ s.2.2 ≤ 3 :=
    fun s hs => ⟨((hL j).1.2 s hs).1, ((hL j).1.2 s hs).2.1⟩
  refine ⟨⟨⟨by norm_num, fun job hjob => ?_, fun job hjob => ?_, fun job hjob => ?_, hK⟩, rfl, h3⟩,
    fun t => (slot t).1, ?_, ?_, ?_, fun j => (lineAt c j).1, ?_, ?_⟩
  · obtain ⟨j, rfl⟩ := List.get_of_mem hjob
    obtain ⟨s, hs, -⟩ := (hL j).2.1
    rw [← htasks j]
    exact List.ne_nil_of_mem (List.mem_map_of_mem hs)
  · obtain ⟨j, rfl⟩ := List.get_of_mem hjob
    intro t ht
    rw [← htasks j] at ht
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    exact hpline j s hs
  · obtain ⟨j, rfl⟩ := List.get_of_mem hjob
    rw [← htasks j, List.isChain_map, List.isChain_iff_getElem]
    exact fun k hk => ((hL j).2.2.1 k hk).2
  · rintro ⟨j, k⟩ ⟨j', k'⟩ hp hs
    rw [hproc, hproc] at hp
    by_cases hjj : j = j'
    · subst hjj
      suffices hk : k.1 = k'.1 from congrArg (Sigma.mk j) (Fin.ext hk)
      by_contra hne
      have hP := hpline j
      have hl := (hL j).2.2
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · exact start_ne_of_proc_eq hP hl.1 hl.2.1 hl.2.2 hlt _ hp hs
      · exact start_ne_of_proc_eq hP hl.1 hl.2.1 hl.2.2 hlt _ hp.symm hs.symm
    · exfalso
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hjj) with hlt | hlt
      · rcases hA j j' hlt _ (List.getElem_mem _) _ (List.getElem_mem _) with h | h
        · exact h hp
        · exact h.1 hs
      · rcases hA j' j hlt _ (List.getElem_mem _) _ (List.getElem_mem _) with h | h
        · exact h hp.symm
        · exact h.1 hs.symm
  · rintro ⟨j, k⟩ ⟨j', k'⟩ hp hs
    rw [hproc, hproc] at hp
    rw [hlen]
    by_cases hjj : j = j'
    · subst hjj
      rcases lt_trichotomy k'.1 k.1 with hlt | heq | hgt
      · exact finish_le_start (hL j).2.2.1 hlt _
      · obtain rfl : k' = k := Fin.ext heq
        exact absurd hs (lt_irrefl _)
      · exact absurd hs (not_lt.mpr (start_le_start (hL j).2.2.1 hgt.le _))
    · rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hjj) with hlt | hlt
      · rcases hA j j' hlt _ (List.getElem_mem _) _ (List.getElem_mem _) with h | h
        · exact absurd hp h
        · exact h.2.2 hs
      · rcases hA j' j hlt _ (List.getElem_mem _) _ (List.getElem_mem _) with h | h
        · exact absurd hp.symm h
        · exact h.2.1 hs
  · rintro j k ⟨k', hk'⟩ hk
    simp only at hk
    subst hk
    rw [hlen]
    exact ((hL j).2.2.1 k.1 _).1
  · intro j k hk
    beta_reduce
    rw [hlen]
    obtain ⟨-, ⟨s, hs, hsC⟩, hnext, -, -⟩ := hL j
    obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hs
    refine le_antisymm ?_ ((hL j).1.2 _ (List.getElem_mem _)).2.2
    rw [← hsC]
    have hk' : k.1 + 1 = (jobs.get j).length := hk
    rcases (show a ≤ k.1 by rw [hlenj] at ha; omega).lt_or_eq with hlt | heq
    · exact (finish_le_start hnext hlt _).trans (Nat.le_add_right _ _)
    · simp only [heq]
      exact le_rfl
  · rw [← (finCongr h3).symm.sum_comp, Fin.sum_univ_three]
    exact hsum

-- The line of job `j` given by a schedule `σ` with completion times `C`.
private def lineOf {jobs : List (List (ℕ × ℕ))} {K : ℕ} (σ : Task (3, jobs, K) → ℕ)
    (C : Fin jobs.length → ℕ) (j : Fin jobs.length) : ℕ × List Slot :=
  (C j, List.ofFn fun k => (σ ⟨j, k⟩, (jobs.get j).get k))

-- The certificate of a schedule `σ` with completion times `C` on three jobs.
private def certOf {jobs : List (List (ℕ × ℕ))} {K : ℕ} (σ : Task (3, jobs, K) → ℕ)
    (C : Fin jobs.length → ℕ) (h : jobs.length = 3) : Cert :=
  (lineOf σ C ⟨0, by omega⟩, lineOf σ C ⟨1, by omega⟩, lineOf σ C ⟨2, by omega⟩)

-- In a schedule whose jobs run their tasks in order, every task ends by its job's completion time.
private theorem finish_le_completion {jobs : List (List (ℕ × ℕ))} {K : ℕ}
    {σ : Task (3, jobs, K) → ℕ} {C : Fin jobs.length → ℕ}
    (hch : ∀ j (k k' : Fin (jobs.get j).length), k'.1 = k.1 + 1 →
      σ ⟨j, k⟩ + taskLength (3, jobs, K) ⟨j, k⟩ ≤ σ ⟨j, k'⟩)
    (hC : ∀ j (k : Fin (jobs.get j).length), k.1 + 1 = (jobs.get j).length →
      C j = σ ⟨j, k⟩ + taskLength (3, jobs, K) ⟨j, k⟩)
    (j : Fin jobs.length) (k : Fin (jobs.get j).length) :
    σ ⟨j, k⟩ + taskLength (3, jobs, K) ⟨j, k⟩ ≤ C j := by
  have hmono (d : ℕ) (hd : k.1 + d < (jobs.get j).length) :
      σ ⟨j, k⟩ + taskLength (3, jobs, K) ⟨j, k⟩ ≤
        σ ⟨j, ⟨k.1 + d, hd⟩⟩ + taskLength (3, jobs, K) ⟨j, ⟨k.1 + d, hd⟩⟩ := by
    induction d with
    | zero => exact le_rfl
    | succ d ih =>
      exact (ih (by omega)).trans ((hch j ⟨k.1 + d, by omega⟩ ⟨k.1 + (d + 1), hd⟩ rfl).trans
        (Nat.le_add_right _ _))
  have hk := k.2
  have e : (⟨k.1 + ((jobs.get j).length - 1 - k.1), by omega⟩ : Fin (jobs.get j).length) =
      ⟨(jobs.get j).length - 1, by omega⟩ := Fin.ext (by simp only; omega)
  have := hmono ((jobs.get j).length - 1 - k.1) (by omega)
  rw [e] at this
  rw [hC j ⟨(jobs.get j).length - 1, by omega⟩
    (show (jobs.get j).length - 1 + 1 = (jobs.get j).length by omega)]
  exact this

-- A schedule yields valid lines.
private theorem lineOf_ok {jobs : List (List (ℕ × ℕ))} {K : ℕ}
    (hw : RestrictedWellFormed (3, jobs, K)) {σ : Task (3, jobs, K) → ℕ}
    (hinj : ∀ t t', taskProcessor (3, jobs, K) t = taskProcessor (3, jobs, K) t' → σ t = σ t' →
      t = t')
    (hch : ∀ j (k k' : Fin (jobs.get j).length), k'.1 = k.1 + 1 →
      σ ⟨j, k⟩ + taskLength (3, jobs, K) ⟨j, k⟩ ≤ σ ⟨j, k'⟩)
    {C : Fin jobs.length → ℕ}
    (hC : ∀ j (k : Fin (jobs.get j).length), k.1 + 1 = (jobs.get j).length →
      C j = σ ⟨j, k⟩ + taskLength (3, jobs, K) ⟨j, k⟩)
    (j : Fin jobs.length) : LineOk (jobs.get j) (lineOf σ C j) := by
  have hne : jobs.get j ≠ [] := hw.1.2.1 _ (List.get_mem _ _)
  have hpos : 0 < (jobs.get j).length := List.length_pos_iff.mpr hne
  have hspread (d : ℕ) (hd : 0 < d) : AtGap Spread d (lineOf σ C j).2 := by
    intro k hk hs hp
    have hk' : k + d < (jobs.get j).length := by simpa [lineOf] using hk
    simp only [lineOf, List.getElem_ofFn] at hs hp
    have := congrArg (fun t : Task (3, jobs, K) => t.2.1)
      (hinj ⟨j, ⟨k, show k < (jobs.get j).length by omega⟩⟩ ⟨j, ⟨k + d, hk'⟩⟩ hp hs)
    simp only at this
    omega
  refine ⟨⟨?_, ?_⟩, ?_, ?_, hspread 2 (by norm_num), hspread 3 (by norm_num)⟩
  · simp only [lineOf, List.map_ofFn, Function.comp_def]
    exact List.ofFn_get _
  · intro s hs
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hs
    have hb := hw.1.2.2.1 _ (List.get_mem jobs j) _ (List.get_mem _ k)
    exact ⟨hb.1, hb.2, finish_le_completion hch hC j k⟩
  · have hl : (jobs.get j).length - 1 < (jobs.get j).length := by omega
    refine ⟨(σ ⟨j, ⟨(jobs.get j).length - 1, hl⟩⟩,
      (jobs.get j).get ⟨(jobs.get j).length - 1, hl⟩), List.mem_ofFn.mpr ⟨_, rfl⟩, ?_⟩
    exact (hC j ⟨(jobs.get j).length - 1, hl⟩
      (show (jobs.get j).length - 1 + 1 = (jobs.get j).length by omega)).symm
  · intro k hk
    simp only [lineOf, List.length_ofFn] at hk
    simp only [lineOf, List.getElem_ofFn]
    refine ⟨hch j ⟨k, by omega⟩ ⟨k + 1, hk⟩ rfl, ?_⟩
    have hchain := hw.1.2.2.2.1 _ (List.get_mem jobs j)
    rw [List.isChain_iff_getElem] at hchain
    exact hchain k hk

-- A schedule yields a certificate: the lines of the three jobs.
private theorem certifies_of_feasible {jobs : List (List (ℕ × ℕ))} {K : ℕ}
    (hw : RestrictedWellFormed (3, jobs, K)) {σ : Task (3, jobs, K) → ℕ}
    (hinj : ∀ t t', taskProcessor (3, jobs, K) t = taskProcessor (3, jobs, K) t' → σ t = σ t' →
      t = t')
    (hsep : ∀ t t', taskProcessor (3, jobs, K) t = taskProcessor (3, jobs, K) t' → σ t' < σ t →
      σ t' + taskLength (3, jobs, K) t' ≤ σ t)
    (hch : ∀ j (k k' : Fin (jobs.get j).length), k'.1 = k.1 + 1 →
      σ ⟨j, k⟩ + taskLength (3, jobs, K) ⟨j, k⟩ ≤ σ ⟨j, k'⟩)
    {C : Fin jobs.length → ℕ}
    (hC : ∀ j (k : Fin (jobs.get j).length), k.1 + 1 = (jobs.get j).length →
      C j = σ ⟨j, k⟩ + taskLength (3, jobs, K) ⟨j, k⟩)
    (hsum : ∑ j, C j ≤ K) :
    Certifies (3, jobs, K) (certOf σ C hw.2.2) := by
  have h3 : jobs.length = 3 := hw.2.2
  unfold certOf
  have hok := lineOf_ok hw hinj hch hC
  have hget (j : ℕ) (hj : j < jobs.length) : jobs.getD j [] = jobs.get ⟨j, hj⟩ := by
    simp [List.getD_eq_getElem?_getD, hj]
  have hapart (j j' : Fin jobs.length) (hjj : j ≠ j') : Apart (lineOf σ C j) (lineOf σ C j') := by
    intro s hs s' hs'
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hs
    obtain ⟨k', rfl⟩ := List.mem_ofFn.mp hs'
    by_cases hp : ((jobs.get j).get k).2 = ((jobs.get j').get k').2
    · refine Or.inr ⟨fun hs => ?_, fun hlt => hsep ⟨j', k'⟩ ⟨j, k⟩ hp.symm hlt,
        fun hlt => hsep ⟨j, k⟩ ⟨j', k'⟩ hp hlt⟩
      exact hjj (Sigma.mk.inj_iff.mp (hinj ⟨j, k⟩ ⟨j', k'⟩ hp hs)).1
    · exact Or.inl hp
  refine ⟨rfl, hw.1.2.2.2.2, h3, ?_, ?_, ?_, hapart _ _ ?_, hapart _ _ ?_, hapart _ _ ?_, ?_⟩
  · rw [hget 0 (by omega)]; exact hok _
  · rw [hget 1 (by omega)]; exact hok _
  · rw [hget 2 (by omega)]; exact hok _
  · simp
  · simp
  · simp
  · rw [← (finCongr h3).symm.sum_comp, Fin.sum_univ_three] at hsum
    exact hsum

/-! ### Checking decoded certificates -/

-- Zipping with the suffix skips just the slots without a partner at distance `d`.
private theorem atGap_iff (R : Slot → Slot → Prop) (d : ℕ) (l : List Slot) :
    AtGap R d l ↔ ∀ p ∈ l.zip (l.drop d), R p.1 p.2 := by
  simp only [AtGap, List.forall_mem_iff_getElem, List.getElem_zip, List.getElem_drop,
    Nat.add_comm d]
  exact forall_congr' fun k =>
    ⟨fun h hk => h (by simp at hk; omega), fun h hk => h (by simp; omega)⟩

private instance instDecidableAtGap (R : Slot → Slot → Prop) [DecidableRel R] (d : ℕ)
    (l : List Slot) : Decidable (AtGap R d l) :=
  decidable_of_iff _ (atGap_iff R d l).symm

private instance instDecidableLineOk (job : List (ℕ × ℕ)) (line : ℕ × List Slot) :
    Decidable (LineOk job line) := by
  unfold LineOk
  infer_instance

private def check (z : JobShopSchedulingInstance × Cert) : Bool := decide (Certifies z.1 z.2)

attribute [local fun_prop] PolyRaw.le PolyRaw.zip

private theorem polyCheck : PolyRaw check := by
  unfold check
  simp only [Certifies, Bool.decide_and]
  simp only [LineOk, Apart, Bool.decide_and]
  simp only [atGap_iff, List.decide_forall_mem, List.decide_exists_mem]
  simp only [Spread, NoClash, imp_iff_not_or, ne_eq, Bool.decide_and, Bool.decide_or, decide_not]
  fun_prop

/-! ### Size of the certificate constructed from a schedule -/

open PolyRaw in
private theorem length_certificate_le {jobs : List (List (ℕ × ℕ))} {K : ℕ}
    (h3 : jobs.length = 3) {σ : Task (3, jobs, K) → ℕ} {C : Fin jobs.length → ℕ}
    (hend : ∀ j k, σ ⟨j, k⟩ + taskLength (3, jobs, K) ⟨j, k⟩ ≤ C j) (hsum : ∑ j, C j ≤ K) :
    (bitEncode (certOf σ C h3)).length ≤
      let n := (bitEncode ((3, jobs, K) : JobShopSchedulingInstance)).length
      5 * (2 * n + 1 + n * (6 * n + 3)) + 2 := by
  let i : JobShopSchedulingInstance := (3, jobs, K)
  let n := (bitEncode i).length
  have hK : (bitEncode K).length ≤ n := (length_encode_snd_le i.2).trans (length_encode_snd_le i)
  have hJ : (bitEncode jobs).length ≤ n := (length_encode_fst_le i.2).trans (length_encode_snd_le i)
  have hline (j : Fin jobs.length) :
      (bitEncode (lineOf σ C j)).length ≤ 2 * n + 1 + n * (6 * n + 3) := by
    have hC : C j ≤ K :=
      (Finset.single_le_sum (fun a _ => Nat.zero_le (C a)) (Finset.mem_univ j)).trans hsum
    have hj := (length_encode_mem_le (List.get_mem jobs j)).trans hJ
    have hl : (lineOf σ C j).2.length ≤ n := by
      simpa only [lineOf, List.length_ofFn] using (length_le_encode_list _).trans hj
    rw [length_encode_prod]
    refine Nat.add_le_add (Nat.add_le_add_right
      (Nat.mul_le_mul_left 2 ((length_encode_nat_mono hC).trans hK)) 1) ?_
    refine (length_encode_list_le _ (3 * n + 1) ?_).trans (Nat.mul_le_mul hl (by omega))
    intro s hs
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hs
    have hstart : σ ⟨j, k⟩ ≤ K := (Nat.le_add_right _ _).trans ((hend j k).trans hC)
    have hs := (length_encode_nat_mono hstart).trans hK
    have ht := (length_encode_mem_le (List.get_mem (jobs.get j) k)).trans hj
    rw [length_encode_prod]
    simp only
    omega
  have h₀ := hline ⟨0, by omega⟩
  have h₁ := hline ⟨1, by omega⟩
  have h₂ := hline ⟨2, by omega⟩
  simp only [certOf, length_encode_prod, n, i] at h₀ h₁ h₂ ⊢
  omega

/-- **THREE-PROCESSOR JOB-SHOP MEAN FLOW TIME with three jobs (`J3|n=3|ΣC_i`) belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem threeProcessorJobShopThreeJobsMeanFlowTime_mem_NP :
    threeProcessorJobShopThreeJobsMeanFlowTimeDec ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_nat
  have hd := polyDecodable_nat
  have ht := polyCanonical_prod hc hc
  have ht' := polyDecodable_prod hd hd
  have hl := polyCanonical_prod hc (polyCanonical_list (polyCanonical_prod hc ht))
  have hl' := polyDecodable_prod hd (polyDecodable_list (polyDecodable_prod hd ht'))
  refine mem_NP_of_polyRaw
    (P := fun i => RestrictedWellFormed i ∧ TwoProcessorJobShopMeanFlowTimeFeasible i)
    (polyCanonical_prod hc (polyCanonical_prod (polyCanonical_list (polyCanonical_list ht)) hc))
    (polyDecodable_prod hd (polyDecodable_prod (polyDecodable_list (polyDecodable_list ht')) hd))
    (polyCanonical_prod hl (polyCanonical_prod hl hl))
    (polyDecodable_prod hl' (polyDecodable_prod hl' hl')) ?_ polyCheck
    (fun _ c h => feasible_of_certifies (c := c) (of_decide_eq_true h))
    (5 * (2 * Polynomial.X + 1 + Polynomial.X * (6 * Polynomial.X + 3)) + 2) ?_
  · intro x
    cases hx : bitDecode (α := JobShopSchedulingInstance) x <;>
      simp [threeProcessorJobShopThreeJobsMeanFlowTimeDec, hx]
  · rintro ⟨m, jobs, K⟩ ⟨hw, σ, hinj, hsep, hch, C, hC, hsum⟩
    obtain rfl : m = 3 := hw.2.1
    refine ⟨certOf σ C hw.2.2, decide_eq_true (certifies_of_feasible hw hinj hsep hch hC hsum), ?_⟩
    simpa using length_certificate_le hw.2.2 (finish_le_completion hch hC) hsum

end MetaMathlibExt.Complexity.NPComplete.ThreeProcessorJobShopThreeJobsMeanFlowTime
