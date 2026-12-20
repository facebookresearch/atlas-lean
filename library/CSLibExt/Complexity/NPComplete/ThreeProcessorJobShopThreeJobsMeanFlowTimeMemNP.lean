/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ThreeProcessorJobShopThreeJobsMeanFlowTimeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Logics.Propositional.CookReckhowProperties
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn

/-!
# THREE-PROCESSOR JOB-SHOP MEAN FLOW TIME with three jobs belongs to NP

THREE-PROCESSOR JOB-SHOP MEAN FLOW TIME with three jobs (`J3|n=3|ΣC_i`, the decision problem
`ThreeProcessorJobShopThreeJobsMeanFlowTime.threeProcessorJobShopThreeJobsMeanFlowTimeDec`)
belongs to `Cslib.Complexity.NP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeProcessorJobShopThreeJobsMeanFlowTime

open BitstringEncoding Computability ComplexityTheory
open JobShopScheduling (JobShopSchedulingInstance Task taskLength taskProcessor)
open TwoProcessorJobShopMeanFlowTime (TwoProcessorJobShopMeanFlowTimeFeasible)
open ThreeProcessorJobShopThreeJobs (RestrictedWellFormed)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.FramedCNF
open ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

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
  List.Forall₂ (fun t s => s.2 = t ∧ 1 ≤ t.2 ∧ t.2 ≤ 3 ∧ s.1 + s.2.1 ≤ line.1) job line.2 ∧
    (∃ s ∈ line.2, s.1 + s.2.1 = line.1) ∧ AtGap Next 1 line.2 ∧ AtGap Spread 2 line.2 ∧
    AtGap Spread 3 line.2

-- Every slot of the line `a` against every slot of the line `b`.
private def Apart (a b : ℕ × List Slot) : Prop :=
  ∀ s ∈ a.2, ∀ s' ∈ b.2, NoClash s s'

-- The certificate `c` for the instance `i = (m, jobs, K)`.
private def Certifies (i : JobShopSchedulingInstance) (c : Cert) : Prop :=
  i.1 = 3 ∧ 0 < i.2.2 ∧ i.2.1.length = 3 ∧ LineOk (i.2.1.getD 0 []) c.1 ∧
    LineOk (i.2.1.getD 1 []) c.2.1 ∧ LineOk (i.2.1.getD 2 []) c.2.2 ∧ Apart c.1 c.2.1 ∧
    Apart c.1 c.2.2 ∧ Apart c.2.1 c.2.2 ∧ c.1.1 + c.2.1.1 + c.2.2.1 ≤ i.2.2

-- The slots of a valid line copy the tasks of its job.
private theorem LineOk.map_snd {job : List (ℕ × ℕ)} {line : ℕ × List Slot}
    (h : LineOk job line) : line.2.map Prod.snd = job := by
  have h' := List.forall₂_map_left_iff.mpr (List.Forall₂.imp (fun _ _ h => h.1) h.1).flip
  rwa [List.forall₂_eq_eq_eq] at h'

-- The slots of a valid line run on processors `1` to `3` and end by the completion time.
private theorem LineOk.slot {job : List (ℕ × ℕ)} {line : ℕ × List Slot} (h : LineOk job line) :
    ∀ s ∈ line.2, 1 ≤ s.2.2 ∧ s.2.2 ≤ 3 ∧ s.1 + s.2.1 ≤ line.1 := by
  intro s hs
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hs
  have hR := (List.forall₂_iff_get.mp h.1).2 k (h.1.length_eq ▸ hk) hk
  simp only [List.get_eq_getElem] at hR
  obtain ⟨he, h₁, h₂, h₃⟩ := hR
  exact ⟨by rw [he]; exact h₁, by rw [he]; exact h₂, h₃⟩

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
  have hlenj (j : Fin jobs.length) : (lineAt c j).2.length = (jobs.get j).length := by
    rw [← (hL j).map_snd, List.length_map]
  -- the slot of a task, its start and its copy of the task
  let slot (t : Task (3, jobs, K)) : Slot := (lineAt c t.1).2[t.2.1]'((hlenj t.1).symm ▸ t.2.2)
  have hcopy (t : Task (3, jobs, K)) : (jobs.get t.1).get t.2 = (slot t).2 := by
    rw [List.get_eq_getElem, List.getElem_of_eq (hL t.1).map_snd.symm, List.getElem_map]
  have hlen (t : Task (3, jobs, K)) : taskLength (3, jobs, K) t = (slot t).2.1 := by
    rw [taskLength, ← hcopy]
  have hproc (t : Task (3, jobs, K)) : taskProcessor (3, jobs, K) t = (slot t).2.2 := by
    rw [taskProcessor, ← hcopy]
  have hpline (j : Fin jobs.length) : ∀ s ∈ (lineAt c j).2, 1 ≤ s.2.2 ∧ s.2.2 ≤ 3 :=
    fun s hs => ⟨((hL j).slot s hs).1, ((hL j).slot s hs).2.1⟩
  refine ⟨⟨⟨by norm_num, fun job hjob => ?_, fun job hjob => ?_, fun job hjob => ?_, hK⟩, rfl, h3⟩,
    fun t => (slot t).1, ?_, ?_, ?_, fun j => (lineAt c j).1, ?_, ?_⟩
  · obtain ⟨j, rfl⟩ := List.get_of_mem hjob
    obtain ⟨s, hs, -⟩ := (hL j).2.1
    rw [← (hL j).map_snd]
    exact List.ne_nil_of_mem (List.mem_map_of_mem hs)
  · obtain ⟨j, rfl⟩ := List.get_of_mem hjob
    intro t ht
    rw [← (hL j).map_snd] at ht
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    exact hpline j s hs
  · obtain ⟨j, rfl⟩ := List.get_of_mem hjob
    rw [← (hL j).map_snd, List.isChain_map, List.isChain_iff_getElem]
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
    refine le_antisymm ?_ ((hL j).slot _ (List.getElem_mem _)).2.2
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
  refine ⟨List.forall₂_iff_get.mpr ⟨by simp [lineOf], fun k h₁ h₂ => ?_⟩, ?_, ?_,
    hspread 2 (by norm_num), hspread 3 (by norm_num)⟩
  · have hb := hw.1.2.2.1 _ (List.get_mem jobs j) _ (List.get_mem _ ⟨k, h₁⟩)
    have hfin := finish_le_completion hch hC j ⟨k, h₁⟩
    simp only [lineOf, List.get_ofFn]
    exact ⟨rfl, hb.1, hb.2, hfin⟩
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

/-! ### The check on raw bit strings -/

-- The verifier reads the raw bit strings with the loops of
-- `Cslib.Complexity.PolynomialEncoding.FrameLoop`.

-- The end `u + l` of the raw slot `s = δ(u) δ(l) p`, as a raw number.
private def endRaw (s : List Bool) : List Bool :=
  encodeNat (decodeNat (firstFrame s) + decodeNat (firstFrame (afterFrame s)))

-- The raw slot `s = δ(u) δ(l) p` of the raw task `t = δ(l') p'` of a job with raw completion time
-- `c`: it copies the task (`l = l'` and `p = p'`), the processor is `1`, `2` or `3`, and the task
-- ends by `c`.
private def slotRaw (c t s : List Bool) : Bool :=
  (decide (decodeNat (firstFrame (afterFrame s)) = decodeNat (firstFrame t)) &&
      decide (decodeNat (afterFrame (afterFrame s)) = decodeNat (afterFrame t))) &&
    (decide (decodeNat [] < decodeNat (afterFrame t)) &&
      decide (decodeNat (afterFrame t) < decodeNat (encodeNat 4))) &&
    !decide (decodeNat c < decodeNat (endRaw s))

-- The raw slot `s` ends at the raw completion time `c`.
private def endsAtRaw (c s : List Bool) : Bool :=
  decide (decodeNat (endRaw s) = decodeNat c)

-- `Next` (`near`) or `Spread` on raw slots.
private def stepRaw (near : Bool) (s s' : List Bool) : Bool :=
  if near then
    !decide (decodeNat (firstFrame s') < decodeNat (endRaw s)) &&
      !decide (decodeNat (afterFrame (afterFrame s)) = decodeNat (afterFrame (afterFrame s')))
  else
    !decide (decodeNat (firstFrame s) = decodeNat (firstFrame s')) ||
      !decide (decodeNat (afterFrame (afterFrame s)) = decodeNat (afterFrame (afterFrame s')))

-- `NoClash` on raw slots.
private def noClashRaw (s s' : List Bool) : Bool :=
  !decide (decodeNat (afterFrame (afterFrame s)) = decodeNat (afterFrame (afterFrame s'))) ||
    (!decide (decodeNat (firstFrame s) = decodeNat (firstFrame s')) &&
      (!decide (decodeNat (firstFrame s) < decodeNat (firstFrame s')) ||
        !decide (decodeNat (firstFrame s') < decodeNat (endRaw s))) &&
      (!decide (decodeNat (firstFrame s') < decodeNat (firstFrame s)) ||
        !decide (decodeNat (firstFrame s) < decodeNat (endRaw s'))))

-- The test `g` on each raw slot of `xs` and the slot `d` places after it. Both sides get `d`
-- empty frames appended, so that they have as many frames; a pair with an empty frame passes.
private def gapRaw (d : ℕ) (g : List Bool → List Bool → Bool) (xs : List Bool) : Bool :=
  all2 (fun _ u v => u.isEmpty || v.isEmpty || g u v) [] (xs ++ List.replicate d false)
    (afterFrame^[d] (xs ++ List.replicate d false) ++ List.replicate d false)

-- `LineOk` on the raw job `job` and the raw line `line = δ(c) slots`.
private def lineOkRaw (job line : List Bool) : Bool :=
  all2 slotRaw (firstFrame line) job (afterFrame line) &&
    anyF endsAtRaw (firstFrame line) (afterFrame line) &&
    gapRaw 1 (stepRaw true) (afterFrame line) && gapRaw 2 (stepRaw false) (afterFrame line) &&
    gapRaw 3 (stepRaw false) (afterFrame line)

-- `Apart` on the raw lines `a` and `b`.
private def crossRaw (a b : List Bool) : Bool :=
  allF (fun ys s => allF noClashRaw s ys) (afterFrame b) (afterFrame a)

-- The check on a raw instance `δ(m) δ(jobs) K` and a raw certificate `δ(line₀) δ(line₁) line₂`.
private def checkRaw (x w : List Bool) : Bool :=
  decide (decodeNat (firstFrame x) = decodeNat (encodeNat 3)) &&
    decide (decodeNat [] < decodeNat (afterFrame (afterFrame x))) &&
    frameCountEq (encodeNat 3) (firstFrame (afterFrame x)) &&
    lineOkRaw (frameAt (encodeNat 0) (firstFrame (afterFrame x))) (firstFrame w) &&
    lineOkRaw (frameAt (encodeNat 1) (firstFrame (afterFrame x))) (firstFrame (afterFrame w)) &&
    lineOkRaw (frameAt (encodeNat 2) (firstFrame (afterFrame x))) (afterFrame (afterFrame w)) &&
    crossRaw (firstFrame w) (firstFrame (afterFrame w)) &&
    crossRaw (firstFrame w) (afterFrame (afterFrame w)) &&
    crossRaw (firstFrame (afterFrame w)) (afterFrame (afterFrame w)) &&
    !decide (decodeNat (afterFrame (afterFrame x)) < decodeNat (encodeNat
      (decodeNat (encodeNat (decodeNat (firstFrame (firstFrame w)) +
        decodeNat (firstFrame (firstFrame (afterFrame w))))) +
        decodeNat (firstFrame (afterFrame (afterFrame w))))))

/-! ### The raw check reads the decoded instance and certificate -/

-- The fields of a raw slot that decodes to `(u, l, p)`.
private theorem slot_fields {s : List Bool} {u l p : ℕ}
    (h : bitDecode s = some ((u, l, p) : Slot)) :
    decodeNat (firstFrame s) = u ∧ decodeNat (firstFrame (afterFrame s)) = l ∧
      decodeNat (afterFrame (afterFrame s)) = p := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h
  obtain ⟨h₃, h₄⟩ := decode_pair_fields h₂
  exact ⟨Option.some.inj h₁, Option.some.inj h₃, Option.some.inj h₄⟩

-- On a raw list that decodes to the slots `l`, the gap check decides `AtGap R d l` when the test
-- `g` decides `R` on raw slots.
private theorem gapRaw_iff {g : List Bool → List Bool → Bool} {R : Slot → Slot → Prop}
    (hg : ∀ u v (a b : Slot), bitDecode u = some a → bitDecode v = some b →
      (g u v = true ↔ R a b))
    (d : ℕ) {xs : List Bool} {l : List Slot} (hx : bitDecode xs = some l) :
    gapRaw d g xs = true ↔ AtGap R d l := by
  have h' : (undelimitBlocks xs).bind (List.mapM bitDecode) = some l := hx
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h'
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  have hxs := blocks_decode_sound hb
  have hn : bs.length = l.length := hf.length_eq
  have hdec (k : ℕ) (hk : k < bs.length) : bitDecode bs[k] = some (l[k]'(hn ▸ hk)) :=
    (List.forall₂_iff_get.mp hf).2 k hk (hn ▸ hk)
  have hne (k : ℕ) (hk : k < bs.length) : bs[k].isEmpty = false := by
    have h := hdec k hk
    cases hbk : bs[k] with
    | nil =>
      rw [hbk, show bitDecode (α := Slot) ([] : List Bool) = none from rfl] at h
      cases h
    | cons _ _ => rfl
  have hrep (n : ℕ) :
      ((List.replicate n ([] : List Bool)).map delimit).flatten = List.replicate n false := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ, List.map_cons, List.flatten_cons, ih]; rfl
  have hshift (n : ℕ) (cs : List (List Bool)) :
      afterFrame^[n] (cs.map delimit).flatten = ((cs.drop n).map delimit).flatten := by
    induction n generalizing cs with
    | zero => rfl
    | succ n ih =>
      cases cs with
      | nil => simpa using Function.iterate_fixed afterFrame_nil (n + 1)
      | cons c cs =>
        rw [Function.iterate_succ_apply, List.map_cons, List.flatten_cons, afterFrame_delimit, ih]
        rfl
  have hpad : xs ++ List.replicate d false =
      ((bs ++ List.replicate d []).map delimit).flatten := by
    rw [List.map_append, List.flatten_append, hrep, ← hxs]
  have hsh : afterFrame^[d] (xs ++ List.replicate d false) ++ List.replicate d false =
      (((bs ++ List.replicate d []).drop d ++ List.replicate d []).map delimit).flatten := by
    rw [hpad, hshift, List.map_append, List.flatten_append, hrep]
  rw [gapRaw, hsh, hpad, all2_frames, Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true]
  -- the frame `k` of the padded list, and the frame `k` of the shifted one
  have hA (k : ℕ) (hk : k < bs.length) :
      (bs ++ List.replicate d [])[k]'(by simp; omega) = bs[k] := List.getElem_append_left hk
  have hB (k : ℕ) (hk : k + d < bs.length) :
      ((bs ++ List.replicate d []).drop d ++ List.replicate d [])[k]'(by simp; omega) =
        bs[k + d] := by
    rw [List.getElem_append_left (by simp; omega), List.getElem_drop,
      List.getElem_append_left (by omega)]
    simp only [Nat.add_comm d k]
  constructor
  · rintro ⟨-, hall⟩ k hk
    have hk' : k + d < bs.length := hn ▸ hk
    have hz : k < ((bs ++ List.replicate d []).zip
        ((bs ++ List.replicate d []).drop d ++ List.replicate d [])).length := by
      simp; omega
    have h₁ := hall _ (List.getElem_mem hz)
    rw [List.getElem_zip, hA k (by omega), hB k hk'] at h₁
    simp only [hne k (by omega), hne (k + d) hk', Bool.false_or] at h₁
    exact (hg _ _ _ _ (hdec k (by omega)) (hdec (k + d) hk')).mp h₁
  · intro hgap
    refine ⟨by simp, fun q hq => ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq
    simp only [List.length_zip, List.length_append, List.length_replicate, List.length_drop,
      lt_min_iff] at hk
    rw [List.getElem_zip]
    by_cases hkd : k + d < bs.length
    · rw [hA k (by omega), hB k hkd]
      simp only [hne k (by omega), hne (k + d) hkd, Bool.false_or]
      exact (hg _ _ _ _ (hdec k (by omega)) (hdec (k + d) hkd)).mpr (hgap k (hn ▸ hkd))
    · by_cases hkn : k < bs.length
      · have hBk : ((bs ++ List.replicate d []).drop d ++ List.replicate d [])[k]'(by simp; omega)
            = [] := by
          rw [List.getElem_append_left (by simp; omega), List.getElem_drop,
            List.getElem_append_right (by omega)]
          simp
        simp [hBk]
      · have hAk : (bs ++ List.replicate d [])[k]'(by simp; omega) = [] := by
          rw [List.getElem_append_right (by omega)]
          simp
        simp [hAk]

private theorem stepRaw_iff {u v : List Bool} {a b : Slot} (hu : bitDecode u = some a)
    (hv : bitDecode v = some b) :
    (stepRaw true u v = true ↔ Next a b) ∧ (stepRaw false u v = true ↔ Spread a b) := by
  obtain ⟨u₁, l₁, p₁⟩ := a
  obtain ⟨u₂, l₂, p₂⟩ := b
  obtain ⟨a₁, b₁, c₁⟩ := slot_fields hu
  obtain ⟨a₂, -, c₂⟩ := slot_fields hv
  simp only [stepRaw, endRaw, Next, Spread, a₁, b₁, c₁, a₂, c₂, decode_encodeNat, ite_true,
    Bool.false_eq_true, ite_false, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, imp_iff_not_or, ne_eq, and_self]

private theorem noClashRaw_iff {u v : List Bool} {a b : Slot} (hu : bitDecode u = some a)
    (hv : bitDecode v = some b) : noClashRaw u v = true ↔ NoClash a b := by
  obtain ⟨u₁, l₁, p₁⟩ := a
  obtain ⟨u₂, l₂, p₂⟩ := b
  obtain ⟨a₁, b₁, c₁⟩ := slot_fields hu
  obtain ⟨a₂, b₂, c₂⟩ := slot_fields hv
  simp only [noClashRaw, endRaw, NoClash, a₁, b₁, c₁, a₂, b₂, c₂, decode_encodeNat,
    Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
    imp_iff_not_or, ne_eq, and_assoc]

private theorem lineOkRaw_iff {job line : List Bool} {js : List (ℕ × ℕ)} {ln : ℕ × List Slot}
    (hj : bitDecode job = some js) (hl : bitDecode line = some ln) :
    lineOkRaw job line = true ↔ LineOk js ln := by
  obtain ⟨c, sl⟩ := ln
  obtain ⟨hc, hs⟩ := decode_pair_fields hl
  have ec : decodeNat (firstFrame line) = c := Option.some.inj hc
  have hslot := all2_decode (P := slotRaw) (c := firstFrame line) hj hs
    (Q := fun (t : ℕ × ℕ) (s : Slot) => decide (s.2 = t ∧ 1 ≤ t.2 ∧ t.2 ≤ 3 ∧ s.1 + s.2.1 ≤ c))
    fun u v t s hu hv => by
      obtain ⟨l', p'⟩ := t
      obtain ⟨u'', l'', p''⟩ := s
      obtain ⟨h₁, h₂⟩ := decode_pair_fields hu
      obtain ⟨e₁, e₂, e₃⟩ := slot_fields hv
      rw [Bool.eq_iff_iff]
      simp only [slotRaw, endRaw, ec, e₁, e₂, e₃, Option.some.inj h₁, Option.some.inj h₂,
        decode_encodeNat, show decodeNat ([] : List Bool) = 0 from rfl, Bool.and_eq_true,
        Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, not_lt, Prod.mk.injEq]
      omega
  have hat := anyF_decode (P := endsAtRaw) (Q := fun s : Slot => decide (s.1 + s.2.1 = c))
    (c := firstFrame line) hs fun u s hu => by
      obtain ⟨u', l', p'⟩ := s
      obtain ⟨e₁, e₂, -⟩ := slot_fields hu
      simp only [endsAtRaw, endRaw, ec, e₁, e₂, decode_encodeNat]
  rw [lineOkRaw]
  simp only [Bool.and_eq_true, hslot, hat,
    gapRaw_iff (fun _ _ _ _ hu hv => (stepRaw_iff hu hv).1) 1 hs,
    gapRaw_iff (fun _ _ _ _ hu hv => (stepRaw_iff hu hv).2) 2 hs,
    gapRaw_iff (fun _ _ _ _ hu hv => (stepRaw_iff hu hv).2) 3 hs, LineOk, List.forall₂_iff_zip,
    List.all_eq_true, List.any_eq_true, decide_eq_true_eq, Prod.forall, and_assoc]

private theorem crossRaw_iff {a b : List Bool} {la lb : ℕ × List Slot}
    (ha : bitDecode a = some la) (hb : bitDecode b = some lb) :
    crossRaw a b = true ↔ Apart la lb := by
  have ha' := (decode_pair_fields ha).2
  have hb' := (decode_pair_fields hb).2
  have hin (u : List Bool) (s : Slot) (hu : bitDecode u = some s) :
      allF noClashRaw u (afterFrame b) = lb.2.all fun s' => decide (NoClash s s') :=
    allF_decode hb' fun v s' hv => by
      rw [Bool.eq_iff_iff, decide_eq_true_iff]
      exact noClashRaw_iff hu hv
  rw [crossRaw, allF_decode (Q := fun s : Slot => lb.2.all fun s' => decide (NoClash s s')) ha'
    hin]
  simp only [Apart, List.all_eq_true, decide_eq_true_eq]

private theorem checkRaw_iff {x w : List Bool} {i : JobShopSchedulingInstance} {c : Cert}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    checkRaw x w = true ↔ Certifies i c := by
  obtain ⟨m, jobs, K⟩ := i
  obtain ⟨l₀, l₁, l₂⟩ := c
  obtain ⟨hm, hr⟩ := decode_pair_fields hx
  obtain ⟨hJ, hK⟩ := decode_pair_fields hr
  obtain ⟨h₀, h₁₂⟩ := decode_pair_fields hw
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h₁₂
  have em : decodeNat (firstFrame x) = m := Option.some.inj hm
  have eK : decodeNat (afterFrame (afterFrame x)) = K := Option.some.inj hK
  have ec₀ : decodeNat (firstFrame (firstFrame w)) = l₀.1 :=
    Option.some.inj (decode_pair_fields h₀).1
  have ec₁ : decodeNat (firstFrame (firstFrame (afterFrame w))) = l₁.1 :=
    Option.some.inj (decode_pair_fields h₁).1
  have ec₂ : decodeNat (firstFrame (afterFrame (afterFrame w))) = l₂.1 :=
    Option.some.inj (decode_pair_fields h₂).1
  rw [checkRaw, frameCountEq_decode hJ]
  simp only [Bool.and_eq_true, decide_eq_true_eq, em, eK, ec₀, ec₁, ec₂, decode_encodeNat,
    crossRaw_iff h₀ h₁, crossRaw_iff h₀ h₂, crossRaw_iff h₁ h₂, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, show decodeNat ([] : List Bool) = 0 from rfl]
  by_cases h3 : jobs.length = 3
  · have hjob (k : ℕ) (hk : k < 3) : bitDecode (frameAt (encodeNat k) (firstFrame (afterFrame x)))
        = some (jobs.getD k []) := by
      rw [frameAt_decode hJ (by rw [decode_encodeNat]; omega)]
      simp [decode_encodeNat, List.getD_eq_getElem?_getD, h3 ▸ hk]
    rw [lineOkRaw_iff (hjob 0 (by norm_num)) h₀, lineOkRaw_iff (hjob 1 (by norm_num)) h₁,
      lineOkRaw_iff (hjob 2 (by norm_num)) h₂]
    simp only [Certifies, h3, and_assoc, true_and]
  · simp [Certifies, h3]

/-! ### The raw check is polynomial-time -/

private theorem polyEnd {s : List Bool → List Bool} (hs : IsPolyTime s) :
    IsPolyTime fun q => endRaw (s q) :=
  polyEncodeAdd (hs.comp polyFirstFrame) ((hs.comp polyAfterFrame).comp polyFirstFrame)

-- `afterFrame` applied `n` times is polynomial-time.
private theorem polyAfterIter : ∀ n : ℕ, IsPolyTime (afterFrame^[n])
  | 0 => Cslib.Complexity.isPolyTime_id
  | n + 1 => by simpa only [Function.iterate_succ] using polyAfterFrame.comp (polyAfterIter n)

private theorem polyGap (d : ℕ) {g : List Bool → List Bool → Bool}
    (hg : IsPolyTime fun q => g (firstFrame q) (afterFrame q)) {xs : List Bool → List Bool}
    (hxs : IsPolyTime xs) : IsPolyTime fun q => gapRaw d g (xs q) := by
  have hpad := StreamScan.polyAppend hxs (polyConst (List.replicate d false))
  have hu := polyAfterFrame.comp polyFirstFrame
  have hv := polyAfterFrame.comp polyAfterFrame
  exact polyAll2 (combine Bool.or (combine Bool.or (hu.comp polyIsEmpty) (hv.comp polyIsEmpty))
      (polyAfterFrame.comp hg)) (polyConst []) hpad
    (StreamScan.polyAppend (hpad.comp (polyAfterIter d)) (polyConst (List.replicate d false)))

private theorem polySlot : IsPolyTime fun q =>
    slotRaw (firstFrame q) (firstFrame (afterFrame q)) (afterFrame (afterFrame q)) := by
  -- the task `t`, its processor `p` and the slot `s` in the context `δ(c) δ(t) s`
  have ht := polyAfterFrame.comp polyFirstFrame
  have hp := ht.comp polyAfterFrame
  have hs := polyAfterFrame.comp polyAfterFrame
  have hcopy := combine Bool.and
    (polyNatEq ((hs.comp polyAfterFrame).comp polyFirstFrame) (ht.comp polyFirstFrame))
    (polyNatEq ((hs.comp polyAfterFrame).comp polyAfterFrame) hp)
  have hrange := combine Bool.and (polyNatLt (polyConst []) hp)
    (polyNatLt hp (polyConst (encodeNat 4)))
  exact combine Bool.and (combine Bool.and hcopy hrange)
    (polyNotB (polyNatLt polyFirstFrame (polyEnd hs)))

private theorem polyEndsAt : IsPolyTime fun q => endsAtRaw (firstFrame q) (afterFrame q) :=
  polyNatEq (polyEnd polyAfterFrame) polyFirstFrame

private theorem polyStep (near : Bool) :
    IsPolyTime fun q => stepRaw near (firstFrame q) (afterFrame q) := by
  have hne := polyNotB (polyNatEq ((polyFirstFrame.comp polyAfterFrame).comp polyAfterFrame)
    ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame))
  cases near
  · exact combine Bool.or (polyNotB (polyNatEq (polyFirstFrame.comp polyFirstFrame)
      (polyAfterFrame.comp polyFirstFrame))) hne
  · exact combine Bool.and (polyNotB (polyNatLt (polyAfterFrame.comp polyFirstFrame)
      (polyEnd polyFirstFrame))) hne

private theorem polyNoClash : IsPolyTime fun q => noClashRaw (firstFrame q) (afterFrame q) := by
  have hu := polyFirstFrame.comp polyFirstFrame
  have hu' := polyAfterFrame.comp polyFirstFrame
  have hne := polyNotB (polyNatEq ((polyFirstFrame.comp polyAfterFrame).comp polyAfterFrame)
    ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame))
  exact combine Bool.or hne (combine Bool.and (combine Bool.and
    (polyNotB (polyNatEq hu hu')) (combine Bool.or (polyNotB (polyNatLt hu hu'))
      (polyNotB (polyNatLt hu' (polyEnd polyFirstFrame)))))
    (combine Bool.or (polyNotB (polyNatLt hu' hu))
      (polyNotB (polyNatLt hu (polyEnd polyAfterFrame)))))

private theorem polyLineOk {J L : List Bool → List Bool} (hJ : IsPolyTime J)
    (hL : IsPolyTime L) : IsPolyTime fun q => lineOkRaw (J q) (L q) := by
  have hS := hL.comp polyAfterFrame
  have hC := hL.comp polyFirstFrame
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (polyAll2 polySlot hC hJ hS) (polyAnyF polyEndsAt hC hS)) (polyGap 1 (polyStep true) hS))
    (polyGap 2 (polyStep false) hS)) (polyGap 3 (polyStep false) hS)

private theorem polyCross {A B : List Bool → List Bool} (hA : IsPolyTime A) (hB : IsPolyTime B) :
    IsPolyTime fun q => crossRaw (A q) (B q) :=
  polyAllF (P := fun ys s => allF noClashRaw s ys)
    (polyAllF polyNoClash polyAfterFrame polyFirstFrame) (hB.comp polyAfterFrame)
    (hA.comp polyAfterFrame)

private theorem polyCheck {X W : List Bool → List Bool} (hX : IsPolyTime X) (hW : IsPolyTime W) :
    IsPolyTime fun q => checkRaw (X q) (W q) := by
  have hJ := (hX.comp polyAfterFrame).comp polyFirstFrame
  have hK := (hX.comp polyAfterFrame).comp polyAfterFrame
  have h₀ := hW.comp polyFirstFrame
  have h₁ := (hW.comp polyAfterFrame).comp polyFirstFrame
  have h₂ := (hW.comp polyAfterFrame).comp polyAfterFrame
  have hjob (k : ℕ) := polyFrameAt (polyConst (encodeNat k)) hJ
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (polyNatEq (hX.comp polyFirstFrame) (polyConst (encodeNat 3))) (polyNatLt (polyConst []) hK))
    (polyFrameCountEq (polyConst (encodeNat 3)) hJ)) (polyLineOk (hjob 0) h₀))
    (polyLineOk (hjob 1) h₁)) (polyLineOk (hjob 2) h₂)) (polyCross h₀ h₁)) (polyCross h₀ h₂))
    (polyCross h₁ h₂))
    (polyNotB (polyNatLt hK (polyEncodeAdd (polyEncodeAdd (h₀.comp polyFirstFrame)
      (h₁.comp polyFirstFrame)) (h₂.comp polyFirstFrame))))

-- The verifier on a raw instance `q.1` and a raw certificate `q.2`.
private def verify (q : List Bool × List Bool) : Bool := (bitDecode (α := Cert) q.2).isSome &&
  ((bitDecode (α := JobShopSchedulingInstance) q.1).isSome && checkRaw q.1 q.2)

private theorem polyVerify : IsPolyTime verify := by
  have hn := polyDecodable_nat
  have hs : PolyDecodable Slot := polyDecodable_prod hn (polyDecodable_prod hn hn)
  have hl : PolyDecodable (ℕ × List Slot) := polyDecodable_prod hn (polyDecodable_list hs)
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  refine polyFromRaw (combine Bool.and
    (polyDecodable_prod hl (polyDecodable_prod hl hl) _ (polyAfterFrame.comp hu))
    (combine Bool.and (polyDecodable_prod hn (polyDecodable_prod (polyDecodable_list
      (polyDecodable_list (polyDecodable_prod hn hn))) hn) _ (polyFirstFrame.comp hu))
      (polyCheck (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)))) fun q => ?_
  have he : bitEncode q = delimit (bitEncode q.1) ++ bitEncode q.2 := rfl
  simp only [Function.comp_apply, he, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-! ### The certificate is short -/

-- A list whose entries take at most `B` bits each with their frames takes at most `B` bits per
-- entry.
private theorem length_encode_list_le {α : Type} [BitstringEncoding α] (B : ℕ) :
    ∀ l : List α, (∀ a ∈ l, 2 * (bitEncode a).length + 1 ≤ B) →
      (bitEncode l).length ≤ l.length * B
  | [], _ => by simp [show bitEncode ([] : List α) = [] from rfl]
  | a :: l, h => by
    have ih := length_encode_list_le B l fun b hb => h b (List.mem_cons_of_mem a hb)
    have ha := h a List.mem_cons_self
    change (delimit (bitEncode a) ++ bitEncode l).length ≤ (l.length + 1) * B
    rw [List.length_append, length_delimit]
    nlinarith

-- On a bit string `x` that decodes to an instance with three jobs, the certificate of a schedule
-- whose completion times sum to at most the bound has at most `|x| (48 |x| + 74)` bits.
private theorem length_certificate_le {x : List Bool} {jobs : List (List (ℕ × ℕ))} {K : ℕ}
    (hx : bitDecode x = some (3, jobs, K)) (h3 : jobs.length = 3)
    (hp : ∀ job ∈ jobs, ∀ t ∈ job, t.2 ≤ 3) {σ : Task (3, jobs, K) → ℕ}
    {C : Fin jobs.length → ℕ} (hend : ∀ j k, σ ⟨j, k⟩ + taskLength (3, jobs, K) ⟨j, k⟩ ≤ C j)
    (hsum : ∑ j, C j ≤ K) :
    (bitEncode (certOf σ C h3)).length ≤ x.length * (48 * x.length + 74) := by
  obtain ⟨Mp, r₁, rfl, -, hr₁⟩ := decoded_pair_parts hx
  obtain ⟨Jp, Kp, rfl, hJp, hKp⟩ := decoded_pair_parts hr₁
  set X := (delimit Mp ++ (delimit Jp ++ Kp)).length with hXdef
  have hX : X = 2 * Mp.length + 1 + (2 * Jp.length + 1 + Kp.length) := by
    simp only [hXdef, List.length_append, length_delimit]
  have hK : K.size ≤ X := by
    have h₁ := length_normalizeNat_le Kp
    rw [normalizeNat_eq_encode_decode, show decodeNat Kp = K from Option.some.inj hKp,
      BinaryNatEncoding.length_encodeNat] at h₁
    omega
  have hsz {v : ℕ} (hv : v ≤ K) : v.size ≤ X := (Nat.size_le_size hv).trans hK
  have hCK (j : Fin jobs.length) : C j ≤ K :=
    (Finset.single_le_sum (fun i _ => Nat.zero_le (C i)) (Finset.mem_univ j)).trans hsum
  have htasks : (jobs.map List.length).sum ≤ Jp.length :=
    sum_le_of_decode List.length (fun _ _ hb => decoded_list_length_le hb) hJp
  have hn (j : Fin jobs.length) : (jobs.get j).length ≤ X := by
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := List.length) (List.get_mem jobs j))
    omega
  have hslot (j : Fin jobs.length) :
      ∀ s ∈ (lineOf σ C j).2, 2 * (bitEncode s).length + 1 ≤ 8 * X + 9 := by
    intro s hs
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hs
    change 2 * (delimit (bitEncode (σ ⟨j, k⟩)) ++ (delimit (bitEncode ((jobs.get j).get k).1) ++
      bitEncode ((jobs.get j).get k).2)).length + 1 ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    have h₁ : (σ ⟨j, k⟩).size ≤ X := hsz ((Nat.le_add_right _ _).trans ((hend j k).trans (hCK j)))
    have h₂ : ((jobs.get j).get k).1.size ≤ X :=
      hsz ((Nat.le_add_left _ _).trans ((hend j k).trans (hCK j)))
    have h₃ : ((jobs.get j).get k).2.size ≤ 2 :=
      (Nat.size_le_size (hp _ (List.get_mem _ _) _ (List.get_mem _ _))).trans (by decide)
    omega
  have hline (j : Fin jobs.length) :
      (bitEncode (lineOf σ C j)).length ≤ 2 * X + 1 + X * (8 * X + 9) := by
    have hl := length_encode_list_le (8 * X + 9) _ (hslot j)
    have hlen : (lineOf σ C j).2.length ≤ X := by simpa [lineOf] using hn j
    change (delimit (bitEncode (C j)) ++ bitEncode (lineOf σ C j).2).length ≤ _
    rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    have := hsz (hCK j)
    nlinarith
  have hXpos : 1 ≤ X := by rw [hX]; omega
  change (delimit (bitEncode (lineOf σ C ⟨0, by omega⟩)) ++ (delimit (bitEncode
    (lineOf σ C ⟨1, by omega⟩)) ++ bitEncode (lineOf σ C ⟨2, by omega⟩))).length ≤ _
  simp only [List.length_append, length_delimit]
  have h₀ := hline ⟨0, by omega⟩
  have h₁ := hline ⟨1, by omega⟩
  have h₂ := hline ⟨2, by omega⟩
  nlinarith

/-- **THREE-PROCESSOR JOB-SHOP MEAN FLOW TIME with three jobs (`J3|n=3|ΣC_i`) belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem threeProcessorJobShopThreeJobsMeanFlowTime_mem_NP :
    threeProcessorJobShopThreeJobsMeanFlowTimeDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.X * (Polynomial.C 48 * Polynomial.X + Polynomial.C 74), verify, polyVerify,
    fun x => ?_⟩
  cases hx : bitDecode (α := JobShopSchedulingInstance) x with
  | none => simp [threeProcessorJobShopThreeJobsMeanFlowTimeDec, verify, hx]
  | some i =>
    simp only [threeProcessorJobShopThreeJobsMeanFlowTimeDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, σ, hinj, hsep, hch, C, hC, hsum⟩
      obtain ⟨m, jobs, K⟩ := i
      obtain rfl : m = 3 := hw.2.1
      have hlen := length_certificate_le hx hw.2.2
        (fun job hj t ht => (hw.1.2.2.1 job hj t ht).2) (finish_le_completion hch hC) hsum
      refine ⟨bitEncode (certOf σ C hw.2.2), by simpa using hlen, ?_⟩
      simp only [verify, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
      exact (checkRaw_iff hx (bitDecode_bitEncode _)).mpr
        (certifies_of_feasible hw hinj hsep hch hC hsum)
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Cert) w with
      | none => simp [verify, hw] at hv
      | some c =>
        simp only [verify, hx, hw, Option.isSome_some, Bool.true_and] at hv
        exact feasible_of_certifies ((checkRaw_iff hx hw).mp hv)

end MetaMathlibExt.Complexity.NPComplete.ThreeProcessorJobShopThreeJobsMeanFlowTime
