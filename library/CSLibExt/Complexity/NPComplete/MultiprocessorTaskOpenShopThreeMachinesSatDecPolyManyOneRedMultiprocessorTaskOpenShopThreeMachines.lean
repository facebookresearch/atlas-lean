/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopThreeMachinesDefs
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FinCases

/-!
# SAT reduces to `OMPT3||C_max`

This module proves
`satDec_polyManyOneRed_multiprocessorTaskOpenShopThreeMachines`
by a three-processor open-shop gadget for PARTITION.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopThreeMachines

open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed completionTime)
open MultipurposeFlowShopThreeJobs (MultipurposeFlowShopThreeJobsInstance Job Stage
  processingTime)
open MultiprocessorTaskOpenShopPrecedenceMakespan (IsMPTOpenShopSchedule)

section Helpers

private theorem disjoint_intervals_iff (t a u b : ℕ) :
    Disjoint (Finset.Ico t (t + a)) (Finset.Ico u (u + b)) ↔
      a = 0 ∨ b = 0 ∨ t + a ≤ u ∨ u + b ≤ t := by
  rw [Finset.disjoint_left]
  constructor
  · intro h
    by_contra! hn
    have hm : max t u ∈ Finset.Ico t (t + a) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hm' : max t u ∈ Finset.Ico u (u + b) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    exact h hm hm'
  · intro h x hx hx'
    obtain ⟨ht, ha⟩ := Finset.mem_Ico.mp hx
    obtain ⟨hu, hb⟩ := Finset.mem_Ico.mp hx'
    rcases h with h | h | h | h <;> omega

private theorem completion_le_iff {n r : ℕ} (p σ : Fin n → Fin r → ℕ)
    (j : Fin n) (K : ℕ) :
    completionTime p σ j ≤ K ↔ ∀ s, σ j s + p j s ≤ K := by
  simp [completionTime, Finset.sup_le_iff]

private theorem forced_middle {B a b c d e : ℕ} (hB : 0 < B)
    (ha : a + B ≤ 3 * B) (hb : b + B ≤ 3 * B) (hc : c + B ≤ 3 * B)
    (hd : d + 2 * B ≤ 3 * B) (he : e + 2 * B ≤ 3 * B)
    (hab : a + B ≤ b ∨ b + B ≤ a)
    (hac : a + B ≤ c ∨ c + B ≤ a)
    (hbc : b + B ≤ c ∨ c + B ≤ b)
    (hbd : b + B ≤ d ∨ d + 2 * B ≤ b)
    (hce : c + B ≤ e ∨ e + 2 * B ≤ c) : a = B := by
  have hbedge : b = 0 ∨ b = 2 * B := by omega
  have hcedge : c = 0 ∨ c = 2 * B := by omega
  rcases hbedge with h | h <;> rcases hcedge with h' | h' <;> omega

private theorem interval_capacity {idx : Finset ℕ} {t a : ℕ → ℕ} {lo hi : ℕ}
    (hlo : ∀ j ∈ idx, lo ≤ t j) (hhi : ∀ j ∈ idx, t j + a j ≤ hi)
    (hsep : ∀ j ∈ idx, ∀ k ∈ idx, j ≠ k →
      Disjoint (Finset.Ico (t j) (t j + a j)) (Finset.Ico (t k) (t k + a k))) :
    idx.sum a ≤ hi - lo := by
  let slots (j : ℕ) := Finset.Ico (t j) (t j + a j)
  have hd : (idx : Set ℕ).PairwiseDisjoint slots := by
    intro j hj k hk hne
    exact hsep j hj k hk hne
  have hsub : idx.biUnion slots ⊆ Finset.Ico lo hi := by
    intro z hz
    obtain ⟨j, hj, hz⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨h₁, h₂⟩ := Finset.mem_Ico.mp hz
    exact Finset.mem_Ico.mpr ⟨(hlo j hj).trans h₁, h₂.trans_le (hhi j hj)⟩
  simpa [Finset.card_biUnion hd, slots] using Finset.card_le_card hsub

private theorem map_range_getD (as : List ℕ) :
    (List.range as.length).map (fun j => as.getD j 0) = as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.getD_cons_zero,
      List.map_map, Function.comp_def, List.getD_cons_succ, ih]

private theorem sum_range_getD (as : List ℕ) :
    (Finset.range as.length).sum (fun j => as.getD j 0) = as.sum := by
  induction as with
  | nil => simp
  | cons a as ih =>
    simp only [List.length_cons, Finset.sum_range_succ', List.getD_cons_succ,
      List.getD_cons_zero, List.sum_cons, ih, Nat.add_comm]

private theorem partition_of_two_windows (as : List ℕ) (t : ℕ → ℕ) (B : ℕ)
    (hsum : as.sum = 2 * B)
    (hwin : ∀ j < as.length, t j + as.getD j 0 ≤ B ∨ 2 * B ≤ t j)
    (hbound : ∀ j < as.length, t j + as.getD j 0 ≤ 3 * B)
    (hsep : ∀ j < as.length, ∀ k < as.length, j ≠ k →
      Disjoint (Finset.Ico (t j) (t j + as.getD j 0))
        (Finset.Ico (t k) (t k + as.getD k 0))) :
    ∃ s : List ℕ, s.Sublist as ∧ s.sum = B := by
  classical
  let before (j : ℕ) := t j + as.getD j 0 ≤ B
  let all := Finset.range as.length
  let left := all.filter before
  let right := all.filter (fun j => ¬before j)
  have hl j (hj : j ∈ left) : j < as.length ∧ before j := by
    simpa [left, all] using hj
  have hr j (hj : j ∈ right) : j < as.length ∧ ¬before j := by
    simpa [right, all] using hj
  have hls : left.sum (fun j => as.getD j 0) ≤ B := by
    simpa using interval_capacity (idx := left) (lo := 0) (hi := B)
      (fun _ _ => Nat.zero_le _) (fun j hj => (hl j hj).2)
      (fun j hj k hk => hsep j (hl j hj).1 k (hl k hk).1)
  have hrs : right.sum (fun j => as.getD j 0) ≤ B := by
    have hcap := interval_capacity (idx := right) (lo := 2 * B) (hi := 3 * B)
      (fun j hj => (hwin j (hr j hj).1).resolve_left (hr j hj).2)
      (fun j hj => hbound j (hr j hj).1)
      (fun j hj k hk => hsep j (hr j hj).1 k (hr k hk).1)
    omega
  have he : left.sum (fun j => as.getD j 0) + right.sum (fun j => as.getD j 0) = 2 * B := by
    rw [Finset.sum_filter_add_sum_filter_not all before]
    exact (sum_range_getD as).trans hsum
  let picked := (List.range as.length).filter (fun j => decide (before j))
  have hset : picked.toFinset = left := by
    ext j
    simp [picked, left, all]
  have hnodup : picked.Nodup := List.nodup_range.filter _
  have hsub := (List.filter_sublist (p := fun j => decide (before j))
    (l := List.range as.length)).map (fun j => as.getD j 0)
  rw [map_range_getD as] at hsub
  refine ⟨picked.map (fun j => as.getD j 0), hsub, ?_⟩
  rw [← List.sum_toFinset _ hnodup, hset]
  omega

private def gadget (as : List ℕ) (B : ℕ) : MultipurposeFlowShopThreeJobsInstance :=
  (3, [[0], [1], [2]], [B, B, B] :: [0, 2 * B, 0] :: [0, 0, 2 * B] ::
    as.map (fun a => [a, 0, 0]), 3 * B)

private theorem gadget_wellFormed (as : List ℕ) (B : ℕ) : WellFormed (gadget as B) := by
  simp [WellFormed, StagesWellFormed, gadget]

private theorem gadget_job_getD (as : List ℕ) (B j : ℕ) (hj : j < as.length) :
    (gadget as B).2.2.1.getD (j + 3) [] = [as.getD j 0, 0, 0] := by
  change (_ :: _ :: _ :: _).getD (j + 1 + 1 + 1) [] = _
  simp only [List.getD_cons_succ]
  simp [hj]

private theorem gadget_processing (as : List ℕ) (B : ℕ) (j : Job (gadget as B))
    (s : Stage (gadget as B)) :
    processingTime (gadget as B) j s =
      ((gadget as B).2.2.1.getD j.val []).getD s.val 0 := by
  simp [processingTime, List.getD_eq_getElem?_getD]

private theorem gadget_backward (as : List ℕ) (B : ℕ) (hsum : as.sum = 2 * B)
    (h : MultiprocessorTaskOpenShopThreeMachinesFeasible (gadget as B)) :
    ∃ s : List ℕ, s.Sublist as ∧ s.sum = B := by
  rcases Nat.eq_zero_or_pos B with rfl | hB
  · exact ⟨[], List.nil_sublist _, rfl⟩
  obtain ⟨σ, hsched, hbound⟩ := h
  let j0 : Job (gadget as B) := ⟨0, by simp [gadget]⟩
  let j1 : Job (gadget as B) := ⟨1, by simp [gadget]⟩
  let j2 : Job (gadget as B) := ⟨2, by simp [gadget]⟩
  let s0 : Stage (gadget as B) := ⟨0, by simp [gadget]⟩
  let s1 : Stage (gadget as B) := ⟨1, by simp [gadget]⟩
  let s2 : Stage (gadget as B) := ⟨2, by simp [gadget]⟩
  have bound (j : Job (gadget as B)) (s : Stage (gadget as B)) :
      σ j s + processingTime (gadget as B) j s ≤ 3 * B :=
    (completion_le_iff _ _ _ _).mp (hbound j) s
  have sep01 := hsched.1 j0 s0 s1 (by simp [s0, s1])
  have sep02 := hsched.1 j0 s0 s2 (by simp [s0, s2])
  have sep12 := hsched.1 j0 s1 s2 (by simp [s1, s2])
  have sep1 := hsched.2 j0 s1 j1 s1 (by simp [j0, j1]) ⟨1, by simp [gadget, s1]⟩
  have sep2 := hsched.2 j0 s2 j2 s2 (by simp [j0, j2]) ⟨2, by simp [gadget, s2]⟩
  have hb0 := bound j0 s0
  have hb1 := bound j0 s1
  have hb2 := bound j0 s2
  have hbd := bound j1 s1
  have hbe := bound j2 s2
  have p00 : processingTime (gadget as B) j0 s0 = B := rfl
  have p01 : processingTime (gadget as B) j0 s1 = B := rfl
  have p02 : processingTime (gadget as B) j0 s2 = B := rfl
  have p11 : processingTime (gadget as B) j1 s1 = 2 * B := rfl
  have p22 : processingTime (gadget as B) j2 s2 = 2 * B := rfl
  rw [p00, p01] at sep01
  rw [p00, p02] at sep02
  rw [p01, p02] at sep12
  rw [p01, p11] at sep1
  rw [p02, p22] at sep2
  rw [p00] at hb0
  rw [p01] at hb1
  rw [p02] at hb2
  rw [p11] at hbd
  rw [p22] at hbe
  rw [disjoint_intervals_iff] at sep01 sep02 sep12 sep1 sep2
  have hmid : σ j0 s0 = B := by
    apply forced_middle hB hb0 hb1 hb2 hbd hbe
    all_goals omega
  let item (j : ℕ) (hj : j < as.length) : Job (gadget as B) :=
    ⟨j + 3, by simpa [Job, gadget] using Nat.add_lt_add_right hj 3⟩
  have hp (j : ℕ) (hj : j < as.length) :
      processingTime (gadget as B) (item j hj) s0 = as.getD j 0 := by
    rw [gadget_processing, gadget_job_getD as B j hj]
    rfl
  let t (j : ℕ) := if as.getD j 0 = 0 then 0
    else if hj : j < as.length then σ (item j hj) s0 else 0
  have hwin (j : ℕ) (hj : j < as.length) :
      t j + as.getD j 0 ≤ B ∨ 2 * B ≤ t j := by
    by_cases ha : as.getD j 0 = 0
    · simp only [t, ha, ite_eq_left, zero_add, Nat.zero_le, true_or]
    · have hs := hsched.2 j0 s0 (item j hj) s0 (by
        intro heq
        have heq' := congrArg (fun q => q.1.val) heq
        dsimp [j0, item] at heq'
        omega) ⟨0, by simp [gadget, s0]⟩
      rw [hp j hj, show processingTime (gadget as B) j0 s0 = B by
        rw [gadget_processing]; rfl, hmid, disjoint_intervals_iff] at hs
      simp only [t, ite_eq_right ha, dite_eq_left hj]
      omega
  have hdeadline (j : ℕ) (hj : j < as.length) : t j + as.getD j 0 ≤ 3 * B := by
    by_cases ha : as.getD j 0 = 0
    · simp only [t, ha, ite_eq_left, zero_add, Nat.zero_le]
    · simpa only [t, ite_eq_right ha, dite_eq_left hj, hp j hj] using bound (item j hj) s0
  have hsep (j : ℕ) (hj : j < as.length) (k : ℕ) (hk : k < as.length) (hne : j ≠ k) :
      Disjoint (Finset.Ico (t j) (t j + as.getD j 0))
        (Finset.Ico (t k) (t k + as.getD k 0)) := by
    by_cases ha : as.getD j 0 = 0
    · exact (disjoint_intervals_iff _ _ _ _).mpr (Or.inl ha)
    by_cases hb : as.getD k 0 = 0
    · exact (disjoint_intervals_iff _ _ _ _).mpr (Or.inr (Or.inl hb))
    have hs := hsched.2 (item j hj) s0 (item k hk) s0 (by
      intro heq
      have heq' := congrArg (fun q => q.1.val) heq
      dsimp [item] at heq'
      omega) ⟨0, by simp [gadget, s0]⟩
    rw [hp j hj, hp k hk] at hs
    simpa only [t, ite_eq_right ha, ite_eq_right hb, dite_eq_left hj, dite_eq_left hk] using hs
  exact partition_of_two_windows as t B hsum hwin hdeadline hsep

private theorem place_sublist {s as : List ℕ} (hs : s.Sublist as) {l r b d : ℕ}
    (hr : b ≤ r) (hl : l + s.sum ≤ b) (hrest : r + (as.sum - s.sum) ≤ d) :
    ∃ t : List ℕ, t.length = as.length ∧
      (∀ j < as.length, (l ≤ t.getD j 0 ∧ t.getD j 0 + as.getD j 0 ≤ b) ∨
        (r ≤ t.getD j 0 ∧ t.getD j 0 + as.getD j 0 ≤ d)) ∧
      ∀ j < as.length, ∀ k < as.length, j < k →
        t.getD j 0 + as.getD j 0 ≤ t.getD k 0 ∨
          t.getD k 0 + as.getD k 0 ≤ t.getD j 0 := by
  induction hs generalizing l r with
  | slnil => exact ⟨[], rfl, by simp, by simp⟩
  | @cons s as a hs ih =>
    have hsmall := hs.sum_le_sum (fun _ _ => Nat.zero_le _)
    simp only [List.sum_cons] at hrest
    obtain ⟨t, ht, hwin, hpair⟩ :=
      ih (l := l) (r := r + a) (by omega) hl (by omega)
    refine ⟨r :: t, by simp [ht], ?_, ?_⟩
    · rintro (_ | j) hj
      · exact Or.inr ⟨le_rfl, by simpa using (show r + a ≤ d by omega)⟩
      · simp only [List.getD_cons_succ]
        rcases hwin j (by simpa using hj) with h | h
        · exact Or.inl h
        · exact Or.inr ⟨by omega, h.2⟩
    · rintro (_ | j) hj (_ | k) hk hjk
      · omega
      · simp only [List.getD_cons_zero, List.getD_cons_succ]
        rcases hwin k (by simpa using hk) with h | h
        · exact Or.inr (h.2.trans hr)
        · exact Or.inl h.1
      · omega
      · simpa only [List.getD_cons_succ] using
          hpair j (by simpa using hj) k (by simpa using hk) (by omega)
  | @cons_cons s as a hs ih =>
    simp only [List.sum_cons] at hl hrest
    obtain ⟨t, ht, hwin, hpair⟩ :=
      ih (l := l + a) (r := r) hr (by omega) (by omega)
    refine ⟨l :: t, by simp [ht], ?_, ?_⟩
    · rintro (_ | j) hj
      · exact Or.inl ⟨le_rfl, by simpa using (show l + a ≤ b by omega)⟩
      · simp only [List.getD_cons_succ]
        rcases hwin j (by simpa using hj) with h | h
        · exact Or.inl ⟨by omega, h.2⟩
        · exact Or.inr h
    · rintro (_ | j) hj (_ | k) hk hjk
      · omega
      · simp only [List.getD_cons_zero, List.getD_cons_succ]
        rcases hwin k (by simpa using hk) with h | h
        · exact Or.inl h.1
        · exact Or.inl (by omega)
      · omega
      · simpa only [List.getD_cons_succ] using
          hpair j (by simpa using hj) k (by simpa using hk) (by omega)

private def task_duration (as : List ℕ) (B : ℕ) : ℕ → Fin 3 → ℕ
  | 0, _ => B
  | 1, s => if s.val = 1 then 2 * B else 0
  | 2, s => if s.val = 2 then 2 * B else 0
  | j + 3, s => if s.val = 0 then as.getD j 0 else 0

private def task_start (t : List ℕ) (B : ℕ) : ℕ → Fin 3 → ℕ
  | 0, s => if s.val = 0 then B else if s.val = 1 then 0 else 2 * B
  | 1, s => if s.val = 1 then B else 0
  | 2, _ => 0
  | j + 3, s => if s.val = 0 then t.getD j 0 else 0

private theorem duration_eq (as : List ℕ) (B : ℕ) (j : Job (gadget as B))
    (s : Stage (gadget as B)) :
    processingTime (gadget as B) j s = task_duration as B j.val s := by
  rw [gadget_processing]
  have hj := j.isLt
  simp only [gadget, List.length_cons, List.length_map] at hj
  generalize hv : j.val = q at hj ⊢
  rcases q with _ | (_ | (_ | q))
  · fin_cases s <;> rfl
  · fin_cases s <;> rfl
  · fin_cases s <;> rfl
  · rw [gadget_job_getD as B q (by omega)]
    fin_cases s <;> rfl

private theorem gadget_forward (as : List ℕ) (B : ℕ) (hsum : as.sum = 2 * B)
    (h : ∃ s : List ℕ, s.Sublist as ∧ s.sum = B) :
    MultiprocessorTaskOpenShopThreeMachinesFeasible (gadget as B) := by
  obtain ⟨s, hs, hsb⟩ := h
  obtain ⟨t, _, hwin, hpair⟩ :=
    place_sublist hs (l := 0) (r := 2 * B) (b := B) (d := 3 * B)
      (by omega) (by omega) (by omega)
  have bound (j : ℕ) (hj : j < as.length + 3) (s : Fin 3) :
      task_start t B j s + task_duration as B j s ≤ 3 * B := by
    rcases j with _ | (_ | (_ | j))
    · fin_cases s <;> dsimp [task_start, task_duration] <;> omega
    · fin_cases s <;> dsimp [task_start, task_duration] <;> omega
    · fin_cases s <;> dsimp [task_start, task_duration] <;> omega
    · have hw := hwin j (by omega)
      fin_cases s <;> dsimp [task_start, task_duration] <;> omega
  have jobsep (j : ℕ) (s s' : Fin 3) (hne : s ≠ s') :
      Disjoint (Finset.Ico (task_start t B j s)
        (task_start t B j s + task_duration as B j s))
        (Finset.Ico (task_start t B j s')
          (task_start t B j s' + task_duration as B j s')) := by
    rw [disjoint_intervals_iff]
    rcases j with _ | (_ | (_ | j)) <;>
      fin_cases s <;> fin_cases s' <;>
      dsimp [task_start, task_duration] <;> simp_all <;> omega
  have machinesep (j : ℕ) (hj : j < as.length + 3) (k : ℕ)
      (hk : k < as.length + 3) (hjk : j < k) (s : Fin 3) :
      Disjoint (Finset.Ico (task_start t B j s)
        (task_start t B j s + task_duration as B j s))
        (Finset.Ico (task_start t B k s)
          (task_start t B k s + task_duration as B k s)) := by
    rcases j with _ | (_ | (_ | j)) <;> rcases k with _ | (_ | (_ | k))
    all_goals try omega
    all_goals try have hwj := hwin j (by omega)
    all_goals try have hwk := hwin k (by omega)
    all_goals try have hpk := hpair j (by omega) k (by omega) (by omega)
    all_goals rw [disjoint_intervals_iff]
    all_goals fin_cases s <;> dsimp [task_start, task_duration] <;> omega
  refine ⟨fun j s => task_start t B j.val s, ⟨?_, ?_⟩, ?_⟩
  · intro j s s' hne
    simpa only [duration_eq] using jobsep j.val s s' hne
  · intro j s k s' hne hshare
    have heq : s = s' := by
      fin_cases s <;> fin_cases s' <;> simp_all [gadget]
    subst s'
    have hjk : j.val ≠ k.val := by
      intro heq
      have heq' : j = k := Fin.ext heq
      exact hne (by rw [heq'])
    have hj := j.isLt
    have hk := k.isLt
    simp only [gadget, List.length_cons, List.length_map] at hj hk
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · simpa only [duration_eq] using machinesep j.val hj k.val hk hlt s
    · simpa only [duration_eq] using (machinesep k.val hk j.val hj hgt s).symm
  · intro j
    apply (completion_le_iff _ _ _ _).mpr
    intro s
    rw [duration_eq]
    have hj := j.isLt
    simp only [gadget, List.length_cons, List.length_map] at hj
    exact bound j.val (by omega) s

private theorem gadget_feasible_iff (as : List ℕ) :
    MultiprocessorTaskOpenShopThreeMachinesFeasible (gadget (as.map (· * 2)) as.sum) ↔
      Partition.PartitionFeasible as := by
  have hsum : (as.map (· * 2)).sum = 2 * as.sum := by
    simpa [Nat.mul_comm] using List.sum_map_mul_right as id 2
  rw [Partition.feasible_iff_doubled_sublist]
  exact ⟨gadget_backward _ _ hsum, gadget_forward _ _ hsum⟩

open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding (decode_list_nat)

private theorem encode_cons {α : Type*} [BitstringEncoding α] (a : α) (as : List α) :
    bitEncode (a :: as) = delimit (bitEncode a) ++ bitEncode as := rfl

private theorem encode_pair {α β : Type*} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) : bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl

private theorem encode_nil {α : Type*} [BitstringEncoding α] :
    bitEncode ([] : List α) = [] := rfl

private theorem delimit_encode_zero : delimit (encodeNat 0) = [false] := rfl

private theorem encode_nat_list (as : List ℕ) :
    bitEncode as = as.flatMap (fun a => delimit (encodeNat a)) := by
  induction as with
  | nil => rfl
  | cons a as ih => rw [encode_cons, List.flatMap_cons, ih]; rfl

private theorem poly_const (y : List Bool) : IsPolyTime (fun _ : List Bool => y) := by
  let step (_ : Unit) (_ : Bool) : Unit × List Bool := ((), [])
  have he : scan step (fun _ => y) () = fun _ => y := by
    funext x
    induction x with
    | nil => rfl
    | cons b x ih => simpa [scan, step] using ih
  rw [← he]
  exact polyScan _ _ _

private def widen (x : List Bool) : List Bool := x.flatMap (fun b => [true, b])

private theorem widen_append (x y : List Bool) : widen (x ++ y) = widen x ++ widen y := by
  simp only [widen, List.flatMap_append]

private theorem delimit_eq (x : List Bool) : delimit x = widen x ++ [false] := by
  induction x with
  | nil => rfl
  | cons b x ih => simp [delimit, widen, ih]

private theorem poly_widen : IsPolyTime widen := by
  have he : scan (fun (_ : Unit) b => ((), [true, b])) (fun _ => []) () = widen := by
    funext x
    induction x with
    | nil => rfl
    | cons b x ih => simp [scan, widen, ih]
  rw [← he]
  exact polyScan _ _ _

private def double_bits : List Bool → List Bool
  | [] => []
  | b :: x => false :: b :: x

private theorem double_bits_encode (n : ℕ) : double_bits (encodeNat n) = encodeNat (2 * n) := by
  by_cases hn : n = 0
  · subst n
    rfl
  · have hp : encodeNat n ≠ [] := by
      intro h
      have h' := decode_encodeNat n
      rw [h] at h'
      exact hn h'.symm
    have he : encodeNat (2 * n) = false :: encodeNat n := by
      rw [TM2Recursive.encodeNat_eq_cons (by omega : 2 * n ≠ 0)]
      simp
    rw [he]
    cases hx : encodeNat n with
    | nil => exact (hp hx).elim
    | cons b x => rfl

private theorem poly_double_bits : IsPolyTime double_bits := by
  let step (q b : Bool) : Bool × List Bool := (true, if q then [b] else [false, b])
  have ht (x : List Bool) : scan step (fun _ => []) true x = x := by
    induction x with
    | nil => rfl
    | cons b x ih => simp [scan, step, ih]
  have he : scan step (fun _ => []) false = double_bits := by
    funext x
    cases x with
    | nil => rfl
    | cons b x => simp [scan, step, ht, double_bits]
  rw [← he]
  exact polyScan _ _ _

private def triple_step (c : Fin 3) (b : Bool) : Fin 3 × List Bool :=
  let v := (if b then 3 else 0) + c.val
  (⟨v / 2, by dsimp [v]; cases b <;> have := c.isLt <;> simp_all <;> omega⟩,
    [decide (v % 2 = 1)])

private theorem triple_scan_encode (n : ℕ) (c : Fin 3) :
    scan triple_step (fun c => encodeNat c.val) c (encodeNat n) = encodeNat (3 * n + c.val) := by
  induction n using Nat.strong_induction_on generalizing c with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      rw [Nat.mul_zero, Nat.zero_add]
      rfl
    · rw [TM2Recursive.encodeNat_eq_cons hn, scan]
      let b := decide (n % 2 = 1)
      let v := (if b then 3 else 0) + c.val
      have hv : v / 2 < 3 := by dsimp [v]; cases b <;> have := c.isLt <;> simp_all <;> omega
      change decide (v % 2 = 1) ::
        scan triple_step (fun c => encodeNat c.val) ⟨v / 2, hv⟩ (encodeNat (n / 2)) = _
      rw [ih (n / 2) (by omega)]
      rw [TM2Recursive.encodeNat_eq_cons (by omega : 3 * n + c.val ≠ 0)]
      have hb : (if b then 3 else 0) = 3 * (n % 2) := by
        dsimp [b]
        split <;> rename_i h <;> simp only [decide_eq_true_eq] at h <;> omega
      have hmod : v % 2 = (3 * n + c.val) % 2 := by dsimp [v]; rw [hb]; omega
      have hdiv : 3 * (n / 2) + v / 2 = (3 * n + c.val) / 2 := by
        dsimp [v]
        rw [hb]
        omega
      simp only [hmod, hdiv]

private def triple_bits : List Bool → List Bool :=
  scan triple_step (fun c => encodeNat c.val) 0

private theorem triple_bits_encode (n : ℕ) : triple_bits (encodeNat n) = encodeNat (3 * n) := by
  simpa only [triple_bits, Fin.val_zero, Nat.add_zero] using triple_scan_encode n 0

private theorem poly_triple_bits : IsPolyTime triple_bits := polyScan _ _ _

private def item_bits : List Bool → List Bool :=
  blocks [] (fun b => widen [true, b]) (fun _ => widen [false, false, false] ++ [false])

private theorem item_bits_encode (as : List ℕ) :
    item_bits (bitEncode as) = bitEncode (as.map (fun a => [a, 0, 0])) := by
  have hf (x : List Bool) : x.flatMap (fun b => widen [true, b]) = widen (widen x) := by
    induction x with
    | nil => rfl
    | cons b x ih =>
      rw [List.flatMap_cons, ih, show b :: x = [b] ++ x from rfl, widen_append, widen_append]
      rfl
  induction as with
  | nil => exact blocks_nil _ _ _
  | cons a as ih =>
    rw [encode_cons]
    change blocks _ _ _ (delimit (encodeNat a) ++ bitEncode as) = _
    rw [blocks_frame, show blocks [] (fun b => widen [true, b])
      (fun _ => widen [false, false, false] ++ [false]) (bitEncode as) =
      bitEncode (as.map (fun a => [a, 0, 0])) from ih]
    rw [List.map_cons, encode_cons]
    change _ = delimit (delimit (encodeNat a) ++ [false, false]) ++ _
    simp only [List.nil_append, hf, delimit_eq, widen_append, List.append_assoc]
    rfl

private theorem poly_item_bits : IsPolyTime item_bits := polyBlocks _ _ _

private def encoding_prefix : List Bool :=
  delimit (encodeNat 3) ++ delimit (bitEncode ([[0], [1], [2]] : List (List ℕ)))

private def assemble (y : List Bool) : List Bool :=
  let p := field true false y
  let r := field false true y
  let first := delimit (delimit p ++ delimit p ++ delimit p)
  let second := delimit ([false] ++ delimit (double_bits p) ++ [false])
  let third := delimit ([false, false] ++ delimit (double_bits p))
  encoding_prefix ++ delimit (first ++ second ++ third ++ item_bits r) ++ triple_bits p

private theorem assemble_encode (as : List ℕ) (B : ℕ) :
    assemble (Cslib.Complexity.Karp.encodeSS as B) = bitEncode (gadget as B) := by
  rw [Cslib.Complexity.Karp.encodeSS, ← encode_nat_list]
  simp only [assemble, field_delimit, Bool.false_eq_true, ↓reduceIte, List.append_nil,
    List.nil_append, double_bits_encode, triple_bits_encode, item_bits_encode]
  simp only [encoding_prefix, gadget, encode_pair, encode_cons, encode_nil,
    BinaryNatEncoding.bitEncode_nat, delimit_encode_zero, List.append_assoc, List.append_nil,
    List.cons_append, List.nil_append]

private theorem poly_assemble : IsPolyTime assemble := by
  have hp := polyField true false
  have hr := polyField false true
  have hd := hp.comp polyDelimit
  have hdd := (hp.comp poly_double_bits).comp polyDelimit
  have hfirst := (polyAppend (polyAppend hd hd) hd).comp polyDelimit
  have hsecond := (polyAppend (polyAppend (poly_const [false]) hdd)
    (poly_const [false])).comp polyDelimit
  have hthird := (polyAppend (poly_const [false, false]) hdd).comp polyDelimit
  exact polyAppend (polyAppend (poly_const encoding_prefix)
    ((polyAppend (polyAppend (polyAppend hfirst hsecond) hthird)
      (hr.comp poly_item_bits)).comp polyDelimit)) (hp.comp poly_triple_bits)

private def reduce_partition (x : List Bool) : List Bool :=
  delimit (encodeNat 3 ++ listRejectSuffix x) ++
    field false true (assemble (Partition.reduceToSubsetSum x))

private theorem poly_reduce_partition : IsPolyTime reduce_partition :=
  polyAppend ((polyAppend (poly_const (encodeNat 3)) polyListRejectSuffix).comp polyDelimit)
    ((Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp poly_assemble).comp
      (polyField false true))

private theorem reduce_partition_correct (x : List Bool) :
    Partition.partitionDec x =
      multiprocessorTaskOpenShopThreeMachinesDec (reduce_partition x) := by
  cases hd : bitDecode (α := List ℕ) x with
  | none =>
    have hu : undelimitBlocks x = none := by
      rw [decode_list_nat] at hd
      simpa only [Option.map_eq_none_iff] using hd
    have he : reduce_partition x =
        bitEncode ((7, [[0], [1], [2]], [[1, 1, 1], [0, 2, 0], [0, 0, 2]], 3) :
          MultipurposeFlowShopThreeJobsInstance) := by
      simp only [reduce_partition, listRejectSuffix, hu, Option.isSome_none,
        Bool.false_eq_true, ↓reduceIte, Partition.reduceToSubsetSum, hd,
        Cslib.Complexity.Karp.noSS, assemble_encode]
      change delimit (encodeNat 3 ++ [true]) ++
        field false true (delimit (encodeNat 3) ++ _) = _
      rw [field_delimit]
      rfl
    simp [Partition.partitionDec, hd, he, multiprocessorTaskOpenShopThreeMachinesDec, WellFormed]
  | some as =>
    have hu : (undelimitBlocks x).isSome = true := by
      rw [decode_list_nat] at hd
      cases hparse : undelimitBlocks x <;> simp_all
    have he : reduce_partition x = bitEncode (gadget (as.map (· * 2)) as.sum) := by
      simp only [reduce_partition, listRejectSuffix, hu, ↓reduceIte, List.append_nil,
        Partition.reduceToSubsetSum, hd, assemble_encode]
      simp only [gadget, encode_pair, BinaryNatEncoding.bitEncode_nat, field_delimit,
        Bool.false_eq_true, ↓reduceIte, List.nil_append]
    simp [Partition.partitionDec, hd, he, multiprocessorTaskOpenShopThreeMachinesDec,
      gadget_wellFormed, gadget_feasible_iff]

end Helpers

/-- **SAT reduces to `OMPT3||C_max`.** The reduction is polynomial-time and preserves the decision
on every bit string.

For the underlying NP-hardness result: Brucker (2007), Chapter 11; Gonzalez and Sahni (1976);
Brucker and Knust, *Complexity results for scheduling problems*. -/
public theorem satDec_polyManyOneRed_multiprocessorTaskOpenShopThreeMachines :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec multiprocessorTaskOpenShopThreeMachinesDec
    := by
  exact (Partition.partition_npComplete.2 Cslib.CookLevin.satDec
    Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP).trans
      ⟨reduce_partition, poly_reduce_partition, reduce_partition_correct⟩

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopThreeMachines
