/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PreemptiveParallelFixedMachinesWeightedCompletionTimeDefs
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PairEncodingConverter
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.Data.List.SublistSum
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# Fixed-processor preemptive weighted completion time

The theorem `satDec_polyManyOneRed_preemptiveParallelFixedMachinesWeightedCompletionTime`
reduces SAT to preemptive scheduling on each fixed number of at least two processors.
It uses PARTITION and jobs with equal weights and processing times; a tight cost bound
forces consecutive execution slots and balanced processor loads.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PreemptiveParallelFixedMachinesWeightedCompletionTime

open Finset

private theorem latest_slots (E : Finset ℕ) (C : ℕ) (h : ∀ u ∈ E, u < C) :
    E.card ≤ C ∧
      2 * (∑ u ∈ E, (u + 1)) + E.card ^ 2 ≤ 2 * E.card * C + E.card ∧
      (2 * (∑ u ∈ E, (u + 1)) + E.card ^ 2 = 2 * E.card * C + E.card →
        E = Ico (C - E.card) C) := by
  induction E using Finset.induction_on_max_value (id : ℕ → ℕ) generalizing C with
  | empty => simp
  | insert u E hu hmax ih =>
    have he : ∀ v ∈ E, v < u := by
      intro v hv
      have := hmax v hv
      have : v ≠ u := ne_of_mem_of_not_mem hv hu
      dsimp only [id_eq] at *
      omega
    obtain ⟨hp, hb, ht⟩ := ih u he
    have hc := h u (mem_insert_self u E)
    simp only [card_insert_of_notMem hu, sum_insert hu]
    refine ⟨by omega, by nlinarith, ?_⟩
    intro eq
    have cu : C = u + 1 := by nlinarith
    have et : E = Ico (u - E.card) u := ht (by nlinarith)
    rw [cu]
    conv_lhs => rw [et]
    ext v
    simp only [mem_insert, mem_Ico]
    omega

private theorem penalty_triangle (S : ℕ) :
    2 * (∑ u ∈ range S, (S - (u + 1))) + S = S ^ 2 := by
  induction S with
  | zero => simp
  | succ S ih =>
    rw [sum_range_succ]
    have he : (∑ u ∈ range S, (S + 1 - (u + 1))) =
        (∑ u ∈ range S, (S - (u + 1))) + S := by
      calc
        _ = ∑ u ∈ range S, ((S - (u + 1)) + 1) := by
          apply sum_congr rfl
          intro u hu
          have := mem_range.mp hu
          omega
        _ = _ := by simp [sum_add_distrib]
    rw [he]
    simp only [Nat.sub_self, Nat.add_zero]
    nlinarith

private theorem penalty_bound {n : ℕ} (E : Fin n → Finset ℕ) (m S : ℕ)
    (hr : ∀ u, (∑ t, if u ∈ E t then 1 else 0) ≤ m) :
    2 * (∑ t, ∑ u ∈ E t, (S - (u + 1))) + m * S ≤ m * S ^ 2 := by
  have cut (t : Fin n) : (∑ u ∈ E t, (S - (u + 1))) =
      ∑ u ∈ range S, if u ∈ E t then S - (u + 1) else 0 := by
    rw [← sum_filter]
    have he : (range S).filter (fun u => u ∈ E t) = (E t).filter (fun u => u < S) := by
      ext u
      simp [and_comm]
    rw [he]
    symm
    apply sum_subset (filter_subset _ _)
    intro u hu hnot
    have : ¬ u < S := by simpa [hu] using hnot
    omega
  simp_rw [cut]
  rw [sum_comm]
  have hb : (∑ u ∈ range S, ∑ t : Fin n,
      if u ∈ E t then S - (u + 1) else 0) ≤
      m * (∑ u ∈ range S, (S - (u + 1))) := by
    rw [mul_sum]
    apply sum_le_sum
    intro u hu
    calc
      _ = (S - (u + 1)) * (∑ t : Fin n, if u ∈ E t then 1 else 0) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro t ht
        split <;> simp
      _ ≤ (S - (u + 1)) * m := Nat.mul_le_mul_left _ (hr u)
      _ = _ := Nat.mul_comm _ _
  have ht := penalty_triangle S
  nlinarith

private theorem tight_slots {n : ℕ} (E : Fin n → Finset ℕ) (C : Fin n → ℕ)
    (m S K : ℕ) (hp : ∀ t, 0 < (E t).card) (he : ∀ t u, u ∈ E t → u < C t)
    (hr : ∀ u, (∑ t, if u ∈ E t then 1 else 0) ≤ m)
    (hl : (∑ t, (E t).card) = m * S)
    (hk : 2 * K = m * S ^ 2 + ∑ t, (E t).card ^ 2)
    (hc : (∑ t, (E t).card * C t) ≤ K) :
    ∀ t, E t = Ico (C t - (E t).card) (C t) ∧ C t ≤ S := by
  let A := ∑ t, ∑ u ∈ E t, (u + 1)
  let P := ∑ t, ∑ u ∈ E t, (S - (u + 1))
  let D := ∑ t, ∑ u ∈ E t, ((u + 1) - S)
  have hb := penalty_bound E m S hr
  change 2 * P + m * S ≤ m * S ^ 2 at hb
  have hid : A + P = S * (∑ t, (E t).card) + D := by
    simp only [A, P, D, mul_sum]
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro t ht
    have hS : (∑ _u ∈ E t, S) = S * (E t).card := by simp [Nat.mul_comm]
    rw [← hS, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro u hu
    omega
  have hlocal := fun t => latest_slots (E t) (C t) (he t)
  have hs := Finset.sum_le_sum (s := (univ : Finset (Fin n)))
    (fun t _ => (hlocal t).2.1)
  simp only [mul_assoc] at hs
  rw [sum_add_distrib (f := fun t => 2 * (∑ u ∈ E t, (u + 1)))
      (g := fun t => (E t).card ^ 2),
    sum_add_distrib (f := fun t => 2 * ((E t).card * C t))
      (g := fun t => (E t).card), ← mul_sum, ← mul_sum] at hs
  change 2 * A + (∑ t, (E t).card ^ 2) ≤
    2 * (∑ t, (E t).card * C t) + (∑ t, (E t).card) at hs
  have hd : D = 0 := by rw [hl] at hid hs; nlinarith
  have eq : (∑ t, (2 * (∑ u ∈ E t, (u + 1)) + (E t).card ^ 2)) =
      ∑ t, (2 * (E t).card * C t + (E t).card) := by
    simp only [mul_assoc]
    rw [sum_add_distrib (f := fun t => 2 * (∑ u ∈ E t, (u + 1)))
        (g := fun t => (E t).card ^ 2),
      sum_add_distrib (f := fun t => 2 * ((E t).card * C t))
        (g := fun t => (E t).card), ← mul_sum, ← mul_sum]
    change 2 * A + _ = 2 * (∑ t, (E t).card * C t) + _
    rw [hl] at hid ⊢
    nlinarith
  have ht := (sum_eq_sum_iff_of_le (fun t _ => (hlocal t).2.1)).mp eq
  have dz : ∀ t, ∑ u ∈ E t, ((u + 1) - S) = 0 := by
    simpa only [D, sum_eq_zero_iff, mem_univ, forall_const] using hd
  intro t
  have et := (hlocal t).2.2 (ht t (mem_univ t))
  refine ⟨et, ?_⟩
  have hu : C t - 1 ∈ E t := by
    rw [et]
    have := (hlocal t).1
    have := hp t
    simp only [mem_Ico]
    omega
  have hz := (sum_eq_zero_iff.mp (dz t)) (C t - 1) hu
  have := (hlocal t).1
  have := hp t
  omega

private def occupied (ps : List (ℕ × ℕ)) : Finset ℕ :=
  ps.foldr (fun p E => Ico p.1 (p.1 + p.2) ∪ E) ∅

private def finish (ps : List (ℕ × ℕ)) : ℕ :=
  (ps.getLast?.map (fun p => p.1 + p.2)).getD 0

private theorem occupied_spec (ps : List (ℕ × ℕ))
    (hp : ∀ p ∈ ps, 0 < p.2) (hc : ps.IsChain fun p q => p.1 + p.2 ≤ q.1) :
    (occupied ps).card = (ps.map Prod.snd).sum ∧
      (∀ u ∈ occupied ps, u < finish ps) ∧
      (∀ u, ps.countP (fun p => p.1 ≤ u ∧ u < p.1 + p.2) =
        if u ∈ occupied ps then 1 else 0) ∧
      (∀ u ∈ occupied ps, ∀ p ∈ ps.head?, p.1 ≤ u) ∧
      (∀ p ∈ ps.head?, p.1 + p.2 ≤ finish ps) := by
  induction ps with
  | nil => simp [occupied, finish]
  | cons p ps ih =>
    have pp := hp p (List.mem_cons_self)
    obtain ⟨hh, ht⟩ := List.isChain_cons.mp hc
    obtain ⟨hcard, hend, hcount, hstart, hlast⟩ :=
      ih (fun q hq => hp q (List.mem_cons_of_mem p hq)) ht
    have hbefore : ∀ u ∈ occupied ps, p.1 + p.2 ≤ u := by
      intro u hu
      cases ps with
      | nil => simp [occupied] at hu
      | cons q qs =>
        exact (hh q (by simp)).trans (hstart u hu q (by simp))
    have hd : Disjoint (Ico p.1 (p.1 + p.2)) (occupied ps) := by
      apply disjoint_left.mpr
      intro u hu hv
      exact (not_lt_of_ge (hbefore u hv)) (mem_Ico.mp hu).2
    have hf : p.1 + p.2 ≤ finish (p :: ps) := by
      cases ps with
      | nil => simp [finish]
      | cons q qs =>
        have hq := hlast q (by simp)
        have h := hh q (by simp)
        simpa [finish] using h.trans ((Nat.le_add_right q.1 q.2).trans hq)
    have htail : ∀ u ∈ occupied ps, u < finish (p :: ps) := by
      intro u hu
      cases ps with
      | nil => simp [occupied] at hu
      | cons q qs => simpa [finish] using hend u hu
    change (Ico p.1 (p.1 + p.2) ∪ occupied ps).card = _ ∧ _
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [card_union_of_disjoint hd, hcard]
      simp
    · intro u hu
      rcases mem_union.mp hu with hu | hu
      · exact lt_of_lt_of_le (mem_Ico.mp hu).2 hf
      · exact htail u hu
    · intro u
      rw [List.countP_cons, hcount]
      change _ = if u ∈ Ico p.1 (p.1 + p.2) ∪ occupied ps then 1 else 0
      by_cases ha : u ∈ Ico p.1 (p.1 + p.2)
      · have hb : u ∉ occupied ps := disjoint_left.mp hd ha
        simp only [mem_Ico] at ha
        simp [ha, hb]
      · have hna : ¬ (p.1 ≤ u ∧ u < p.1 + p.2) := by
          simpa only [mem_Ico] using ha
        by_cases hb : u ∈ occupied ps <;> simp [ha, hna, hb]
    · intro u hu q hq
      have qp : q = p := by simpa [eq_comm] using hq
      subst q
      rcases mem_union.mp hu with hu | hu
      · exact (mem_Ico.mp hu).1
      · exact (Nat.le_add_right p.1 p.2).trans (hbefore u hu)
    · intro q hq
      have qp : q = p := by simpa [eq_comm] using hq
      subst q
      exact hf

open SchedulingToMinimizeWeightedCompletionTime
  (SchedulingToMinimizeWeightedCompletionTimeInstance Task taskLength weight)
open PreemptiveWeightedCompletionTime
  (IsPreemptiveSubdivision runningPieces completionTime PreemptiveWeightedCompletionTimeFeasible)

private theorem tight_schedule (i : SchedulingToMinimizeWeightedCompletionTimeInstance) (S : ℕ)
    (hp : ∀ t, 0 < taskLength i t) (hw : ∀ t, weight i t = taskLength i t)
    (hl : (∑ t, taskLength i t) = i.1 * S)
    (hk : 2 * i.2.2 = i.1 * S ^ 2 + ∑ t, taskLength i t ^ 2)
    (hf : PreemptiveWeightedCompletionTimeFeasible i) :
    ∃ σ : Task i → ℕ,
      (∀ u, (univ.filter (fun t => σ t ≤ u ∧ u < σ t + taskLength i t)).card ≤ i.1) ∧
      ∀ t, σ t + taskLength i t ≤ S := by
  classical
  obtain ⟨ps, hs, hr, hc⟩ := hf
  let E := fun t => occupied (ps t)
  let C := fun t => completionTime i ps t
  have hcE : ∀ t, (E t).card = taskLength i t := by
    intro t
    exact (occupied_spec (ps t) (hs t).1 (hs t).2.2).1.trans (hs t).2.1
  have hbE : ∀ t u, u ∈ E t → u < C t := by
    intro t
    exact (occupied_spec (ps t) (hs t).1 (hs t).2.2).2.1
  have hnE : ∀ u, (∑ t, if u ∈ E t then 1 else 0) ≤ i.1 := by
    intro u
    have he : (∑ t, if u ∈ E t then 1 else 0) = runningPieces i ps u := by
      apply sum_congr rfl
      intro t ht
      exact ((occupied_spec (ps t) (hs t).1 (hs t).2.2).2.2.1 u).symm
    rw [he]
    exact hr u
  have ht := tight_slots E C i.1 S i.2.2 (by simpa only [hcE] using hp)
    hbE hnE (by simpa only [hcE] using hl) (by simpa only [hcE] using hk)
    (by simpa only [hcE, hw, Nat.mul_comm] using hc)
  refine ⟨fun t => C t - taskLength i t, ?_, ?_⟩
  · intro u
    have he : (univ.filter (fun t => C t - taskLength i t ≤ u ∧
        u < C t - taskLength i t + taskLength i t)).card =
        ∑ t, if u ∈ E t then 1 else 0 := by
      rw [card_eq_sum_ones, sum_filter]
      apply sum_congr rfl
      intro t hmem
      have hpC := (latest_slots (E t) (C t) (hbE t)).1
      rw [hcE] at hpC
      have het : E t = Ico (C t - taskLength i t) (C t) := by
        simpa only [hcE] using (ht t).1
      simp only [het, mem_Ico, Nat.sub_add_cancel hpC]
    exact he.trans_le (hnE u)
  · intro t
    have hpC := (latest_slots (E t) (C t) (hbE t)).1
    rw [hcE] at hpC
    rw [Nat.sub_add_cancel hpC]
    exact (ht t).2

private theorem assign_intervals {n m : ℕ} (hm : 0 < m) (l σ : Fin n → ℕ)
    (hp : ∀ t, 0 < l t) (A : Finset (Fin n))
    (hr : ∀ u, (A.filter (fun t => σ t ≤ u ∧ u < σ t + l t)).card ≤ m) :
    ∃ c : Fin n → Fin m, ∀ k u,
      (∀ t ∈ A, c t = k → σ t + l t ≤ u) →
      (∑ t ∈ A, if c t = k then l t else 0) ≤ u := by
  classical
  induction A using Finset.induction_on_max_value σ with
  | empty => exact ⟨fun _ => ⟨0, hm⟩, by simp⟩
  | insert t A ht hmax ih =>
    obtain ⟨c, hb⟩ := ih (fun u =>
      (card_le_card (filter_subset_filter _ (subset_insert t A))).trans (hr u))
    let R := A.filter (fun s => σ s ≤ σ t ∧ σ t < σ s + l s)
    have hc : R.card < m := by
      have h := hr (σ t)
      rw [filter_insert, ite_eq_left (by have := hp t; exact ⟨le_rfl, by omega⟩),
        card_insert_of_notMem (fun h => ht (mem_filter.mp h).1)] at h
      exact Nat.lt_of_succ_le h
    obtain ⟨k, hk⟩ : ∃ k : Fin m, k ∉ R.image c := by
      by_contra! h
      have hu : (univ : Finset (Fin m)) ⊆ R.image c := fun k _ => h k
      have := (card_le_card hu).trans (card_image_le)
      simp only [card_univ, Fintype.card_fin] at this
      omega
    have hfree : ∀ s ∈ A, c s = k → σ s + l s ≤ σ t := by
      intro s hs hsk
      by_contra! h
      exact hk (mem_image.mpr ⟨s, mem_filter.mpr ⟨hs, hmax s hs, h⟩, hsk⟩)
    let c' := Function.update c t k
    have hold : ∀ s ∈ A, c' s = c s := by
      intro s hs
      exact Function.update_of_ne (ne_of_mem_of_not_mem hs ht) _ _
    have hnew : c' t = k := Function.update_self _ _ _
    refine ⟨c', ?_⟩
    intro j u hu
    rw [sum_insert ht, hnew]
    have he : (∑ s ∈ A, if c' s = j then l s else 0) =
        ∑ s ∈ A, if c s = j then l s else 0 := by
      apply sum_congr rfl
      intro s hs
      rw [hold s hs]
    rw [he]
    by_cases hj : k = j
    · subst j
      have hload := hb k (σ t) hfree
      have hfinish := hu t (mem_insert_self t A) hnew
      simp only [ite_true]
      omega
    · simp only [ite_eq_right hj, zero_add]
      apply hb j u
      intro s hs hsj
      apply hu s (mem_insert_of_mem hs)
      rw [hold s hs]
      exact hsj

private theorem balanced_assignment {n m : ℕ} (hm : 0 < m) (l σ : Fin n → ℕ)
    (S : ℕ) (hp : ∀ t, 0 < l t)
    (hr : ∀ u, (univ.filter (fun t => σ t ≤ u ∧ u < σ t + l t)).card ≤ m)
    (he : ∀ t, σ t + l t ≤ S) (hl : (∑ t, l t) = m * S) :
    ∃ c : Fin n → Fin m, ∀ k, (∑ t, if c t = k then l t else 0) = S := by
  obtain ⟨c, hc⟩ := assign_intervals hm l σ hp univ hr
  have hb : ∀ k, (∑ t, if c t = k then l t else 0) ≤ S :=
    fun k => hc k S (fun t _ _ => he t)
  have hs : (∑ k : Fin m, ∑ t, if c t = k then l t else 0) =
      ∑ k : Fin m, S := by
    rw [sum_comm]
    simpa using hl
  exact ⟨c, fun k => (sum_eq_sum_iff_of_le (fun j _ => hb j)).mp hs k (mem_univ k)⟩

private def prefixLoad {n : ℕ} (l : Fin n → ℕ) (t : Fin n) : ℕ :=
  ∑ s, if s ≤ t then l s else 0

private theorem prefix_square {n : ℕ} (l : Fin n → ℕ) :
    2 * (∑ t, prefixLoad l t * l t) = (∑ t, l t) ^ 2 + ∑ t, l t ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h0 : prefixLoad l 0 = l 0 := by simp [prefixLoad]
    have hs (t : Fin n) : prefixLoad l t.succ = l 0 + prefixLoad (fun s => l s.succ) t := by
      simp [prefixLoad, Fin.sum_univ_succ]
    simp only [Fin.sum_univ_succ, h0, hs, add_mul, sum_add_distrib, ← mul_sum]
    have h := ih (fun t => l t.succ)
    nlinarith

private theorem serial_assignment {n m : ℕ} (l : Fin n → ℕ) (c : Fin n → Fin m) :
    ∃ σ : Fin n → ℕ,
      (∀ k u, (univ.filter (fun t => c t = k ∧ σ t ≤ u ∧ u < σ t + l t)).card ≤ 1) ∧
      (∀ t, σ t + l t ≤ ∑ s, if c s = c t then l s else 0) ∧
      ∀ k, 2 * (∑ t, if c t = k then (σ t + l t) * l t else 0) =
        (∑ t, if c t = k then l t else 0) ^ 2 + ∑ t, if c t = k then l t ^ 2 else 0 := by
  classical
  let σ := fun t => ∑ s, if c s = c t ∧ s < t then l s else 0
  have hend (t : Fin n) : σ t + l t = prefixLoad (fun s => if c s = c t then l s else 0) t := by
    have he : ∀ s : Fin n, (if c s = c t ∧ s < t then l s else 0) +
        (if s = t then l t else 0) = if s ≤ t then (if c s = c t then l s else 0) else 0 := by
      intro s
      by_cases hst : s = t
      · subst s
        simp
      · by_cases hcs : c s = c t
        · by_cases hlt : s < t
          · simp [hst, hcs, hlt, le_of_lt hlt]
          · have hle : ¬ s ≤ t := fun h => hlt (lt_of_le_of_ne h hst)
            simp [hst, hcs, hlt, hle]
        · simp [hst, hcs]
    have h := sum_congr (s₁ := univ) rfl (fun s _ => he s)
    simpa only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true, σ, prefixLoad] using h
  have before (s t : Fin n) (hcs : c s = c t) (hst : s < t) : σ s + l s ≤ σ t := by
    rw [hend]
    apply sum_le_sum
    intro v hv
    by_cases hvs : v ≤ s
    · have hvt : v < t := lt_of_le_of_lt hvs hst
      simp [hvs, hvt, hcs]
    · simp [hvs]
  refine ⟨σ, ?_, ?_, ?_⟩
  · intro k u
    apply card_le_one.mpr
    intro s hs t ht
    obtain ⟨-, hsk, hss, hse⟩ := mem_filter.mp hs
    obtain ⟨-, htk, hts, hte⟩ := mem_filter.mp ht
    rcases lt_trichotomy s t with h | h | h
    · have := before s t (hsk.trans htk.symm) h
      omega
    · exact h
    · have := before t s (htk.trans hsk.symm) h
      omega
  · intro t
    rw [hend]
    exact sum_le_sum (fun s _ => by split <;> simp)
  · intro k
    have he (t : Fin n) : (if c t = k then (σ t + l t) * l t else 0) =
        prefixLoad (fun s => if c s = k then l s else 0) t * (if c t = k then l t else 0) := by
      by_cases ht : c t = k
      · simp only [ht, ite_true, hend]
      · simp [ht]
    simpa only [← he, ite_pow, Nat.zero_pow (by decide : 0 < 2)] using
      prefix_square (fun t => if c t = k then l t else 0)

private theorem balanced_schedule {n m : ℕ} (l : Fin n → ℕ) (c : Fin n → Fin m)
    (S : ℕ) (hc : ∀ k, (∑ t, if c t = k then l t else 0) = S) :
    ∃ σ : Fin n → ℕ,
      (∀ u, (univ.filter (fun t => σ t ≤ u ∧ u < σ t + l t)).card ≤ m) ∧
      2 * (∑ t, (σ t + l t) * l t) = m * S ^ 2 + ∑ t, l t ^ 2 := by
  classical
  obtain ⟨σ, hr, he, hk⟩ := serial_assignment l c
  refine ⟨σ, ?_, ?_⟩
  · intro u
    have cut : (univ.filter (fun t => σ t ≤ u ∧ u < σ t + l t)).card =
        ∑ k : Fin m, (univ.filter (fun t => c t = k ∧ σ t ≤ u ∧ u < σ t + l t)).card := by
      simp only [card_eq_sum_ones, sum_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro t ht
      by_cases h : σ t ≤ u ∧ u < σ t + l t <;> simp [h]
    rw [cut]
    simpa using sum_le_sum (fun k (_ : k ∈ (univ : Finset (Fin m))) => hr k u)
  · have h := sum_congr (s₁ := (univ : Finset (Fin m))) rfl (fun k _ => hk k)
    simp only [hc, sum_add_distrib, ← mul_sum] at h
    rw [sum_comm, sum_comm (f := fun k t => if c t = k then l t ^ 2 else 0)] at h
    simpa using h

private theorem diagonal_balance (m : ℕ) (hm : 0 < m) (ls : List ℕ) (S K : ℕ)
    (hp : ∀ p ∈ ls, 0 < p) (hl : ls.sum = m * S)
    (hk : 2 * K = m * S ^ 2 + (ls.map (· ^ 2)).sum) :
    PreemptiveWeightedCompletionTimeFeasible (m, ls.map (fun p => (p, p)), K) ↔
      ∃ c : Fin ls.length → Fin m, ∀ k, (∑ t, if c t = k then ls.get t else 0) = S := by
  classical
  let i : SchedulingToMinimizeWeightedCompletionTimeInstance :=
    (m, ls.map (fun p => (p, p)), K)
  change PreemptiveWeightedCompletionTimeFeasible i ↔ _
  let e : Task i ≃ Fin ls.length := finCongr (by simp [i])
  have he (t : Task i) : taskLength i t = ls.get (e t) := by
    simp [i, e, taskLength, List.get_eq_getElem]
  have hw (t : Task i) : weight i t = taskLength i t := by
    simp [weight, taskLength, i, List.get_eq_getElem]
  have hpos (t : Task i) : 0 < taskLength i t := by
    rw [he]
    exact hp _ (List.get_mem ls (e t))
  have hsum : (∑ t : Task i, taskLength i t) = ls.sum := by
    simp_rw [he]
    rw [e.sum_comp (fun t => ls.get t)]
    exact Fin.sum_univ_getElem ls
  have hsq : (∑ t : Task i, taskLength i t ^ 2) = (ls.map (· ^ 2)).sum := by
    simp_rw [he]
    rw [e.sum_comp (fun t => ls.get t ^ 2), ← Fin.sum_ofFn]
    simp only [List.get_eq_getElem]
    rw [List.ofFn_getElem_eq_map ls (fun a => a ^ 2)]
  constructor
  · intro hf
    obtain ⟨σ, hr, hend⟩ := tight_schedule i S hpos hw (hsum.trans hl)
      (by simpa only [i, hsq] using hk) hf
    obtain ⟨c, hc⟩ := balanced_assignment hm (taskLength i) σ S hpos hr hend (hsum.trans hl)
    refine ⟨fun t => c (e.symm t), fun k => ?_⟩
    rw [← e.sum_comp]
    simpa only [e.symm_apply_apply, ← he] using hc k
  · rintro ⟨c, hc⟩
    obtain ⟨σ, hr, hcost⟩ := balanced_schedule (taskLength i) (c ∘ e) S (by
      intro k
      simp only [Function.comp_apply, he]
      rw [e.sum_comp (fun t => if c t = k then ls.get t else 0)]
      exact hc k)
    refine ⟨fun t => [(σ t, taskLength i t)], ?_, ?_, ?_⟩
    · intro t
      simp [hpos]
    · intro u
      have hcount (t : Task i) : [(σ t, taskLength i t)].countP
          (fun p => p.1 ≤ u ∧ u < p.1 + p.2) =
          if σ t ≤ u ∧ u < σ t + taskLength i t then 1 else 0 := by simp
      change (∑ t, [(σ t, taskLength i t)].countP
        (fun p => p.1 ≤ u ∧ u < p.1 + p.2)) ≤ m
      simp_rw [hcount]
      simpa only [card_eq_sum_ones, sum_filter] using hr u
    · simp only [completionTime, List.getLast?_singleton, Option.map_some, Option.getD_some]
      simp_rw [hw]
      change (∑ t : Task i, (σ t + taskLength i t) * taskLength i t) ≤ K
      rw [hsq] at hcost
      have hcost' := hcost.trans hk.symm
      have cancel (a b : ℕ) (h : 2 * a = 2 * b) : a ≤ b := by omega
      exact cancel _ _ hcost'

private def positiveEntries (xs : List ℕ) : List ℕ := xs.filter (fun a => a ≠ 0)

private theorem positiveEntries_sum (xs : List ℕ) : (positiveEntries xs).sum = xs.sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases ha : a = 0 <;> simp [positiveEntries, ha, positiveEntries] at ih ⊢ <;> omega

private theorem positiveEntries_squares (xs : List ℕ) :
    (xs.map (· ^ 2)).sum = ((positiveEntries xs).map (· ^ 2)).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases ha : a = 0 <;> simpa [positiveEntries, ha] using ih

private theorem positiveEntries_partition (xs : List ℕ) :
    Partition.PartitionFeasible (positiveEntries xs) ↔ Partition.PartitionFeasible xs := by
  constructor
  · rintro ⟨ys, hy, he⟩
    exact ⟨ys, hy.trans List.filter_sublist, he.trans (positiveEntries_sum xs)⟩
  · rintro ⟨ys, hy, he⟩
    refine ⟨positiveEntries ys, hy.filter _, ?_⟩
    rw [positiveEntries_sum, positiveEntries_sum, he]

private theorem partition_positions (xs : List ℕ) :
    Partition.PartitionFeasible xs ↔
      ∃ A : Finset (Fin xs.length), (∑ t ∈ A, 2 * xs.get t) = xs.sum := by
  rw [Partition.feasible_iff_doubled_sublist]
  have hmap : (List.finRange xs.length).map (fun t => 2 * xs.get t) = xs.map (2 * ·) := by
    rw [← List.ofFn_eq_map]
    simp [List.ofFn_getElem_eq_map, List.get_eq_getElem]
  have h := List.exists_sublist_map_sum_eq_iff (List.finRange xs.length)
    (List.nodup_finRange _) (fun t => 2 * xs.get t) xs.sum
  simpa only [hmap, mul_comm _ 2, List.mem_finRange, implies_true, forall_const, true_and] using h

private def appendIndex (xs ys : List ℕ) :
    Fin (xs.length + ys.length) ≃ Fin (xs ++ ys).length := finCongr (by simp)

private theorem append_load {m : ℕ} (xs ys : List ℕ)
    (c : Fin (xs ++ ys).length → Fin m) (k : Fin m) :
    (∑ t, if c t = k then (xs ++ ys).get t else 0) =
      (∑ t : Fin xs.length,
        if c (appendIndex xs ys (t.castAdd ys.length)) = k then xs.get t else 0) +
      ∑ t : Fin ys.length,
        if c (appendIndex xs ys (t.natAdd xs.length)) = k then ys.get t else 0 := by
  rw [← (appendIndex xs ys).sum_comp, Fin.sum_univ_add]
  congr 1 <;> apply sum_congr rfl <;> intro t ht <;>
    simp [appendIndex, List.get_eq_getElem]

private def lengths (m : ℕ) (xs : List ℕ) : List ℕ :=
  List.replicate (m - 2) xs.sum ++ (positiveEntries xs).map (2 * ·)

private theorem lengths_sum (m : ℕ) (hm : 2 ≤ m) (xs : List ℕ) :
    (lengths m xs).sum = m * xs.sum := by
  have h : ((positiveEntries xs).map (2 * ·)).sum = 2 * (positiveEntries xs).sum := by
    simpa using List.sum_map_mul_left (positiveEntries xs) id 2
  simp only [lengths, List.sum_append, List.sum_replicate, smul_eq_mul, h,
    positiveEntries_sum xs]
  rw [← Nat.add_mul, Nat.sub_add_cancel hm]

private theorem padding_labels (m S : ℕ) (hm : 2 ≤ m) :
    ∃ c : Fin (List.replicate (m - 2) S).length → Fin m, ∀ k,
      (∑ t, if c t = k then (List.replicate (m - 2) S).get t else 0) =
        if 2 ≤ k.val then S else 0 := by
  let c : Fin (List.replicate (m - 2) S).length → Fin m := fun t =>
    ⟨t.val + 2, by have := t.isLt; simp only [List.length_replicate] at this; omega⟩
  refine ⟨c, fun k => ?_⟩
  by_cases hk : 2 ≤ k.val
  · let j : Fin (List.replicate (m - 2) S).length := ⟨k.val - 2, by simp; omega⟩
    have he (t) : c t = k ↔ t = j := by simp only [c, Fin.ext_iff, j]; omega
    simp [he, hk]
  · have he (t) : c t ≠ k := by
      intro he
      have hv : t.val + 2 = k.val := congrArg Fin.val he
      omega
    simp [he, hk]

private theorem lengths_balance (m : ℕ) (hm : 2 ≤ m) (xs : List ℕ) :
    (∃ c : Fin (lengths m xs).length → Fin m, ∀ k,
      (∑ t, if c t = k then (lengths m xs).get t else 0) = xs.sum) ↔
      Partition.PartitionFeasible xs := by
  classical
  let ps := positiveEntries xs
  let ys := ps.map (2 * ·)
  let pad := List.replicate (m - 2) xs.sum
  let e : Fin ys.length ≃ Fin ps.length := finCongr (List.length_map ..)
  have hg (t : Fin ys.length) : ys.get t = 2 * ps.get (e t) := by
    simp [ys, e, List.get_eq_getElem]
  have hp : ps.sum = xs.sum := positiveEntries_sum xs
  change (∃ c : Fin (pad ++ ys).length → Fin m, ∀ k,
    (∑ t, if c t = k then (pad ++ ys).get t else 0) = xs.sum) ↔
      Partition.PartitionFeasible xs
  constructor
  · rintro ⟨c, hc⟩
    let cp := fun t : Fin pad.length => c (appendIndex pad ys (t.castAdd ys.length))
    obtain ⟨k, hk⟩ : ∃ k : Fin m, k ∉ (univ : Finset (Fin pad.length)).image cp := by
      by_contra! h
      have hu : (univ : Finset (Fin m)) ⊆ univ.image cp := fun k _ => h k
      have hcard := (card_le_card hu).trans card_image_le
      simp only [card_univ, Fintype.card_fin, pad, List.length_replicate] at hcard
      omega
    let co := fun t : Fin ys.length => c (appendIndex pad ys (t.natAdd pad.length))
    have hcp (t) : cp t ≠ k := fun h => hk (mem_image.mpr ⟨t, mem_univ t, h⟩)
    have ho : (∑ t, if co t = k then ys.get t else 0) = xs.sum := by
      have h := hc k
      change (∑ t, if c t = k then (pad ++ ys).get t else 0) = xs.sum at h
      rw [append_load] at h
      change ((∑ t : Fin pad.length, if cp t = k then pad.get t else 0) +
        ∑ t : Fin ys.length, if co t = k then ys.get t else 0) = xs.sum at h
      simpa only [hcp, ite_false, sum_const_zero, zero_add] using h
    have ho' : (∑ t : Fin ps.length, if co (e.symm t) = k then 2 * ps.get t else 0) =
        xs.sum := by
      rw [← e.sum_comp]
      simpa only [e.symm_apply_apply, ← hg] using ho
    apply (positiveEntries_partition xs).mp
    apply (partition_positions ps).mpr
    refine ⟨univ.filter (fun t => co (e.symm t) = k), ?_⟩
    rw [sum_filter, hp]
    exact ho'
  · intro hf
    obtain ⟨A, ha⟩ := (partition_positions ps).mp ((positiveEntries_partition xs).mpr hf)
    rw [hp] at ha
    let co : Fin ys.length → Fin m := fun t =>
      ⟨if e t ∈ A then 0 else 1, by split <;> omega⟩
    have htotal : (∑ t : Fin ps.length, 2 * ps.get t) = 2 * xs.sum := by
      rw [← mul_sum, show (∑ t, ps.get t) = ps.sum from Fin.sum_univ_getElem ps, hp]
    have ha' : (∑ t : Fin ps.length, if t ∈ A then 2 * ps.get t else 0) = xs.sum := by
      rw [← sum_filter, filter_mem_eq_inter, univ_inter]
      exact ha
    have hb' : (∑ t : Fin ps.length, if t ∈ A then 0 else 2 * ps.get t) = xs.sum := by
      have h : (∑ t : Fin ps.length, if t ∈ A then 2 * ps.get t else 0) +
          (∑ t : Fin ps.length, if t ∈ A then 0 else 2 * ps.get t) = 2 * xs.sum := by
        rw [← sum_add_distrib, ← htotal]
        apply sum_congr rfl
        intro t ht
        split <;> simp
      omega
    have hoc (k : Fin m) : (∑ t, if co t = k then ys.get t else 0) =
        if k.val < 2 then xs.sum else 0 := by
      simp only [hg, co, Fin.ext_iff]
      rw [e.sum_comp (fun t : Fin ps.length =>
        if (if t ∈ A then 0 else 1) = k.val then 2 * ps.get t else 0)]
      by_cases h0 : k.val = 0
      · simpa [h0] using ha'
      · by_cases h1 : k.val = 1
        · simpa [h1] using hb'
        · have hk : ¬ k.val < 2 := by omega
          have hn (t : Fin ps.length) : (if t ∈ A then 0 else 1) ≠ k.val := by
            split <;> omega
          simp [hn, hk]
    obtain ⟨cp, hpc⟩ := padding_labels m xs.sum hm
    let c : Fin (pad ++ ys).length → Fin m :=
      Fin.append cp co ∘ (appendIndex pad ys).symm
    refine ⟨c, fun k => ?_⟩
    rw [append_load]
    simp only [c, Function.comp_apply, Equiv.symm_apply_apply]
    have hleft (t : Fin pad.length) : Fin.append cp co (t.castAdd ys.length) = cp t := by
      have ht : t.val < m - 2 := by
        simpa only [pad, List.length_replicate] using t.isLt
      simp [Fin.append, Fin.addCases, ht]
    have hright (t : Fin ys.length) : Fin.append cp co (t.natAdd pad.length) = co t := by
      simp [Fin.append, Fin.addCases, pad, Fin.subNat]
    simp only [hleft, hright]
    rw [hpc, hoc]
    split <;> split <;> omega

private def target (m : ℕ) (xs : List ℕ) : SchedulingToMinimizeWeightedCompletionTimeInstance :=
  if xs.sum = 0 then (m, [], 1) else
    (m, (lengths m xs).map (fun p => (p, p)),
      (m - 1) * xs.sum ^ 2 + 2 * ((positiveEntries xs).map (· ^ 2)).sum)

private theorem target_correct (m : ℕ) (hm : 2 ≤ m) (xs : List ℕ) :
    ParallelFixedMachinesWeightedCompletionTime.WellFormed m (target m xs) ∧
      (PreemptiveWeightedCompletionTimeFeasible (target m xs) ↔
        Partition.PartitionFeasible xs) := by
  by_cases hz : xs.sum = 0
  · have hf : Partition.PartitionFeasible xs := ⟨[], List.nil_sublist xs, by simp [hz]⟩
    simp only [target, hz, ite_true]
    constructor
    · simp [ParallelFixedMachinesWeightedCompletionTime.WellFormed,
        SchedulingToMinimizeWeightedCompletionTime.WellFormed]
      omega
    · simp only [hf, iff_true]
      refine ⟨fun t => t.elim0, ?_, ?_, ?_⟩
      · intro t
        exact t.elim0
      · simp [runningPieces]
      · simp
  · have hs : 0 < xs.sum := Nat.pos_of_ne_zero hz
    have hp : ∀ p ∈ lengths m xs, 0 < p := by
      intro p h
      rcases List.mem_append.mp h with h | h
      · have he := (List.mem_replicate.mp h).2
        simpa only [he] using hs
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
        have hna : a ≠ 0 := by simpa using (List.mem_filter.mp ha).2
        omega
    have hq : ((lengths m xs).map (· ^ 2)).sum =
        (m - 2) * xs.sum ^ 2 + 4 * ((positiveEntries xs).map (· ^ 2)).sum := by
      simp only [lengths, List.map_append, List.map_replicate, List.sum_append,
        List.sum_replicate, smul_eq_mul, List.map_map, Function.comp_def]
      have he (a : ℕ) : (2 * a) ^ 2 = 4 * a ^ 2 := by ring
      simp only [he]
      congr 1
      simpa only [List.map_map, Function.comp_def] using
        List.sum_map_mul_left (positiveEntries xs) (fun a => a ^ 2) 4
    have hk : 2 * ((m - 1) * xs.sum ^ 2 + 2 * ((positiveEntries xs).map (· ^ 2)).sum) =
        m * xs.sum ^ 2 + ((lengths m xs).map (· ^ 2)).sum := by
      rw [hq]
      have : 2 * (m - 1) = m + (m - 2) := by omega
      nlinarith
    simp only [target, hz, ite_false]
    refine ⟨?_, ?_⟩
    · have hm1 : 0 < m - 1 := by omega
      refine ⟨⟨by omega, ?_, by positivity⟩, rfl⟩
      intro p h
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
      exact ⟨hp a ha, hp a ha⟩
    · exact (diagonal_balance m (by omega) _ _ _ hp (lengths_sum m hm xs) hk).trans
        (lengths_balance m hm xs)

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyLengthLe)
open Computability (encodeNat decodeNat)
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons bitEncode_eq_flatMap)

@[simp] private theorem code_product {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) : bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl

private abbrev Word := List Bool

private theorem word_id : IsPolyTime (id : Word → Word) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

@[simp] private theorem first_delimit (p : Word) : firstFrame (delimit p) = p := by
  simpa only [List.append_nil] using firstFrame_delimit p []

@[simp] private theorem after_delimit (p : Word) : afterFrame (delimit p) = [] := by
  simpa only [List.append_nil] using afterFrame_delimit p []

private def reserve (r a : Word) : Word := delimit (delimit (delimit r)) ++ a

private def pending (s : Word) : Word := firstFrame (firstFrame (firstFrame s))

@[simp] private theorem pending_reserve (r a : Word) : pending (reserve r a) = r := by
  simp [pending, reserve]

private theorem emit_words (chunk : Word → Word) (hc : IsPolyTime chunk)
    (hb : ∀ a, (chunk (encodeNat a)).length ≤ 16 * (encodeNat a).length + 8) :
    ∃ f : Word → Word, IsPolyTime f ∧
      ∀ xs : List ℕ, f (bitEncode xs) = xs.flatMap (fun a => chunk (encodeNat a)) := by
  let output (s : Word) := reserve (afterFrame (pending s))
    (afterFrame s ++ chunk (firstFrame (pending s)))
  have hp : IsPolyTime pending := (polyFirstFrame.comp polyFirstFrame).comp polyFirstFrame
  have ho : IsPolyTime output := polyPack
    (((hp.comp polyAfterFrame).comp polyDelimit).comp polyDelimit)
    (polyAppend polyAfterFrame ((hp.comp polyFirstFrame).comp hc))
  have hg : IsPolyTime (fun s => decide ((output s).length ≤ s.length)) :=
    ((isPolyTime_dup.comp ho.map_fst).comp isPolyTime_swap).comp polyLengthLe
  let step (s : Word) := if (pending s).isEmpty then s else
    if decide ((output s).length ≤ s.length) then output s else s
  have hs : IsPolyTime step := polyIte (hp.comp polyIsEmpty) word_id
    (polyIte hg ho word_id)
  have hlen (s : Word) : (step s).length ≤ s.length := by
    simp only [step, decide_eq_true_eq]
    split
    · exact le_rfl
    · split
      · assumption
      · exact le_rfl
  have hi := hs.iterate 0 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := hlen s
    omega)
  have hinit : IsPolyTime (fun r => reserve r []) :=
    polyPack ((word_id.comp polyDelimit).comp polyDelimit) (polyConst [])
  have hrun : ∀ (xs : List ℕ) (a : Word) (k : ℕ), xs.length ≤ k →
      afterFrame (step^[k] (reserve (bitEncode xs) a)) =
        a ++ xs.flatMap (fun a => chunk (encodeNat a)) := by
    intro xs
    induction xs with
    | nil =>
      intro a k hk
      have hf : step (reserve (bitEncode ([] : List ℕ)) a) =
          reserve (bitEncode ([] : List ℕ)) a := by
        simp [step, pending_reserve, bitEncode_eq_flatMap]
      rw [Function.iterate_fixed hf]
      simp [reserve]
    | cons b xs ih =>
      intro a k hk
      cases k with
      | zero => simp at hk
      | succ k =>
        have henc : bitEncode (b :: xs) = delimit (encodeNat b) ++ bitEncode xs := rfl
        have he : output (reserve (bitEncode (b :: xs)) a) =
            reserve (bitEncode xs) (a ++ chunk (encodeNat b)) := by
          simp [output, pending, reserve, henc]
        have hl : (output (reserve (bitEncode (b :: xs)) a)).length ≤
            (reserve (bitEncode (b :: xs)) a).length := by
          rw [he]
          simp only [reserve, henc, List.length_append, length_delimit]
          have := hb b
          omega
        have ht : step (reserve (bitEncode (b :: xs)) a) =
            reserve (bitEncode xs) (a ++ chunk (encodeNat b)) := by
          have hn : (bitEncode (b :: xs)).isEmpty = false := by
            rw [henc]
            cases encodeNat b <;> rfl
          simp only [step, pending_reserve, hn, Bool.false_eq_true, ite_false,
            decide_eq_true_eq]
          rw [ite_eq_left hl, he]
        rw [Function.iterate_succ_apply, ht, ih _ k (by simpa using hk)]
        simp [List.append_assoc]
  refine ⟨_, (hinit.comp hi).comp polyAfterFrame, fun xs => ?_⟩
  have hb' : xs.length ≤ (bitEncode xs).length := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      change xs.length + 1 ≤ (delimit (encodeNat a) ++ bitEncode xs).length
      simp only [List.length_append, length_delimit]
      omega
  exact (hrun xs [] ((bitEncode (reserve (bitEncode xs) [])).length + 1) (by
    simp only [length_bitEncode_bits, reserve, List.length_append, length_delimit]
    omega)).trans (List.nil_append _)

private theorem repeat_words (n : ℕ) {f : Word → Word} (hf : IsPolyTime f) :
    IsPolyTime (fun s => (List.replicate n (f s)).flatten) := by
  induction n with
  | zero => exact polyConst []
  | succ n ih => simpa only [List.replicate_succ, List.flatten_cons] using polyAppend hf ih

private theorem target_machine (m : ℕ) : ∃ f : Word → Word, IsPolyTime f ∧
    ∀ xs : List ℕ, f (bitEncode xs) = bitEncode (target m xs) := by
  let double (s : Word) := encodeNat (decodeNat s + decodeNat s)
  have hd : IsPolyTime double := polyEncodeAdd word_id word_id
  let job (s : Word) := if decodeNat s = 0 then [] else delimit (delimit (double s) ++ double s)
  have hj : IsPolyTime job := by
    have hzero : decodeNat ([] : Word) = 0 := rfl
    simpa only [job, Function.comp_def, id_eq, hzero, decide_eq_true_eq] using
      polyIte (polyNatEq word_id (polyConst [])) (polyConst [])
      ((polyPack hd hd).comp polyDelimit)
  obtain ⟨jobs, hJobs, eJobs⟩ := emit_words job hj (by
    intro a
    have hsize : (2 * a).size ≤ a.size + 1 := by
      rw [Nat.size_le, pow_succ]
      have := Nat.lt_size_self a
      omega
    simp only [job, double, Computability.decode_encodeNat, ← two_mul]
    split
    · simp
    · rename_i ha
      have hpos : 1 ≤ a.size := by
        have h : a.size ≠ 0 := fun h => ha (Nat.size_eq_zero.mp h)
        omega
      simp only [List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat]
      omega)
  let square (s : Word) := encodeNat (decodeNat s * decodeNat s)
  have hsq : IsPolyTime square := polyEncodeMul word_id word_id
  obtain ⟨squares, hSquares, eSquares⟩ := emit_words (fun s => delimit (square s))
    (hsq.comp polyDelimit) (by
      intro a
      have hsize : (a * a).size ≤ 2 * a.size := by
        rw [Nat.size_le, two_mul, pow_add]
        exact Nat.mul_self_lt_mul_self (Nat.lt_size_self a)
      simp only [square, Computability.decode_encodeNat, length_delimit,
        BinaryNatEncoding.length_encodeNat]
      omega)
  have ej (xs : List ℕ) : jobs (bitEncode xs) =
      bitEncode ((positiveEntries xs).map (fun a => (2 * a, 2 * a))) := by
    rw [eJobs]
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      by_cases ha : a = 0 <;>
        simpa [positiveEntries, job, double, ha, Computability.decode_encodeNat, two_mul,
          bitEncode_eq_flatMap, List.flatMap_map, BinaryNatEncoding.bitEncode_nat] using ih
  have eq (xs : List ℕ) : squares (bitEncode xs) = bitEncode (xs.map (· ^ 2)) := by
    rw [eSquares, bitEncode_eq_flatMap]
    simp only [List.flatMap_map, square, Computability.decode_encodeNat,
      BinaryNatEncoding.bitEncode_nat, pow_two]
  let sumWord := Partition.reduceToSubsetSum ∘ id
  have hsum : IsPolyTime (fun s => firstFrame (sumWord s)) :=
    Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyFirstFrame
  have esum (xs : List ℕ) : firstFrame (sumWord (bitEncode xs)) = encodeNat xs.sum := by
    simp [sumWord, Partition.reduceToSubsetSum, Cslib.Complexity.Karp.encodeSS]
  have hQ := hSquares.comp hsum
  have hS2 := polyEncodeMul hsum hsum
  have hK := polyEncodeAdd (polyEncodeMul (polyConst (encodeNat (m - 1))) hS2)
    (polyEncodeAdd hQ hQ)
  have hpad := repeat_words (m - 2) ((polyPack hsum hsum).comp polyDelimit)
  have hbody := polyAppend hpad hJobs
  let result := fun s => delimit (encodeNat m) ++
    (delimit (((List.replicate (m - 2)
      (delimit (delimit (firstFrame (sumWord s)) ++ firstFrame (sumWord s)))).flatten) ++ jobs s) ++
      encodeNat ((m - 1) * (decodeNat (firstFrame (sumWord s))) ^ 2 +
        (decodeNat (firstFrame (sumWord (squares s)))) +
          (decodeNat (firstFrame (sumWord (squares s))))))
  have hresult : IsPolyTime result := by
    simpa only [result, Function.comp_def, Computability.decode_encodeNat, pow_two,
      Nat.add_assoc] using polyPack (polyConst (encodeNat m)) (polyPack hbody hK)
  refine ⟨_, polyIte (hsum.comp polyIsEmpty) (polyConst (bitEncode (m, ([] : List (ℕ × ℕ)), 1)))
    hresult, fun xs => ?_⟩
  have hz : (encodeNat xs.sum).isEmpty = true ↔ xs.sum = 0 := by
    rw [List.isEmpty_iff, ← List.length_eq_zero_iff, BinaryNatEncoding.length_encodeNat,
      Nat.size_eq_zero]
  simp only [Function.comp_apply, esum, hz, eq, ej, result, target]
  split
  · rfl
  · have hq := positiveEntries_squares xs
    simp only [Computability.decode_encodeNat, hq]
    simp only [lengths, List.map_append, List.map_replicate, List.map_map, Function.comp_def,
      code_product, BinaryNatEncoding.bitEncode_nat, bitEncode_eq_flatMap, List.flatMap_def,
      List.map_append, List.map_replicate, List.map_map, List.flatten_append, two_mul,
      Nat.add_assoc]

/-- **SAT reduces to PREEMPTIVE SCHEDULING TO MINIMIZE WEIGHTED COMPLETION TIME for every fixed
number `m ≥ 2` of processors (`Pm|pmtn|Σw_iC_i`).** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: McNaughton (1959); Lenstra, Rinnooy Kan and Brucker (1977),
Theorems 3(b) and 1(c); Garey and Johnson (1979), [SS13], comment. -/
public theorem satDec_polyManyOneRed_preemptiveParallelFixedMachinesWeightedCompletionTime
    (m : ℕ) (hm : 2 ≤ m) :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec (preemptiveParallelFixedMachinesWeightedCompletionTimeDec m)
    := by
  classical
  obtain ⟨g, hg, eg⟩ := Cslib.Complexity.Karp.subsetSumDec_npHard _
    Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP
  obtain ⟨f, hf, ef⟩ := target_machine m
  refine ⟨_, (hg.comp Partition.HardnessMachine.isPolyTime_reduceFromSubsetSum).comp hf,
    fun x => ?_⟩
  have hx : ∃ xs : List ℕ, Partition.reduceFromSubsetSum (g x) = bitEncode xs := by
    unfold Partition.reduceFromSubsetSum
    split <;> exact ⟨_, rfl⟩
  obtain ⟨xs, hx⟩ := hx
  rw [eg, Partition.reduceFromSubsetSum_correct, Function.comp_apply, Function.comp_apply,
    hx, ef, Bool.eq_iff_iff, Partition.partitionDec_bitEncode]
  simp [preemptiveParallelFixedMachinesWeightedCompletionTimeDec, (target_correct m hm xs).1,
    (target_correct m hm xs).2]

end MetaMathlibExt.Complexity.NPComplete.PreemptiveParallelFixedMachinesWeightedCompletionTime
