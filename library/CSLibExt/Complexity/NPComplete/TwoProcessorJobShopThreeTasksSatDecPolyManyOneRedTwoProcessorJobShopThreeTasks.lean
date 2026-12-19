/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TwoProcessorJobShopThreeTasksDefs
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.Karp.VetoManipulationMembershipMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# SAT reduces to two-processor job-shop scheduling with at most three tasks per job

This module proves `satDec_polyManyOneRed_twoProcessorJobShopThreeTasks`.
A three-task separator leaves two equal windows on processor one. Balanced item jobs
fill these windows, and binary framing preserves polynomial time on every input string.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorJobShopThreeTasks

section Helpers

open JobShopScheduling

/-- The three-task separator and one processor-one job per item, with deadline `3 * b`. -/
private def gadget (as : List ℕ) (b : ℕ) : JobShopSchedulingInstance :=
  (2, [(b, 2), (b, 1), (b, 2)] :: as.map (fun a => [(a, 1)]), 3 * b)

private theorem gadget_wellFormed (as : List ℕ) {b : ℕ} (hb : 0 < b) :
    WellFormed (gadget as b) := by
  suffices h : ∀ (a p : ℕ),
      (a = b ∧ p = 2) ∨ (a = b ∧ p = 1) ∨ (a = b ∧ p = 2) → 1 ≤ p ∧ p ≤ 2 by
    simpa [WellFormed, JobShopScheduling.WellFormed, gadget, List.isChain_cons_cons, hb] using h
  rintro a p (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> omega

private def separator (as : List ℕ) (b : ℕ) (k : Fin 3) : Task (gadget as b) :=
  ⟨⟨0, by simp [gadget]⟩, k⟩

private theorem separator_length (as : List ℕ) (b : ℕ) (k : Fin 3) :
    taskLength (gadget as b) (separator as b k) = b := by
  rcases k with ⟨k, hk⟩
  interval_cases k <;> rfl

private theorem separator_processor (as : List ℕ) (b : ℕ) (k : Fin 3) :
    taskProcessor (gadget as b) (separator as b k) = if k.val = 1 then 1 else 2 := by
  rcases k with ⟨k, hk⟩
  interval_cases k <;> rfl

private def item (as : List ℕ) (b : ℕ) (j : Fin as.length) : Task (gadget as b) :=
  ⟨⟨j.val + 1, by simp [gadget]⟩,
    ⟨0, by simp [gadget, List.get_eq_getElem]⟩⟩

private theorem item_length (as : List ℕ) (b : ℕ) (j : Fin as.length) :
    taskLength (gadget as b) (item as b j) = as.get j := by
  simp [taskLength, item, gadget, List.get_eq_getElem]

private theorem item_processor (as : List ℕ) (b : ℕ) (j : Fin as.length) :
    taskProcessor (gadget as b) (item as b j) = 1 := by
  simp [taskProcessor, item, gadget, List.get_eq_getElem]

private theorem separator_forced (as : List ℕ) (b : ℕ)
    (σ : Task (gadget as b) → ℕ)
    (hchain : ∀ j (k k' : Fin ((gadget as b).2.1.get j).length), k'.val = k.val + 1 →
      σ ⟨j, k⟩ + taskLength (gadget as b) ⟨j, k⟩ ≤ σ ⟨j, k'⟩)
    (hdeadline : ∀ j (k : Fin ((gadget as b).2.1.get j).length),
      k.val + 1 = ((gadget as b).2.1.get j).length →
        σ ⟨j, k⟩ + taskLength (gadget as b) ⟨j, k⟩ ≤ (gadget as b).2.2) :
    σ (separator as b 0) = 0 ∧ σ (separator as b 1) = b ∧
      σ (separator as b 2) = 2 * b := by
  have h01 := hchain (separator as b 0).1 (separator as b 0).2 (separator as b 1).2 rfl
  have h12 := hchain (separator as b 1).1 (separator as b 1).2 (separator as b 2).2 rfl
  have h2 := hdeadline (separator as b 2).1 (separator as b 2).2 rfl
  change σ (separator as b 0) + b ≤ σ (separator as b 1) at h01
  change σ (separator as b 1) + b ≤ σ (separator as b 2) at h12
  change σ (separator as b 2) + b ≤ 3 * b at h2
  omega

private theorem interval_capacity {idx : Finset ℕ} {t a : ℕ → ℕ} {lo hi : ℕ}
    (hlo : ∀ j ∈ idx, lo ≤ t j) (hhi : ∀ j ∈ idx, t j + a j ≤ hi)
    (hsep : ∀ j ∈ idx, ∀ k ∈ idx, j ≠ k →
      t j + a j ≤ t k ∨ t k + a k ≤ t j) :
    idx.sum a ≤ hi - lo := by
  let slots (j : ℕ) := Finset.Ico (t j) (t j + a j)
  have hd : (idx : Set ℕ).PairwiseDisjoint slots := by
    intro j hj k hk hne
    apply Finset.disjoint_left.mpr
    intro z hz hzk
    have hz' := Finset.mem_Ico.mp hz
    have hzk' := Finset.mem_Ico.mp hzk
    rcases hsep j hj k hk hne with h | h <;> omega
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

private theorem gadget_backward {as : List ℕ} {b : ℕ} (hsum : as.sum = 2 * b)
    (h : JobShopSchedulingFeasible (gadget as b)) :
    ∃ s : List ℕ, s.Sublist as ∧ s.sum = b := by
  classical
  obtain ⟨σ, hinj, hmachine, hchain, hdeadline⟩ := h
  have hb := separator_forced as b σ hchain hdeadline
  let t (j : ℕ) := if hj : j < as.length then σ (item as b ⟨j, hj⟩) else 0
  let a (j : ℕ) := as.getD j 0
  have ht (j : ℕ) (hj : j < as.length) : t j = σ (item as b ⟨j, hj⟩) := by
    simp [t, hj]
  have ha (j : ℕ) (hj : j < as.length) :
      a j = taskLength (gadget as b) (item as b ⟨j, hj⟩) := by
    rw [item_length]
    simp [a, List.get_eq_getElem, List.getD_eq_getElem?_getD, hj]
  have hsplit (j : ℕ) (hj : j < as.length) :
      t j + a j ≤ b ∨ 2 * b ≤ t j := by
    let it := item as b ⟨j, hj⟩
    have hp : taskProcessor (gadget as b) it =
        taskProcessor (gadget as b) (separator as b 1) := item_processor as b ⟨j, hj⟩
    have hne : it ≠ separator as b 1 := by
      intro he
      have hv := congrArg (fun t => t.1.val) he
      change j + 1 = 0 at hv
      omega
    have hneq : σ it ≠ σ (separator as b 1) := fun he => hne (hinj _ _ hp he)
    rcases lt_or_gt_of_ne hneq with hlt | hgt
    · have hs := hmachine (separator as b 1) it hp.symm hlt
      rw [hb.2.1] at hs
      left
      rw [ht j hj, ha j hj]
      exact hs
    · have hs := hmachine it (separator as b 1) hp hgt
      rw [hb.2.1, separator_length] at hs
      right
      rw [ht j hj]
      dsimp [it] at hs
      omega
  have hfinish (j : ℕ) (hj : j < as.length) : t j + a j ≤ 3 * b := by
    have hd := hdeadline (item as b ⟨j, hj⟩).1 (item as b ⟨j, hj⟩).2 (by
      simp [item, gadget, List.get_eq_getElem])
    rw [ht j hj, ha j hj]
    exact hd
  have hsep (j : ℕ) (hj : j < as.length) (k : ℕ) (hk : k < as.length) (hne : j ≠ k) :
      t j + a j ≤ t k ∨ t k + a k ≤ t j := by
    have hp : taskProcessor (gadget as b) (item as b ⟨j, hj⟩) =
        taskProcessor (gadget as b) (item as b ⟨k, hk⟩) := by
      rw [item_processor, item_processor]
    have hneq : σ (item as b ⟨j, hj⟩) ≠ σ (item as b ⟨k, hk⟩) := by
      intro he
      have hv := congrArg (fun t => t.1.val) (hinj _ _ hp he)
      change j + 1 = k + 1 at hv
      omega
    rcases lt_or_gt_of_ne hneq with hlt | hgt
    · have hs := hmachine (item as b ⟨k, hk⟩) (item as b ⟨j, hj⟩) hp.symm hlt
      left
      rw [ht j hj, ha j hj, ht k hk]
      exact hs
    · have hs := hmachine (item as b ⟨j, hj⟩) (item as b ⟨k, hk⟩) hp hgt
      right
      rw [ht k hk, ha k hk, ht j hj]
      exact hs
  let before (j : ℕ) := t j + a j ≤ b
  let all := Finset.range as.length
  let left := all.filter before
  let right := all.filter (fun j => ¬before j)
  have hl j (hj : j ∈ left) : j < as.length ∧ before j := by
    simpa [left, all] using hj
  have hr j (hj : j ∈ right) : j < as.length ∧ ¬before j := by
    simpa [right, all] using hj
  have hls : left.sum a ≤ b := by
    simpa using interval_capacity (idx := left) (lo := 0) (hi := b)
      (fun _ _ => Nat.zero_le _) (fun j hj => (hl j hj).2)
      (fun j hj k hk => hsep j (hl j hj).1 k (hl k hk).1)
  have hrs : right.sum a ≤ b := by
    have hc := interval_capacity (idx := right) (lo := 2 * b) (hi := 3 * b)
      (fun j hj => (hsplit j (hr j hj).1).resolve_left (hr j hj).2)
      (fun j hj => hfinish j (hr j hj).1)
      (fun j hj k hk => hsep j (hr j hj).1 k (hr k hk).1)
    omega
  have he : left.sum a + right.sum a = 2 * b := by
    rw [Finset.sum_filter_add_sum_filter_not all before a]
    exact (sum_range_getD as).trans hsum
  let picked := (List.range as.length).filter (fun j => decide (before j))
  have hset : picked.toFinset = left := by
    ext j
    simp [picked, left, all]
  have hnodup : picked.Nodup := List.nodup_range.filter _
  have hsub := (List.filter_sublist (p := fun j => decide (before j))
    (l := List.range as.length)).map a
  rw [map_range_getD as] at hsub
  refine ⟨picked.map a, hsub, ?_⟩
  rw [← List.sum_toFinset a hnodup, hset]
  omega

private theorem placeSublist {s as : List ℕ} (hs : s.Sublist as) {l r b d : ℕ}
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

private theorem task_cases (as : List ℕ) (b : ℕ) (t : Task (gadget as b)) :
    (∃ k : Fin 3, t = separator as b k) ∨
      ∃ j : Fin as.length, t = item as b j := by
  rcases t with ⟨⟨j, hj⟩, k⟩
  cases j with
  | zero => exact Or.inl ⟨k, rfl⟩
  | succ j =>
    have hj' : j < as.length := by simpa [gadget] using hj
    have hk : k = ⟨0, by simp [gadget, List.get_eq_getElem]⟩ := by
      apply Fin.ext
      have h := k.isLt
      simp [gadget, List.get_eq_getElem] at h
      omega
    subst k
    exact Or.inr ⟨⟨j, hj'⟩, rfl⟩

private theorem gadget_forward {as : List ℕ} {b : ℕ} (hb : 0 < b)
    (hpos : ∀ a ∈ as, 0 < a) (hsum : as.sum = 2 * b)
    (h : ∃ s : List ℕ, s.Sublist as ∧ s.sum = b) :
    JobShopSchedulingFeasible (gadget as b) := by
  obtain ⟨s, hs, hsb⟩ := h
  obtain ⟨times, _, hwin, hpair⟩ :=
    placeSublist hs (l := 0) (r := 2 * b) (b := b) (d := 3 * b)
      (by omega) (by omega) (by omega)
  let σ (t : Task (gadget as b)) :=
    if t.1.val = 0 then b * t.2.val else times.getD (t.1.val - 1) 0
  have hsσ (k : Fin 3) : σ (separator as b k) = b * k.val := by
    simp [σ, separator]
  have hiσ (j : Fin as.length) : σ (item as b j) = times.getD j.val 0 := by
    simp [σ, item]
  have ha (j : Fin as.length) : taskLength (gadget as b) (item as b j) = as.getD j.val 0 := by
    rw [item_length]
    simp [List.get_eq_getElem, List.getD_eq_getElem?_getD, j.isLt]
  have hap (j : Fin as.length) : 0 < as.getD j.val 0 := by
    rw [← ha, item_length]
    exact hpos _ (List.get_mem as j)
  have hsep (j k : Fin as.length) (hjk : j ≠ k) :
      times.getD j.val 0 + as.getD j.val 0 ≤ times.getD k.val 0 ∨
        times.getD k.val 0 + as.getD k.val 0 ≤ times.getD j.val 0 := by
    have hv : j.val ≠ k.val := fun he => hjk (Fin.ext he)
    rcases lt_or_gt_of_ne hv with hlt | hgt
    · exact hpair j.val j.isLt k.val k.isLt hlt
    · exact (hpair k.val k.isLt j.val j.isLt hgt).symm
  refine ⟨σ, ?_, ?_, ?_, ?_⟩
  · intro t t' hp he
    rcases task_cases as b t with ⟨k, rfl⟩ | ⟨j, rfl⟩ <;>
      rcases task_cases as b t' with ⟨k', rfl⟩ | ⟨j', rfl⟩
    · rw [hsσ, hsσ] at he
      have hk : k = k' := Fin.ext (by nlinarith)
      rw [hk]
    · rw [separator_processor, item_processor] at hp
      have hk : k.val = 1 := by by_contra hk; simp [hk] at hp
      rw [hsσ, hiσ, hk, Nat.mul_one] at he
      have hw := hwin j'.val j'.isLt
      have hpositive := hap j'
      rcases hw with hw | hw <;> omega
    · rw [item_processor, separator_processor] at hp
      have hk : k'.val = 1 := by by_contra hk; simp [hk] at hp
      rw [hiσ, hsσ, hk, Nat.mul_one] at he
      have hw := hwin j.val j.isLt
      have hpositive := hap j
      rcases hw with hw | hw <;> omega
    · by_cases hjj : j = j'
      · rw [hjj]
      · have hh := hsep j j' hjj
        rw [hiσ, hiσ] at he
        have hpositive := hap j
        have hpositive' := hap j'
        rcases hh with hh | hh <;> omega
  · intro t t' hp hlt
    rcases task_cases as b t with ⟨k, rfl⟩ | ⟨j, rfl⟩ <;>
      rcases task_cases as b t' with ⟨k', rfl⟩ | ⟨j', rfl⟩
    · rw [hsσ, hsσ, separator_length]
      rw [hsσ, hsσ] at hlt
      rcases k with ⟨k, hk⟩
      rcases k' with ⟨k', hk'⟩
      interval_cases k <;> interval_cases k' <;>
        simp only [Nat.mul_zero, Nat.mul_succ] at hlt ⊢ <;> omega
    · rw [separator_processor, item_processor] at hp
      have hk : k.val = 1 := by by_contra hk; simp [hk] at hp
      rw [hsσ, hiσ, ha, hk, Nat.mul_one]
      rw [hiσ, hsσ, hk, Nat.mul_one] at hlt
      rcases hwin j'.val j'.isLt with hw | hw <;> omega
    · rw [item_processor, separator_processor] at hp
      have hk : k'.val = 1 := by by_contra hk; simp [hk] at hp
      rw [hiσ, hsσ, separator_length, hk, Nat.mul_one]
      rw [hsσ, hiσ, hk, Nat.mul_one] at hlt
      have hpositive := hap j
      rcases hwin j.val j.isLt with hw | hw <;> omega
    · rw [hiσ, hiσ, ha]
      rw [hiσ, hiσ] at hlt
      have hjj : j' ≠ j := by rintro rfl; omega
      have hh := hsep j' j hjj
      rcases hh with hh | hh
      · exact hh
      · omega
  · intro j k k' hk
    by_cases hj : j.val = 0
    · have hj0 : j = ⟨0, by simp [gadget]⟩ := Fin.ext hj
      subst j
      change Fin 3 at k k'
      change σ (separator as b k) + taskLength (gadget as b) (separator as b k) ≤
        σ (separator as b k')
      rw [hsσ, hsσ, separator_length, hk, Nat.mul_add]
      omega
    · have hlen : ((gadget as b).2.1.get j).length = 1 := by
        rcases j with ⟨j, hj'⟩
        cases j with
        | zero => contradiction
        | succ j => simp [gadget, List.get_eq_getElem]
      have h₀ := k.isLt
      have h₁ := k'.isLt
      omega
  · intro j k hk
    rcases task_cases as b ⟨j, k⟩ with ⟨k', he⟩ | ⟨j', he⟩
    · have hlast : k'.val = 2 := by
        have h := congrArg (fun t => t.2.val + 1 = ((gadget as b).2.1.get t.1).length) he
        rw [h] at hk
        simpa [separator, gadget] using hk
      rw [he, hsσ, separator_length, hlast]
      simp [gadget]
      omega
    · rw [he, hiσ, ha]
      change times.getD j'.val 0 + as.getD j'.val 0 ≤ 3 * b
      rcases hwin j'.val j'.isLt with hw | hw <;> omega

open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan

private def positiveOnly (as : List ℕ) : List ℕ := as.filter (fun a => decide (0 < a))

private theorem positiveOnly_sum (as : List ℕ) : (positiveOnly as).sum = as.sum := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [positiveOnly] at ih
    cases a <;> simp [positiveOnly, ih]

private theorem positiveOnly_pos (as : List ℕ) : ∀ a ∈ positiveOnly as, 0 < a := by
  simp [positiveOnly]

private theorem positiveOnly_sublist (as : List ℕ) : (positiveOnly as).Sublist as :=
  List.filter_sublist

private theorem positiveOnly_balanced (as : List ℕ) (b : ℕ) :
    (∃ s : List ℕ, s.Sublist (positiveOnly as) ∧ s.sum = b) ↔
      ∃ s : List ℕ, s.Sublist as ∧ s.sum = b := by
  constructor
  · rintro ⟨s, hs, he⟩
    exact ⟨s, hs.trans (positiveOnly_sublist as), he⟩
  · rintro ⟨s, hs, he⟩
    exact ⟨positiveOnly s, hs.filter _, (positiveOnly_sum s).trans he⟩

private theorem encode_list_nil {α : Type} [BitstringEncoding α] :
    bitEncode ([] : List α) = [] := rfl

private theorem encode_list_cons {α : Type} [BitstringEncoding α] (a : α) (as : List α) :
    bitEncode (a :: as) = delimit (bitEncode a) ++ bitEncode as := rfl

private theorem encode_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) : bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl

private theorem encode_nat_list (as : List ℕ) :
    bitEncode as = as.flatMap (fun a => delimit (encodeNat a)) := by
  change ((as.map encodeNat).map delimit).flatten = _
  rw [List.map_map, List.flatMap_def]
  rfl

private def eraseZeros : List Bool → List Bool :=
  blocks [] (fun b => [true, b]) (fun last => if last.isNone then [] else [false])

private theorem eraseZeros_frame (p r : List Bool) :
    eraseZeros (delimit p ++ r) =
      (if p = [] then [] else delimit p) ++ eraseZeros r := by
  unfold eraseZeros
  rw [blocks_frame]
  have hw (xs : List Bool) : xs.flatMap (fun b => [true, b]) ++ [false] = delimit xs := by
    induction xs with
    | nil => rfl
    | cons b xs ih => simpa [delimit] using congrArg (true :: b :: ·) ih
  cases p with
  | nil => rfl
  | cons b p =>
    have hn : (b :: p).getLast?.isNone = false := by simp
    simp only [List.nil_append, hn, Bool.false_eq_true, ↓reduceIte, List.cons_ne_nil]
    rw [hw]

private theorem eraseZeros_encode (as : List ℕ) :
    eraseZeros (bitEncode as) = bitEncode (positiveOnly as) := by
  induction as with
  | nil => simp [positiveOnly, eraseZeros, encode_list_nil]
  | cons a as ih =>
    change eraseZeros (delimit (encodeNat a) ++ bitEncode as) = _
    rw [eraseZeros_frame, ih]
    cases a with
    | zero =>
      have hz : encodeNat 0 = [] := rfl
      simp [positiveOnly, hz]
    | succ a =>
      have hne : encodeNat (a + 1) ≠ [] := by
        intro he
        have h := decode_encodeNat (a + 1)
        rw [he] at h
        change 0 = a + 1 at h
        omega
      simp only [positiveOnly, List.filter_cons, decide_eq_true_eq, Nat.zero_lt_succ,
        ↓reduceIte, hne, encode_list_cons, BinaryNatEncoding.bitEncode_nat]

private def widen (x : List Bool) : List Bool := x.flatMap (fun b => [true, b])
private def widen₂ (x : List Bool) : List Bool := widen (widen x)
private def widen₃ (x : List Bool) : List Bool := widen (widen₂ x)

private theorem widen_append (x y : List Bool) :
    widen (x ++ y) = widen x ++ widen y := List.flatMap_append

private theorem delimit_eq (x : List Bool) : delimit x = widen x ++ [false] := by
  induction x with
  | nil => rfl
  | cons b x ih => simp [delimit, widen, ih]

private def itemJobs : List Bool → List Bool :=
  blocks [] (fun b => widen₃ [b])
    (fun _ => widen₂ [false] ++ widen₂ (encodeNat 1) ++ widen [false] ++ [false])

private theorem itemJobs_frame (p r : List Bool) :
    itemJobs (delimit p ++ r) =
      delimit (delimit (delimit p ++ encodeNat 1)) ++ itemJobs r := by
  have happ (x y : List Bool) : widen₃ (x ++ y) = widen₃ x ++ widen₃ y := by
    simp only [widen₃, widen₂, widen_append]
  have hw : p.flatMap (fun b => widen₃ [b]) = widen₃ p := by
    induction p with
    | nil => rfl
    | cons b p ih =>
      rw [List.flatMap_cons, ih]
      exact (happ [b] p).symm
  unfold itemJobs
  rw [blocks_frame, hw]
  simp only [List.nil_append, delimit_eq, widen_append, widen₂, widen₃, List.append_assoc]

private theorem itemJobs_encode (as : List ℕ) :
    itemJobs (bitEncode as) = bitEncode (as.map (fun a => [(a, 1)])) := by
  induction as with
  | nil => simp [itemJobs, encode_list_nil]
  | cons a as ih =>
    change itemJobs (delimit (encodeNat a) ++ bitEncode as) = _
    rw [itemJobs_frame, ih]
    simp only [List.map_cons, encode_list_cons, encode_list_nil, encode_pair,
      BinaryNatEncoding.bitEncode_nat, List.append_nil]

private def firstField := field true false
private def restField := field false true

private theorem firstField_encodeSS (as : List ℕ) (b : ℕ) :
    firstField (Cslib.Complexity.Karp.encodeSS as b) = encodeNat b := by
  simp [firstField, Cslib.Complexity.Karp.encodeSS, field_delimit]

private theorem restField_encodeSS (as : List ℕ) (b : ℕ) :
    restField (Cslib.Complexity.Karp.encodeSS as b) = bitEncode as := by
  simp [restField, Cslib.Complexity.Karp.encodeSS, field_delimit, encode_nat_list]

private def separatorRaw (x : List Bool) : List Bool :=
  let p := firstField x
  delimit (delimit (delimit p ++ encodeNat 2) ++
    delimit (delimit p ++ encodeNat 1) ++ delimit (delimit p ++ encodeNat 2))

private def deadlineRaw (x : List Bool) : List Bool :=
  let p := delimit (firstField x)
  firstField (Partition.reduceToSubsetSum (p ++ p ++ p))

private def assembled (x : List Bool) : List Bool :=
  delimit (encodeNat 2) ++
    delimit (separatorRaw x ++ itemJobs (eraseZeros (restField x))) ++ deadlineRaw x

private theorem assembled_encode (as : List ℕ) (b : ℕ) :
    assembled (Cslib.Complexity.Karp.encodeSS as b) =
      bitEncode (gadget (positiveOnly as) b) := by
  have hfirst : firstField (Cslib.Complexity.Karp.encodeSS as b) = encodeNat b := by
    simp [firstField, Cslib.Complexity.Karp.encodeSS, field_delimit]
  have hrest : restField (Cslib.Complexity.Karp.encodeSS as b) = bitEncode as := by
    simp [restField, Cslib.Complexity.Karp.encodeSS, field_delimit, encode_nat_list]
  have htriple : delimit (encodeNat b) ++ delimit (encodeNat b) ++ delimit (encodeNat b) =
      bitEncode ([b, b, b] : List ℕ) := by
    change _ = delimit (encodeNat b) ++ (delimit (encodeNat b) ++ (delimit (encodeNat b) ++ []))
    simp [List.append_assoc]
  have hdeadline : deadlineRaw (Cslib.Complexity.Karp.encodeSS as b) = encodeNat (3 * b) := by
    simp only [deadlineRaw, hfirst, htriple, Partition.reduceToSubsetSum, bitDecode_bitEncode]
    simp [firstField, Cslib.Complexity.Karp.encodeSS, field_delimit]
    congr 1
    omega
  rw [assembled, hrest, eraseZeros_encode, itemJobs_encode, hdeadline]
  simp only [separatorRaw, hfirst]
  simp only [gadget, encode_pair, encode_list_cons, encode_list_nil,
    BinaryNatEncoding.bitEncode_nat, List.append_nil, List.append_assoc]

private def yesInstance : JobShopSchedulingInstance := (2, [[(1, 2), (1, 1), (1, 2)]], 3)

private theorem yesInstance_accepted :
    twoProcessorJobShopThreeTasksDec (bitEncode yesInstance) = true := by
  have hw : WellFormed yesInstance := by
    unfold WellFormed JobShopScheduling.WellFormed yesInstance
    decide
  have hf : JobShopSchedulingFeasible yesInstance :=
    ⟨fun t => t.2.val, by decide, by decide, by decide, by decide⟩
  simp [twoProcessorJobShopThreeTasksDec, hw, hf]

private def convert (x : List Bool) : List Bool :=
  if (eraseZeros (restField x)).isEmpty then
    if (firstField x).isEmpty then bitEncode yesInstance else []
  else assembled x

private def reducePartition (x : List Bool) : List Bool := convert (Partition.reduceToSubsetSum x)

private theorem reducePartition_correct (x : List Bool) :
    Partition.partitionDec x = twoProcessorJobShopThreeTasksDec (reducePartition x) := by
  classical
  cases hd : bitDecode (α := List ℕ) x with
  | none =>
    simp only [reducePartition, Partition.reduceToSubsetSum, hd]
    have he : convert Cslib.Complexity.Karp.noSS = [] := by
      simp only [convert, Cslib.Complexity.Karp.noSS, firstField_encodeSS,
        restField_encodeSS, encode_list_nil, eraseZeros, blocks_nil]
      rfl
    rw [he]
    simp [Partition.partitionDec, hd]
    rfl
  | some as =>
    simp only [reducePartition, Partition.reduceToSubsetSum, hd]
    have hfirst : firstField (Cslib.Complexity.Karp.encodeSS (as.map (· * 2)) as.sum) =
        encodeNat as.sum := by
      simp [firstField, Cslib.Complexity.Karp.encodeSS, field_delimit]
    have hrest : restField (Cslib.Complexity.Karp.encodeSS (as.map (· * 2)) as.sum) =
        bitEncode (as.map (· * 2)) := by
      simp [restField, Cslib.Complexity.Karp.encodeSS, field_delimit, encode_nat_list]
    have hsum : (positiveOnly (as.map (· * 2))).sum = 2 * as.sum := by
      rw [positiveOnly_sum]
      simpa [Nat.mul_comm] using List.sum_map_mul_right as id 2
    by_cases hempty : positiveOnly (as.map (· * 2)) = []
    · have hz : as.sum = 0 := by rw [hempty] at hsum; simp at hsum; omega
      have he : convert (Cslib.Complexity.Karp.encodeSS (as.map (· * 2)) as.sum) =
          bitEncode yesInstance := by
        unfold convert
        rw [hrest, eraseZeros_encode, hempty, hfirst, hz]
        rfl
      rw [he, yesInstance_accepted]
      simp only [Partition.partitionDec, hd, decide_eq_true_eq]
      exact ⟨[], List.nil_sublist _, by simp [hz]⟩
    · have hb : 0 < as.sum := by
        cases he : positiveOnly (as.map (· * 2)) with
        | nil => exact (hempty he).elim
        | cons a rest =>
          have hp := positiveOnly_pos (as.map (· * 2)) a (by rw [he]; simp)
          rw [he, List.sum_cons] at hsum
          omega
      have henc : (bitEncode (positiveOnly (as.map (· * 2)))).isEmpty = false := by
        cases he : positiveOnly (as.map (· * 2)) with
        | nil => exact (hempty he).elim
        | cons a rest =>
          change (delimit (encodeNat a) ++ bitEncode rest).isEmpty = false
          cases encodeNat a <;> rfl
      have he : convert (Cslib.Complexity.Karp.encodeSS (as.map (· * 2)) as.sum) =
          bitEncode (gadget (positiveOnly (as.map (· * 2))) as.sum) := by
        simp only [convert, hrest, eraseZeros_encode, henc, Bool.false_eq_true,
          ↓reduceIte, assembled_encode]
      rw [he]
      have hw := gadget_wellFormed (positiveOnly (as.map (· * 2))) hb
      have hf : JobShopSchedulingFeasible (gadget (positiveOnly (as.map (· * 2))) as.sum) ↔
          Partition.PartitionFeasible as := by
        rw [Partition.feasible_iff_doubled_sublist, ← positiveOnly_balanced]
        exact ⟨gadget_backward hsum,
          gadget_forward hb (positiveOnly_pos _) hsum⟩
      simp [Partition.partitionDec, hd, twoProcessorJobShopThreeTasksDec, hw, hf]

private theorem polyConst (c : List Bool) : IsPolyTime (fun _ : List Bool => c) := by
  have he : scan (fun (_ : Unit) (_ : Bool) => ((), [])) (fun _ => c) () =
      (fun _ : List Bool => c) := by
    funext x
    induction x with
    | nil => rfl
    | cons b x ih => simpa [scan] using ih
  rw [← he]
  exact polyScan _ _ _

private theorem polyIsEmpty : IsPolyTime (fun x : List Bool => x.isEmpty) := by
  let step (_ : Bool) (_ : Bool) : Bool × List Bool := (false, [])
  have hf (x : List Bool) : scan step (fun q => [q]) false x = [false] := by
    induction x with
    | nil => rfl
    | cons b x ih => simpa [scan, step] using ih
  have he (x : List Bool) : scan step (fun q => [q]) true x = [x.isEmpty] := by
    cases x with
    | nil => rfl
    | cons b x => simpa [scan, step] using hf x
  have hp := (polyScan step (fun q => [q]) true).comp
    (isPolyTime_dup.comp (isPolyTime_heads fun a _ => a))
  simpa only [Function.comp_def, he, List.headD_cons] using hp

private theorem polyConvert : IsPolyTime convert := by
  have hfirst : IsPolyTime firstField := polyField true false
  have hrest : IsPolyTime restField := polyField false true
  have herase : IsPolyTime eraseZeros := polyBlocks _ _ _
  have hitems : IsPolyTime itemJobs := polyBlocks _ _ _
  have htask (p : ℕ) : IsPolyTime (fun x => delimit (delimit (firstField x) ++ encodeNat p)) :=
    (polyAppend (hfirst.comp polyDelimit) (polyConst (encodeNat p))).comp polyDelimit
  have hsep : IsPolyTime separatorRaw :=
    (polyAppend (polyAppend (htask 2) (htask 1)) (htask 2)).comp polyDelimit
  have htriple : IsPolyTime (fun x =>
      delimit (firstField x) ++ delimit (firstField x) ++ delimit (firstField x)) :=
    polyAppend (polyAppend (hfirst.comp polyDelimit) (hfirst.comp polyDelimit))
      (hfirst.comp polyDelimit)
  have hdeadline : IsPolyTime deadlineRaw :=
    (htriple.comp Partition.MembershipMachine.isPolyTime_reduceToSubsetSum).comp hfirst
  have hassembled : IsPolyTime assembled :=
    polyAppend (polyAppend (polyConst (delimit (encodeNat 2)))
      ((polyAppend hsep ((hrest.comp herase).comp hitems)).comp polyDelimit)) hdeadline
  exact Cslib.Complexity.Karp.VetoManipulation.polyIte
    ((hrest.comp herase).comp polyIsEmpty)
    (Cslib.Complexity.Karp.VetoManipulation.polyIte (hfirst.comp polyIsEmpty)
      (polyConst (bitEncode yesInstance)) (polyConst [])) hassembled

private theorem polyReducePartition : IsPolyTime reducePartition :=
  Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyConvert

end Helpers

/-- **SAT reduces to JOB-SHOP SCHEDULING with two processors and at most three tasks per job.**
The reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SS18], comment; Gonzalez and
Sahni (1978). -/
public theorem satDec_polyManyOneRed_twoProcessorJobShopThreeTasks :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec twoProcessorJobShopThreeTasksDec
    := by
  exact Cslib.Complexity.PolyManyOneRed.trans
    (Partition.partition_npComplete.2 Cslib.CookLevin.satDec
      Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP)
    ⟨reducePartition, polyReducePartition, reducePartition_correct⟩

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorJobShopThreeTasks
